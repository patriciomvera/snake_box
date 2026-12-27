import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 10847144912192706764806) (lf 119861129461846) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192783) (lf 891817741928415288) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 8707709972986590625834) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 9150404794865009737744) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 122608700391487) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1098989367538212938) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 8560136028093227171896) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403094675) (lf 8265123215508996046876) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 1004411577950584844) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 8560136001704948105224) (lf 121510733455517) (lf 121510733455517)) (lf 139104127525053)) (node (node (lf 103914386186381) (lf 131953610063926) (lf 103914386186381) (lf 103914386186381)) (node (lf 96716463925156082222497824) (lf 1044957720237375526) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986815079) (lf 990873288056373268) (lf 7986815079) (lf 7986815079)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 136353267253326) (lf 57728185999399) (lf 57728185999399)) (node (lf 131956429430928) (lf 1004410481660166204) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722499121) (lf 909828284765110320) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771370446980) (lf 131951059927056) (lf 85771370446980) (lf 85771370446980)) (node (lf 3959873587) (lf 860288693024784392) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 1044956072647655516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 9002893916859104002108) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 1098955282677751820) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 8707529812508821061644) (lf 778319) (lf 778319)) (lf 2056415)) (node (node (lf 8117414157133615939724) (lf 136351925076026) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15302557893) (lf 990896932791222314) (lf 15302557893) (lf 15302557893)) (node (lf 62129454243881) (lf 7748515297854340235284) (lf 62129454243881) (lf 62129454243881)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (node (lf 1089990970954121427) (lf 1004418178778546244) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7852679251) (lf 891820483057057840) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 8855419019271705673744) (lf 13892968591) (lf 13892968591)) (node (lf 4094107669) (lf 990896930509520904) (lf 4094107669) (lf 4094107669)) (node (lf 67626206978123) (lf 630578717843881992) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 9003074085033454960744) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 105564793733166) (lf 14429905047) (lf 14429905047)) (node (lf 499771) (lf 1004410478975811604) (lf 499771) (lf 499771)) (node (lf 876645) (lf 1044912086343614476) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 1269903) (lf 138551351017536) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442438) (lf 122609103093808) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080992019110461608) (lf 846767993437683750) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 7822176171160722800656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094042125) (lf 8265123246295321624660) (lf 4094042125) (lf 4094042125)) (node (lf 6241820741) (lf 990900776048754758) (lf 6241820741) (lf 6241820741)) (node (lf 68727597867123) (lf 1062963868517138480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 119857237147676) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 860280996711710732) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 6789167505832317108232) (lf 68725987057755) (lf 68725987057755)) (lf 68727329235005)) (node (node (lf 12550627467) (lf 8855401021365870575662) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 1098959680724262932) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 7748515293456293724172) (lf 7047258181) (lf 7047258181)) (lf 3326221)) (node (node (lf 6509830161) (lf 1835104) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 1004406082942500914) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 801734195516145706) (lf 15772246187) (lf 15772246187)) (lf 3162451)))) (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 138552827412566) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 936849883938816056) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194343) (lf 9003074050948594499626) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 1004379691844468744) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364932) (lf 990906273606893648) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 9002893914660080746552) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 95668786282536) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 945860934504169484) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 8560226073697495678984) (lf 139103322218653) (lf 139103322218653)) (lf 1139548160517701820)) (node (node (lf 103914654638229) (lf 9150539923744552026166) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 1098969576328912934) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 6789203541226405904404) (lf 16040927463) (lf 16040927463)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 123159530176596) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1004423675799896124) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991998988336) (lf 1044936275599491120) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 119856431841296) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 1004406080123928584) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1062972122370768988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131065) (lf 8707800054874742849596) (lf 8121131065) (lf 8121131065))) (node (node (lf 116558702747794) (lf 113260972589096) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 1004393986301149204) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 8707610877302113878028) (lf 1827023) (lf 1827023)) (lf 2023615)) (node (node (lf 270351) (lf 116561118134336) (lf 270351) (lf 270351)) (node (lf 125358554259588) (lf 1098983323848310826) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282196222757368004648) (lf 8560226080294565445652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 136355548954736) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113170) (lf 1044942872669577284) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7718199347) (lf 990899676335603760) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 7084306414808068325404) (lf 18143082815497) (lf 18143082815497)) (node (lf 1387141674337452052) (lf 1044909887320743944) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 121510733439179) (lf 8117197971152999383048) (lf 121510733439179) (lf 121510733439179)) (lf 16980599027)) (node (node (lf 466965) (lf 1425454) (lf 466965) (lf 466965)) (node (lf 4362575901) (lf 1004413777510744084) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 7231952416195958210572) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 1564823) (lf 8855401031261475225664) (lf 1564823) (lf 1564823)) (node (lf 1486246156383641610) (lf 122609640030256) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7315742795) (lf 1044926379994775590) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 79174032212100) (lf 9150341744470226436112) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 9298276022413756923988) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 1062958370959122502) (lf 5704818709) (lf 5704818709)) (node (lf 8389566549) (lf 1098993765584617520) (lf 8389566549) (lf 8389566549))) (node (node (lf 720655664502898824) (lf 138548935098396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 76972189679628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 828737101985349640) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700)) (node (node (lf 33537050976269) (lf 8855446057362144362542) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 860285396503117862) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (lf 3522833)) (node (node (lf 15100813469) (lf 116562057658446) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 1004418177570586674) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 936842186350526506) (lf 8389533805) (lf 8389533805)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 136354475212896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 1004423675531460664) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 936846584397054000) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946296333) (lf 8265006115321614434320) (lf 1946296333) (lf 1946296333)) (node (lf 4362477609) (lf 747672311309844488) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653250196) (lf 1062963868517261392) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 8707800052675719594040) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 1004423672578670604) (lf 136902151184553) (lf 136902151184553)) (node (lf 9298167940976811344028) (lf 6124985642184786214924) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1007735)) (node (node (lf 121508719763613) (lf 1523770) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115624304800) (lf 1004403883382341674) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 7748461254658811691028) (lf 16040911047) (lf 16040911047)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 119861129461846) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668838203410) (lf 1062972120223285308) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507192074449) (lf 891816085010481200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (node (lf 133053390676114) (lf 891817738707189768) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967255) (lf 1062977070374420584) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554745) (lf 9003056046445689634876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 450583) (lf 138549740404776) (lf 450583) (lf 450583)) (node (lf 7010609527555859234970) (lf 122605479002132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321697) (lf 7231889365801174908940) (lf 6510321697) (lf 6510321697)) (lf 8658067577)) (node (node (lf 778267) (lf 136352327729216) (lf 778267) (lf 778267)) (node (lf 1468229558850871302) (lf 105015708942384) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789404841) (lf 9003001981259928535060) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 7084252365015470014480) (lf 13355835527) (lf 13355835527)) (node (lf 128655344099466) (lf 8265096221399022469198) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852433491) (lf 1062972120760156228) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 936857579513495600) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 105563585773596) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 1098953083654496264) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (lf 16846315739)) (node (node (lf 3959660571) (lf 123156980039726) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1004418175557320724) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 9150593972437638709312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491869899) (lf 127550328922160) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040960235) (lf 7231970444888118886438) (lf 16040960235) (lf 16040960235)) (lf 3260747))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9150666042126304673878) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 936859779543466058) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 1099008059235991600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233928) (lf 119857237147676) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1515577) (lf 828739303625916428) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 945830694041813000) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067245789)) (node (node (lf 85835946946058649289785356) (lf 105565330604086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1004406082137194534) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 6789167512429386874900) (lf 16443613413) (lf 16443613413)) (lf 3440925)) (node (node (lf 15369314437) (lf 136353267253326) (lf 15369314437) (lf 15369314437)) (node (lf 131405532717255) (lf 1062972119552196658) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 6936804527508742930474) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178845)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 138555109113976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 1062972119954849848) (lf 123159329751184) (lf 123159329751184)) (node (lf 8855513644349823500462) (lf 1098976173398310960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 1179664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834161) (lf 74773166424072) (lf 7583834161) (lf 7583834161)) (node (lf 5839052823) (lf 1062964968028889170) (lf 5839052823) (lf 5839052823)) (node (lf 16577781975) (lf 7674728343549600366652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329093) (lf 9150449844055423057960) (lf 1946329093) (lf 1946329093)) (node (lf 136351858475176) (lf 1062954524816015372) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 6936642381429482881036) (lf 1826911) (lf 1826911)) (lf 909407)) (node (node (lf 121508719730829) (lf 136351925076026) (lf 121508719730829) (lf 121508719730829)) (node (lf 178126521409540) (lf 882798991828877354) (lf 178126521409540) (lf 178126521409540)) (node (lf 15503777959) (lf 7231970434992514236436) (lf 15503777959) (lf 15503777959)) (lf 3522871))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 138552827412566) (lf 15637881001) (lf 15637881001)) (node (lf 118211795902611) (lf 909834883244310596) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507124990160) (lf 990895278289027120) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11745222795) (lf 8855391997673941401616) (lf 11745222795) (lf 11745222795)) (node (lf 7852204083) (lf 1004413776705437704) (lf 7852204083) (lf 7852204083)) (node (lf 991317) (lf 1099008059235991647) (lf 991317) (lf 991317)) (node (lf 1121531563521933496) (lf 9002956971651933814852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 7084369475098456277038) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1004403881905946644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 828739301008605196) (lf 123709958095008) (lf 123709958095008)) (lf 8658034801)) (node (node (lf 1319055) (lf 117660629778496) (lf 1319055) (lf 1319055)) (node (lf 126458200178887) (lf 107764957872176) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835899561) (lf 6936741474914936373286) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 6420223621556246741008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267627) (lf 9150666037728258162766) (lf 7315267627) (lf 7315267627)) (node (lf 51132995624981) (lf 909835982755938374) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1098989367538040880) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 1277980) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 1004384090159480844) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 9002677715489687502856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846119099)) (node (node (lf 10537361547) (lf 131953073193006) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 1044916484390510612) (lf 8389107741) (lf 8389107741)) (node (lf 133056612319460) (lf 7674692288364302270476) (lf 133056612319460) (lf 133056612319460)) (lf 3211529)) (node (node (lf 270353) (lf 1687630) (lf 270353) (lf 270353)) (node (lf 1053962173398212746) (lf 134148203995184) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943819) (lf 8707709970787567370278) (lf 16040943819) (lf 16040943819)) (lf 3178833))) (node (node (node (lf 5033385995) (lf 7084369458605781860368) (lf 5033385995) (lf 5033385995)) (node (lf 855780147877691534) (lf 9298276037806919712880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 1044946171204460618) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 9002857882564526833714) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 8043735265026314502172) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 882810539720867852) (lf 4362543159) (lf 4362543159)) (node (lf 123709890978005) (lf 6936804508817045258248) (lf 123709890978005) (lf 123709890978005)) (lf 139105067049149)) (node (node (lf 85837127663781805736230924) (lf 9150449851752004452406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1004417077253636134) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 882786895388868628) (lf 2007269) (lf 2007269)) (lf 3440927)) (node (node (lf 1867908) (lf 123159530176596) (lf 1867908) (lf 1867908)) (node (lf 8781650092566125297806) (lf 1004406083345154104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554371817700) (lf 7231970447087142141994) (lf 138554371817700) (lf 138554371817700)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 123159664394326) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 1004411580903374904) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 9002857878166480322602) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 102264245534736) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 127558314950719) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 1099000918181838922) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 8707709980683172020280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 909804096918732812) (lf 466985) (lf 466985)) (node (lf 139103053766813) (lf 8707709954294892953608) (lf 139103053766813) (lf 139103053766813)) (lf 1139548161054703836)) (node (node (lf 121506572230797) (lf 136351656640566) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 1062954526560845862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1044916484390125588) (lf 7047274567) (lf 7047274567)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 138552290541646) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1004411581171810364) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 936849882931986480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771571798148) (lf 136349106503696) (lf 85771571798148) (lf 85771571798148)) (node (lf 3691405331) (lf 828737104602660872) (lf 3691405331) (lf 3691405331)) (node (lf 999917328870719638) (lf 1044956066809110620) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621122665) (lf 8707755018878469062716) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 1099000914021089292) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 6272640659568023879692) (lf 1843423) (lf 1843423)) (lf 2056383)) (node (node (lf 8117414155484147122316) (lf 9298167921729048674362) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14228693124) (lf 1004423674591936554) (lf 14228693124) (lf 14228693124)) (node (lf 13282196226605860044900) (lf 8117450179329202356244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 3959808043) (lf 131956428636256) (lf 3959808043) (lf 3959808043)) (node (lf 981902380739747986) (lf 990899676537126980) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852679219) (lf 909834881834975280) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 9150593946049359642640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 990866691188293640) (lf 7852236857) (lf 7852236857)) (node (lf 51133398212635) (lf 6789032397843495747592) (lf 51133398212635) (lf 51133398212635)) (lf 8389615675)) (node (node (lf 188437) (lf 7896071250339426730030) (lf 188437) (lf 188437)) (node (lf 4094124061) (lf 891794096455729172) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 1062926485121531916) (lf 942181) (lf 942181)) (lf 8657838145)) (node (node (lf 1564827) (lf 8855392024062220468288) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 114355585286192) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425576) (lf 882796790993518630) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 7895963147455695224848) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365937) (lf 9150566961834990714964) (lf 7315365937) (lf 7315365937)) (node (lf 7852499029) (lf 1004423676470984774) (lf 7852499029) (lf 7852499029)) (node (lf 8389566579) (lf 1098992666072973360) (lf 8389566579) (lf 8389566579))) (node (node (lf 114908697043081) (lf 123155772080156) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669463) (lf 765688908842614796) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 6936741458422261956616) (lf 53332555816989) (lf 53332555816989)) (lf 68726792364093)) (node (node (lf 14698111115) (lf 9150548926545760272430) (lf 14698111115) (lf 14698111115)) (node (lf 105565801365660) (lf 1099000914557960212) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852630117) (lf 8707745985290935238668) (lf 7852630117) (lf 7852630117)) (lf 3375377)) (node (node (lf 6510092321) (lf 1966192) (lf 6510092321) (lf 6510092321)) (node (lf 43435743043599) (lf 882810542271004722) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 828755793683021866) (lf 1941613) (lf 1941613)) (lf 3195219)))) (node (node (node (node (lf 155659) (lf 3228003) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 1004418177973239864) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194319) (lf 828760191729549360) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 860268901815189512) (lf 35737416622097) (lf 35737416622097)) (node (lf 990909030104334484) (lf 1004423677142073424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 7674737348549831868472) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 95668786282536) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 945832893937762316) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053717661) (lf 8707800026287440527368) (lf 139103053717661) (lf 139103053717661)) (lf 1139544861982818492)) (node (node (lf 121506840682645) (lf 9150666024534118629430) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 1099000915765919782) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 6936777493816350752788) (lf 16577798375) (lf 16577798375)) (lf 3408175))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 12416524455) (lf 131955623329876) (lf 12416524455) (lf 12416524455)) (node (lf 12470512453668972429395) (lf 1044940129527726140) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 111225898279995991730552880) (lf 1062950674377408560) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723147) (lf 123154966773776) (lf 5301723147) (lf 5301723147)) (node (lf 102266796662930) (lf 882810539452432392) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510272597) (lf 1099000919389798492) (lf 6510272597) (lf 6510272597)) (node (lf 8121032761) (lf 9002947960054632546364) (lf 8121032761) (lf 8121032761))) (node (node (lf 116558232961156) (lf 119858042454056) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 1004396185324437524) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 765688905688498188) (lf 1843297) (lf 1843297)) (lf 1958111)) (node (node (lf 778273) (lf 117660629778496) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 1099000916034355242) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 8707800032884510294036) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 102266259726474) (lf 138554572243056) (lf 102266259726474) (lf 102266259726474)) (node (lf 1744981) (lf 1044957722250641476) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1044942872669356080) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 95667980976156) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387172460931514418) (lf 1044957718224109576) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 138003542139091) (lf 8707493781512778776584) (lf 138003542139091) (lf 138003542139091)) (lf 16980599019)) (node (node (lf 466953) (lf 116559910174766) (lf 466953) (lf 466953)) (node (lf 8389140541) (lf 936830092729516052) (lf 8389140541) (lf 8389140541)) (node (lf 1594336947366314084) (lf 7674674273965792755724) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3219847)) (node (node (lf 1826967) (lf 9150548936441364922432) (lf 1826967) (lf 1826967)) (node (lf 1486246157188947978) (lf 120959097602096) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7315742763) (lf 1062940778772693030) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 92368171745412) (lf 9297915697060171284496) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189349415) (lf 9150566962934502342742) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433429) (lf 1062972120894373958) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389332) (lf 1098999263142838320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7674566190327676371080) (lf 113260167282716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925142) (lf 122604942131212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 846751500763267080) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672121417788)) (node (node (lf 51129237020685) (lf 9150593962542034059310) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351550108) (lf 1004400584578973734) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443580645) (lf 747678905225494548) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 12953329809) (lf 117661569302606) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967755) (lf 1004423675128807474) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 1044928579018031146) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 138553498501216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178595473) (lf 1044940129259290680) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 990889780730806320) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 8855301925681393827856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288670225) (lf 1004393985495842824) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1004423677276291154) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 9002956965054864048184) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 1044940126306500620) (lf 105565532897448) (lf 105565532897448)) (node (lf 1135030266232520860) (lf 6272559594774731063308) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1007727)) (node (node (lf 103914386137229) (lf 116560715481146) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624272032) (lf 860290894329774122) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911015) (lf 8117396136133673811988) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 123159664394326) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972421138) (lf 1099000917242314812) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132507057856721) (lf 909830483788398640) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956871) (lf 8265069165716397735952) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 891787499385962504) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 794711) (lf 1099005865245966440) (lf 794711) (lf 794711)) (node (lf 136905775456441) (lf 9003074060844199149628) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 712727) (lf 8855392010868080934952) (lf 712727) (lf 712727)) (node (lf 9224227824150620029098) (lf 801722103908155412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 8560054939110678544396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658067569)) (node (node (lf 86441664369572614215221262) (lf 138551351017536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1468229559387742214) (lf 122607894986800) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835915945) (lf 8707908119275567382548) (lf 136904835915945) (lf 136904835915945)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422538) (lf 9298113889528636407886) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5704933397) (lf 1098986074036666436) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 1044943972181000240) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429028706310520840) (lf 105563585773596) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772796967) (lf 1099000913752653832) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 7748299118475156291592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846315707)) (node (node (lf 6107144219) (lf 131953073193006) (lf 6107144219) (lf 6107144219)) (node (lf 499741) (lf 990873288258060308) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 270365) (lf 9150666030031676768320) (lf 270365) (lf 270365)) (node (lf 119860593516682) (lf 129749620351024) (lf 119860593516682) (lf 119860593516682)) (node (lf 16846266603) (lf 7674692302657953431590) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 1812045835) (lf 7895990169053459496976) (lf 1812045835) (lf 1812045835)) (node (lf 131403384971431) (lf 9150593986731289870426) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 945866978798223434) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 6936804531906789441586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155217544) (lf 123155772080156) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543159) (lf 1004403881369075724) (lf 4362543159) (lf 4362543159)) (node (lf 12839366271999406669852) (lf 1044909887320358920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067245757)) (node (node (lf 85837127537679366701088780) (lf 105565330604086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 1004410480183771174) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 801722100888240148) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 1376388) (lf 138552290541646) (lf 1376388) (lf 1376388)) (node (lf 113813078204559) (lf 1098976173398679602) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 7231952432688632627242) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244381)))) (node (node (node (node (lf 80273610948740) (lf 3244397) (lf 80273610948740) (lf 80273610948740)) (node (lf 1384489) (lf 116562057658446) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 1098979471933562936) (lf 131955422773392) (lf 131955422773392)) (node (lf 1974385) (lf 846777889042399280) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 116557896908816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703057) (lf 122604673695752) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 1062972121699680338) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8117450201319434911804) (lf 16577781943) (lf 16577781943))) (node (node (lf 237589) (lf 9298023796645367906344) (lf 237589) (lf 237589)) (node (lf 136352328261800) (lf 1062926485121916940) (lf 136352328261800) (lf 136352328261800)) (node (lf 794719) (lf 7231790286609372577804) (lf 794719) (lf 794719)) (lf 115457138689183988937637950)) (node (node (lf 6936696433977169445004) (lf 138550948364346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178127595151364) (lf 1004410480452206634) (lf 178127595151364) (lf 178127595151364)) (node (lf 9076870068535266164902) (lf 7674692292762348781588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 123159932829786) (lf 15637749897) (lf 15637749897)) (node (lf 133605361361107) (lf 1004413780731969604) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124957392) (lf 1044938474622779440) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892706443) (lf 9298113855443775946768) (lf 13892706443) (lf 13892706443)) (node (lf 4094058517) (lf 936823495659749384) (lf 4094058517) (lf 4094058517)) (node (lf 991329) (lf 1099008066416705644) (lf 991329) (lf 991329)) (node (lf 136905708437688) (lf 9003002007648207601732) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642899) (lf 8855256906177794457646) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1004406080929234964) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 846753699786522636) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 8658034785)) (node (node (lf 1564833) (lf 123158187999296) (lf 1564833) (lf 1564833)) (node (lf 117661570228358) (lf 107758515421232) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803241) (lf 8707628905994274553894) (lf 136905372803241) (lf 136905372803241)) (lf 3293509))) (node (node (node (lf 1122313) (lf 7084306408210998558736) (lf 1122313) (lf 1122313)) (node (lf 4093992973) (lf 8043744303011894837332) (lf 4093992973) (lf 4093992973)) (node (lf 64327135158341) (lf 936857580520210502) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 945870276460675120) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 113260167282716) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 860278797688422412) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 747672308155727880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2072701)) (node (node (lf 12550643867) (lf 8265069182209072152622) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 1044957719029415956) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 8560136003903971360780) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 532513) (lf 1736788) (lf 532513) (lf 532513)) (node (lf 1695823) (lf 134155384815664) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 9002857875967457067046) (lf 16040943787) (lf 16040943787)) (lf 3211601))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 122604673818632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 1044957722653294666) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 7231970454783723536440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422773267) (lf 8855392004271011168284) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023607) (lf 882782499154460684) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 8707691939896383438856) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527069)) (node (node (lf 86322065875085) (lf 1490998) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 909808493555744788) (lf 1876165) (lf 1876165)) (lf 3490079)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 882810542673657912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573168868) (lf 7305757423382114566186) (lf 138554573168868) (lf 138554573168868)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 131955757547606) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 909828286174543928) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 8707746001783609655338) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 8264979093723850162192) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 860264503768612872) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 945870277333106768) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 9002857885863061717048) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161191059) (lf 9298239962830412316700) (lf 14161191059) (lf 14161191059)) (node (lf 991289) (lf 1004413776973873164) (lf 991289) (lf 991289)) (node (lf 139103322218709) (lf 7748515291257270468616) (lf 139103322218709) (lf 139103322218709)) (lf 1139548161054703804)) (node (node (lf 121508719730843) (lf 123157516910646) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288176160) (lf 1062972118746890278) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 1062930883168043028) (lf 7047274535) (lf 7047274535)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618231379) (lf 1004413780195098684) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 945857082320945200) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 1004403881100640264) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951382) (lf 1044957723861254236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 8707773033276978577468) (lf 8121131113) (lf 8121131113))) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 860278798225293332) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 747674507178983436) (lf 1827035) (lf 1827035)) (lf 2023663)) (node (node (lf 8117414157133615890572) (lf 9298239979323086733370) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15302434948) (lf 1044957720505810986) (lf 15302434948) (lf 15302434948)) (node (lf 108807751488355205487820840) (lf 8707745989688981749780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318601226) (lf 136354475212896) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1089988771796639890) (lf 1004423676336767044) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986896979) (lf 936856480001851440) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 9298167898639304491024) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 1004423672310235144) (lf 7852204053) (lf 7852204053)) (node (lf 50033349713947) (lf 6936606350433440595976) (lf 50033349713947) (lf 50033349713947)) (lf 8255332443)) (node (node (lf 3825377289) (lf 8855301942174068244526) (lf 3825377289) (lf 3825377289)) (node (lf 8389107771) (lf 1004411578487455764) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 1098955282677366796) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 1826971) (lf 9150539929242110165056) (lf 1826971) (lf 1826971)) (node (lf 1486246157188972619) (lf 122609505796144) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621465768) (lf 891803990382477350) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 8264898028930557345808) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267597) (lf 8855446078252865290324) (lf 7315267597) (lf 7315267597)) (node (lf 6241820693) (lf 1044943972181205062) (lf 6241820693) (lf 6241820693)) (node (lf 8389599349) (lf 990907372917112880) (lf 8389599349) (lf 8389599349))) (node (node (lf 114909770817677) (lf 131951865233436) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 1004396184787566604) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 8707628889501600137224) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658419804)) (node (node (lf 14698373275) (lf 8855419035764380090414) (lf 14698373275) (lf 14698373275)) (node (lf 138551351550138) (lf 1004396186532397094) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 9002893890470824935436) (lf 7315693637) (lf 7315693637)) (lf 3408145)) (node (node (lf 10805813393) (lf 2031736) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 1004410480989077554) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194667) (lf 846770192460939306) (lf 7584194667) (lf 7584194667)) (lf 3227987)))) (node (node (node (node (lf 1161938600137375748) (lf 3260771) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127004935774343) (lf 136354072559706) (lf 127004935774343) (lf 127004935774343)) (node (lf 1513271052884099088) (lf 990896933730746424) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 846774590507466800) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 7822284257551779889168) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 666607518017028104) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098995421161226388) (lf 1044949469739343952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 7748569360841078079544) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 8855220874082240544808) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1004418175020449804) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520916) (lf 9002956938666584981512) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1056891)) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115624304824) (lf 105014769352746) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 6936804515414115024916) (lf 15638257863) (lf 15638257863)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 136353669906516) (lf 11342766217) (lf 11342766217)) (node (lf 12470404365078758055954) (lf 1044957721713770556) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 132507192107241) (lf 1098979471933243440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723143) (lf 131951059927056) (lf 5301723143) (lf 5301723143)) (node (lf 133053390700723) (lf 882780300131205128) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120885333) (lf 1062977068226936936) (lf 8120885333) (lf 8120885333)) (node (lf 113643749955258445950943288) (lf 8560280145480326545468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954848892909928580) (lf 123156577386536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 105013292957716) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321745) (lf 6789167508031340363788) (lf 6510321745) (lf 6510321745)) (lf 1958079)) (node (node (lf 221207) (lf 123158187999296) (lf 221207) (lf 221207)) (node (lf 1468229559387799623) (lf 105015306240048) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13282196226605860028456) (lf 8117513229723985657876) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 128655344124075) (lf 138555109113976) (lf 128655344124075) (lf 128655344124075)) (node (lf 6241820755) (lf 1062957277017636932) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 1062957271447273520) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 100066027552796) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966112276) (lf 1062924286098661384) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733439131) (lf 666607514862911496) (lf 121510733439131) (lf 121510733439131)) (lf 16980599003)) (node (node (lf 10330428900450144256008) (lf 117659421818926) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 4362575901) (lf 1004417076045676564) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 8117396131735627300876) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 1564815) (lf 8855419045659984740416) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694858) (lf 122610311200816) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255266891) (lf 1098969576328527910) (lf 8255266891) (lf 8255266891)) (lf 3195211))) (node (node (node (lf 92368641532038) (lf 6715398548333900709904) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 8855446079352376918102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045637) (lf 1098987168514957382) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 1062977062656868400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936828446616682632) (lf 116558702215196) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 1004400582834143244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 882780298319101960) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792886373586534460)) (node (node (lf 51131384569877) (lf 9150666020136072118318) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1004403883113906214) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 8707610881700160389140) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 15100813457) (lf 119860592590926) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 1044940128856637490) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 1062942977795948586) (lf 139104396091627) (lf 139104396091627)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 136355548954736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353681) (lf 1044957721445335096) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 1044932977064558640) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 9150449830861283524624) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703081) (lf 860280996443275272) (lf 7583703081) (lf 7583703081)) (node (lf 5839151175) (lf 1044950569250971730) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 8707908139066776682552) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329107) (lf 105564391079976) (lf 1946329107) (lf 1946329107)) (node (lf 1116998273120780456) (lf 1044912086343999500) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135028616763703452) (lf 666609713886167052) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1007711)) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1004406082405629994) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 8707691946493453205524) (lf 16577781959) (lf 16577781959)) (lf 3408183))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 128104447402121) (lf 131955757547606) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 891820484734795844) (lf 120410953392339) (lf 120410953392339)) (node (lf 1085498367919587536) (lf 936852081955274800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745239183) (lf 8855364976076177129488) (lf 11745239183) (lf 11745239183)) (node (lf 4094107699) (lf 1004411577682149384) (lf 4094107699) (lf 4094107699)) (node (lf 991319) (lf 1099005860212703327) (lf 991319) (lf 991319)) (node (lf 136905641238713) (lf 8707800059272789360708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691175955) (lf 9150539916047970631720) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 1004400583371014164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890896033) (lf 8707628891700623392780) (lf 123709890896033) (lf 123709890896033)) (lf 8658067553)) (node (node (lf 1319067) (lf 113262583201856) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511622) (lf 105015977410608) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803301) (lf 9003074038853966594068) (lf 136905372803301) (lf 136905372803301)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (node (lf 4094042155) (lf 9150548944137946316878) (lf 4094042155) (lf 4094042155)) (node (lf 51132995625029) (lf 1098986069003329604) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 1062958370958917680) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 8855301932278463594524) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 860268902083624972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 8117233999950018412552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250203)) (node (node (lf 6107389979) (lf 136351119769646) (lf 6107389979) (lf 6107389979)) (node (lf 1024061) (lf 1004423673115541524) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 7231970430594467725324) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 4362346525) (lf 9298239982621621616704) (lf 4362346525) (lf 4362346525)) (node (lf 128656686538890) (lf 129755190755376) (lf 128656686538890) (lf 128656686538890)) (node (lf 15906726091) (lf 8117414160427787976742) (lf 15906726091) (lf 15906726091)) (lf 3359055))) (node (node (node (lf 2885787659) (lf 8855220860888101011472) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9298239996915272777818) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 990902975072010314) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 9002839868166017318962) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 846753702135431180) (lf 466999) (lf 466999)) (node (lf 105181121531399715726983196) (lf 1062924286098276360) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067180253)) (node (node (lf 85837127663781805736280084) (lf 7822284278442500816950) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 1004411579695415334) (lf 1581247) (lf 1581247)) (node (lf 1941733) (lf 828743699055116308) (lf 1941733) (lf 1941733)) (lf 3522845)) (node (node (lf 1867944) (lf 117661971955796) (lf 1867944) (lf 1867944)) (node (lf 8781650092566125297862) (lf 1099000916571226162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957302051044) (lf 8117396148228301717546) (lf 131957302051044) (lf 131957302051044)) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 117661569302606) (lf 57727649128487) (lf 57727649128487)) (node (lf 1080987069898670224) (lf 1099000916973879352) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 882806686598234160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79174300680324) (lf 117657408552976) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 860285394489851912) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116164759) (lf 1098993765584724050) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 8560172059089269456956) (lf 16577650871) (lf 16577650871))) (node (node (lf 696341) (lf 1376296) (lf 696341) (lf 696341)) (node (lf 33539064487979) (lf 1062972117002059788) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 7305577262904345001996) (lf 778331) (lf 778331)) (lf 2056439)) (node (node (lf 8117288054694580748428) (lf 116560715481146) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221260487139332) (lf 1004411579963850794) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1908841) (lf 8707709960891962720276) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 128105521160329) (lf 131956025983066) (lf 128105521160329) (lf 128105521160329)) (node (lf 133604958691475) (lf 936856481008582724) (lf 133604958691475) (lf 133604958691475)) (node (lf 132506990739664) (lf 1062952873400696880) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 11745222791) (lf 8855401004873196158992) (lf 11745222791) (lf 11745222791)) (node (lf 7852236851) (lf 945830694914506760) (lf 7852236851) (lf 7852236851)) (node (lf 1549304248956272724) (lf 5460866824533992112136) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905708339384) (lf 9003074066341757288518) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12282159239) (lf 9297996778346138517550) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 882810540257738772) (lf 4362575931) (lf 4362575931)) (node (lf 123709957996704) (lf 882782497342357516) (lf 123709957996704) (lf 123709957996704)) (lf 8658034753)) (node (node (lf 1826977) (lf 131954281152576) (lf 1826977) (lf 1826977)) (node (lf 126457663250566) (lf 122608700391472) (lf 126457663250566) (lf 126457663250566)) (node (lf 1117024664621465828) (lf 801731996492890150) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661))) (node (node (node (lf 2751537159) (lf 92368640737296) (lf 2751537159) (lf 2751537159)) (node (lf 7315365931) (lf 8265105231896812109908) (lf 7315365931) (lf 7315365931)) (node (lf 46734814781461) (lf 1004417079401119814) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 990906273405468720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 116558702215196) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 747674510333100044) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 6936723444023752441864) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 14698127515) (lf 8855392014166615818286) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 1062930883168428052) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 8707709956493916209164) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 794657) (lf 1753174) (lf 794657) (lf 794657)) (node (lf 44535523139655) (lf 860288695843356722) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 8707800042780114944038) (lf 16846250187) (lf 16846250187)) (lf 3244369))) (node (node (node (lf 9597722763) (lf 8264961079325340647440) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 122605479125012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 1062960569982378058) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863588) (lf 7305757431078695960632) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 9150539909450900865052) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 1004410478438940684) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 7674692286165279014920) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527037)) (node (node (lf 103914386186389) (lf 116560447045686) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 990883183862710310) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 936830091722620948) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 30239724216359) (lf 136353669906516) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 882806688410271800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8117414162626811232298) (lf 1957999) (lf 1957999)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 1004413779926663224) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 8707908131370195288106) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 9297996761853464100880) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 630578720997998600) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 990906280049344592) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 7748515317645549535288) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 7084333443002902364200) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 936825694683004940) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 9002893888271801679880) (lf 123709890928797) (lf 123709890928797)) (lf 1139548161054572732)) (node (node (lf 88521223348365) (lf 136351656640566) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268019740704) (lf 1098983323579875366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 1098959680723877908) (lf 6912794663) (lf 6912794663)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 119860995244116) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026200147) (lf 1004418178241675324) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184944) (lf 990893079265738800) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3154255887) (lf 116557896908816) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 860290892048072712) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1062970465587028060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 8560226102284798001212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 136350717116456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 747678908379611156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 6936723446222775697420) (lf 1827031) (lf 1827031)) (lf 2023647)) (node (node (lf 270363) (lf 1572928) (lf 270363) (lf 270363)) (node (lf 125358554259588) (lf 1062942977796333610) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282160193960349040680) (lf 9002893894868871446548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 138553498501216) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970819895442) (lf 1044942878508122180) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8255332435) (lf 945863679390810160) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 9150666003643397701648) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236821) (lf 1044940126038065160) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357961242) (lf 7231754255613330292744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8255135803)) (node (node (lf 172041) (lf 9150449847353957941294) (lf 172041) (lf 172041)) (node (lf 532541) (lf 909808494965243924) (lf 532541) (lf 532541)) (node (lf 942183) (lf 6936804511016068513804) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 1237135) (lf 8265105220901695832128) (lf 1237135) (lf 1237135)) (node (lf 1486237360290619402) (lf 115455096930352) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117024664621449384) (lf 936839987327270950) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293511))) (node (node (node (lf 756683911430455428) (lf 8855193839290336739344) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365901) (lf 9150593983432754987092) (lf 7315365901) (lf 7315365901)) (node (lf 7852433477) (lf 1044957722384859206) (lf 7852433477) (lf 7852433477)) (node (lf 8121131093) (lf 1062964968028782640) (lf 8121131093) (lf 8121131093))) (node (node (lf 114909770817673) (lf 136349911810076) (lf 114909770817673) (lf 114909770817673)) (node (lf 7010591510958326464662) (lf 105012756086796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 801715503818473480) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658419772)) (node (node (lf 1286173) (lf 9298140893534214635566) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 105014500917286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 9002956940865608237068) (lf 7852564549) (lf 7852564549)) (lf 3490065)) (node (node (lf 12953329821) (lf 2064508) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 1004411580500721714) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 882798990016774186) (lf 8389501035) (lf 8389501035)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 131956428636256) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353743) (lf 990893079467360312) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 882803388063301680) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 7896071233846752313360) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 1004384089891045384) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002017000365523092) (lf 1044957723055947856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 8560226100085774745656) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 100066832859176) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 990868890211549196) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 8707908112678497615880) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1056863)) (node (node (lf 121506840682637) (lf 7822284280641524072506) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 860285396771553322) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 7231952420594004721684) (lf 15638257831) (lf 15638257831)) (lf 3391797))) (node (node (node (lf 1122437) (lf 3277173) (lf 1122437) (lf 1122437)) (node (lf 15637749927) (lf 138552693194836) (lf 15637749927) (lf 15637749927)) (node (lf 12470512451469814947858) (lf 1062952873400983612) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192107217) (lf 882808885621522480) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 136349106503696) (lf 5301985295) (lf 5301985295)) (node (lf 133053122240658) (lf 1004410478170505224) (lf 133053122240658) (lf 133053122240658)) (node (lf 712789) (lf 1062977062656868447) (lf 712789) (lf 712789)) (node (lf 136905775554793) (lf 8707908141265799938108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116558702747780) (lf 131952670539816) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260109979) (lf 81370236190740) (lf 138001260109979) (lf 138001260109979)) (node (lf 8657838173) (lf 6936741460621285212172) (lf 8657838173) (lf 8657838173)) (lf 1126035162746568894)) (node (node (lf 221199) (lf 131954281152576) (lf 221199) (lf 221199)) (node (lf 1468220762757849094) (lf 122607492284464) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803303) (lf 9002956945263654748180) (lf 136905372803303) (lf 136905372803303)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 6198808649475800924176) (lf 11208351879) (lf 11208351879)) (node (lf 128654538793098) (lf 8043735292514105196622) (lf 128654538793098) (lf 128654538793098)) (node (lf 5704933445) (lf 1062957271447494724) (lf 5704933445) (lf 5704933445)) (node (lf 16443662547) (lf 1098986069003108400) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 102265050841116) (lf 44533509398541) (lf 44533509398541)) (node (lf 1387172460931514388) (lf 1098983321566609416) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 138003542139083) (lf 6936642379230459625480) (lf 138003542139083) (lf 138003542139083)) (lf 16980598971)) (node (node (lf 1269787) (lf 119858445107246) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 945837291984273428) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 8560117989505461846028) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 1826959) (lf 8855446067257749012544) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 127556167467056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 7305739406784581795878) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 92368641532036) (lf 7084333429808762830864) (lf 92368641532036) (lf 92368641532036)) (node (lf 91277957943850287122137102) (lf 9150593984532266614870) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 1099000917913403462) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 1099005860212703280) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936836693155233932) (lf 117658213859356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 860288693293219852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 936823494652854280) (lf 68725718556701) (lf 68725718556701)) (lf 139105067245805)) (node (node (lf 51131384569869) (lf 9298239972726016966702) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 860290894061338662) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 765693303735009300) (lf 1908965) (lf 1908965)) (lf 3391773)) (node (node (lf 15101075617) (lf 123159127523406) (lf 15101075617) (lf 15101075617)) (node (lf 131405666967751) (lf 1044957721042681906) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 1098971775351783466) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 138554572243056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430990) (lf 1062950674377728056) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040714415) (lf 1062947375842476080) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 9298023783451228373008) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477585) (lf 105012487651336) (lf 4362477585) (lf 4362477585)) (node (lf 7986667591) (lf 1044957723190165586) (lf 7986667591) (lf 7986667591)) (node (lf 16577880247) (lf 9003074058645175894072) (lf 16577880247) (lf 16577880247))) (node (node (lf 172051) (lf 8855301938875533361192) (lf 172051) (lf 172051)) (node (lf 136352328261814) (lf 1044957718492545036) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135030266232471708) (lf 6789068428839538032652) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 974943)) (node (node (lf 121508719730837) (lf 131953878499386) (lf 121508719730837) (lf 121508719730837)) (node (lf 178127595274309) (lf 882810541734133802) (lf 178127595274309) (lf 178127595274309)) (node (lf 16577781927) (lf 9002839851673342902292) (lf 16577781927) (lf 16577781927)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 136353804124246) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 1004411581708681284) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990184) (lf 945859281344233520) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 9150512881256066826256) (lf 13892722831) (lf 13892722831)) (node (lf 3825623061) (lf 909801897895477256) (lf 3825623061) (lf 3825623061)) (node (lf 794709) (lf 1099008064269221996) (lf 794709) (lf 794709)) (node (lf 136905708437736) (lf 8117513256112264724548) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5838921751) (lf 9150666016837537234984) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 828743701672427540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095056) (lf 801717702841729036) (lf 123709958095056) (lf 123709958095056)) (lf 8658067521)) (node (node (lf 1319063) (lf 116561118134336) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 122608163455024) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 765703199339659302) (lf 132506789388457) (lf 132506789388457)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 7822122127965194256400) (lf 13356032135) (lf 13356032135)) (node (lf 3288686605) (lf 9150593980134220103758) (lf 3288686605) (lf 3288686605)) (node (lf 64327672045651) (lf 1099000917779185732) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 936859778536783920) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 9298023790048298139676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 666609717040283660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 8707529810309797806088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 10537361555) (lf 138550143057966) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 1044940126843371540) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 7305757406889440149516) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 6509830173) (lf 9298276011418640646208) (lf 6509830173) (lf 6509830173)) (node (lf 128657491845258) (lf 134153237332016) (lf 128657491845258) (lf 128657491845258)) (node (lf 15906726059) (lf 8560136018197622521894) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 5033271307) (lf 9150368766067990708240) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 9150666047623862812768) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 1004423676739420234) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 8707709977384637136946) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 136349911810076) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 1004406080392364044) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441811996) (lf 1098953083654111240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067180221)) (node (node (lf 85837127663781805736280076) (lf 8855301946572114755638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1004413778718703654) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 846758097833033748) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 15302197380) (lf 119860995244116) (lf 15302197380) (lf 15302197380)) (node (lf 8191291231262545068174) (lf 860290895269298232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573168874) (lf 8707691958588081111082) (lf 138554573168874) (lf 138554573168874)) (lf 3293533)))) (node (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 119860592590926) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898670224) (lf 882808887433527356) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695729) (lf 891813885987192880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771571798154) (lf 123154966773776) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 1004400582565707784) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1099000918718709842) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 8707746011679214305340) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704491029) (lf 113260972589096) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558541550665754) (lf 1098983321835044876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 8559955859918876213260) (lf 778327) (lf 778327)) (lf 2056431)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221260487139332) (lf 1004418177033715754) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 66528037642343) (lf 9002857866071852417044) (lf 66528037642343) (lf 66528037642343)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 136354072559706) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 945863680263340100) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1098981670956531760) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 9150548910053085855760) (lf 13892706439) (lf 13892706439)) (node (lf 7852154901) (lf 1004418174752014344) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278219) (lf 6272523563778688778248) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905574121656) (lf 9003002015344788996178) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 882786897200971796) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 936825693676109836) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 1269911) (lf 136352327729216) (lf 1269911) (lf 1269911)) (node (lf 126458200121478) (lf 111057050353712) (lf 126458200121478) (lf 126458200121478)) (node (lf 9150666052579048063144) (lf 828753594659766310) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (node (lf 7315218445) (lf 9150548947436481200212) (lf 7315218445) (lf 7315218445)) (node (lf 64327135158293) (lf 945864779774967878) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1044949469739221040) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 117658213859356) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 1004393985764278284) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 765686706665242632) (lf 53332555817045) (lf 53332555817045)) (lf 68727329366077)) (node (node (lf 12550627475) (lf 8265105211006091182126) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 1062972117538930708) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 9002857861673805905932) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 4362346513) (lf 1785946) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806795) (lf 1004403883919212594) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250155) (lf 9003074048749571244070) (lf 16846250155) (lf 16846250155)) (lf 3260753))) (node (node (node (lf 10403029131) (lf 8855256889685120040976) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 122606687084582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 1062972121162809418) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863572) (lf 8117414170323392626744) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 891789698409218060) (lf 532537) (lf 532537)) (node (lf 139103053766869) (lf 8117414143935113560072) (lf 139103053766869) (lf 139103053766869)) (lf 139104664395965)) (node (node (lf 121506572230805) (lf 123157516910646) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222010417) (lf 1004423674323501094) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 945837291111579668) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 10847144907794660253702) (lf 138552693194836) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 1004410481391730744) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 8560136020396645777450) (lf 7584211023) (lf 7584211023)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p27423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a476441638a4a058a7efc22d1fbd3c3e2928f0e80cf08b40334fbd86ee3ef27b8c65b1ee13d260f48f489e5701347954f4f86de3d3a788c37b1e213c161bb8f049dcf140c7734f0180723c0213dc37b04f50a061bd828087fb14a41fe44d38a4a134a1fbc52907ed0fd629483f487f714a41fd42e986f20ba2176c37905d90bbe1bc82ee86730ddc19c433386ee0cca198c377066112a629384a8894f149c25344a58a4e1292173c37905cd0bae1bc82ea9dc70ddc77144a18a4e1282251c52709450e361ba838c87170dd41c545398a4614e226dc52509b5135e29284d689ab149426a44d98a4a136229bc5230a6d14ee291853a9e4b15e47b9436183ce0d8278cc5271e313bbe1bc8f24806f00dc77747d380761f4a7ffc60d0c753ff604780e88ed720dc3b54ffb820a04b27fcc02907393fde2aa867c8f2f20dc3cb4ff58c1a18da7f9c2110426003c7ee4ff183ce0e427f7c5970b1e1ae27f6c5ed0bde15620b1c1631e1d09de397827703a10f0602b859907813fae05e80b900353fa628285389fcf0a4c14a88929fcb114423584671b413f8e36685030e0d3f861bd80b51e213f7e0178fc51fbb15340fb4fdb88be3ada7ecc5690b853f5e0eb880502ea1dd63d88774874f00c41d34fd58b1e170a66ac6090c0e156241ac8371069333e4e189c9084a2732664cccf199205b40b78cbc999333540b48cc89fa7163c2df4ccf999e33140b58cfe9f0f15ec7c34ebf9b4e114c75c4ebb9b623aec22e8ebe9fa31c743814fcf96c6327c22e8c569f9b393c6c3845d1cd13f2e02f88a29f9317842ac433586ee0cd2033c02f0096019a7e3c105088d3f1602582169f87149429384409f83165c2c9872e9f7f04142224fbd8d9e0cd27ddc8170ebb1fe43ae4efd8b1e084a3c4cefd0f1109be053826e866f0ddc19b4fb986ee1b3c19b4fb78bc202341284fb58a121082398c7310cca1ba213fc37b04fd3ece1ba81e707153ec62bc81f89a5f3ec469a8d2f04b2357269acec504aa34d27d8cd2b1a7609746a1498f84c2263a7d7c5610b513eb613d8fab8c2a18442ac4fa99132024446c4fa793ba12d44f24fa5896a12cc5084fa38296051c68b4fa18ac20e727cfc22b05d608627cecd75028e33a2670cce1028e35c27cdc03902493e6638e86bc947b28f452584e114853e5e6e182231c953e561bb864d0ca20ce27c9c0271f2315941cf47bb8ff21eea7c7c5790cf93e3601a81f29f1700d40fc4f898ae21bf433e4f87807a07da7c2c11f02e90e3e1ba81ef071d3e0e0f783909f0318041b9828f014e09b2410c83f108220821b0c36107213dfe39b83829efb07ac1c84f7b8aca0e6a7bccf610e5d3dde29485270781028e0f680a2948f1acc39740f38bd2291a076c0f3037203b27bac1471af13dce01c81f68a7b148c0f7853c81d702dc0754f71821e112216ac37105a91d663ac87b49edf15bc0fb4f6d80460e6a7b5c56f1ed300d40fb4f6781060f4a7b2c5270bf6006c0ab81d09ec721243c441738a3614cc0b987fd0edf21043b74f618d963d7e36485589ebb07ac051c0b501e1027e04f801101453d6e04183d487270dd418683929eb30dd41c943f98a5203041fc4f5781060f5a7aac5690baa17d27a8c51b03c63d442998f538f5a200640188009ea3078c1c34f4f8d8e055418f4f4d86ee1b5c7a5c6070e5d3d2629185070a713d1e01d83a49e8b07dc01e803909213d0e33a87069e8307bc1c94f3f8cb6043c1574f3d816a07ac07441a58c96156434786808347068c0da81a49e77161c02283b28eb320ec3ac4f398c1a18e279bc03302493cd6081803303260492799c42309113cc6367872e9e5f1d1c3d94f2d8e0217da795c54d07793ca619481d09e4f038c04e481b9066206a792c69d02820baa3e5c7cb10721eca791c015002201a2790c0e300d13c7e2b380291e3b11cc1cf4f1b8c5a1cba78cc69d02821292357c6af0e5d3c5e01b83a49e2b182c31c4f13837206dc13f872505d93c46306827e9e1f1b3426b412f8ade07d2094c12f002604a2037c081013101b6037800f00d93c36291853c85bf163c11982df00a6085a785cf0302493c262f0808d07a93c1e741822b1bb13c1636b83329e07040407f81d09e0308ac0f94ef58aea07e23bfcef50efd0fe630b83f884fb0dec13e4eff8a52185c1fe47858a520fe23aac7550f091f1e3fc87c69dfb212440f47bf90721f2a3a3c7470f7d3bee35285a89df3000477bc58503fd3bd641c88128f0f20e43c347e78f821f323a6c74d0fcd2056000858307611d2e3a588149de716a42a3866a8f831d2c3e04ef18af607e23c0c83b0f011f4e2bb87d29ddf15b41d247d3890e0e9a13cc37b04f11d463a887d29ddb20e43bf4eeb8b0a16a22fdc13b027e006a2fbc5fb0a9e17da774c13d0272006a1c8c37507213b9e366815d09ad3b9631c85690c753b8e1ad81e707210e161b683849dc3040c157468580c6019400d467f8d0a154433f4e01860a25e617f82f512f1263e13282571c010d061a0898e9dbf188c3108e949dbb040c76dc651055d3b6652284b3146d3b5e0ac815d07ad3b5623684551d253b4e2aa82a904313b4676886210c3a38ea768ce3d0c463aba767c9e313c2101c44c4ecd809e014c0e84ecb806e0ea2764c44f08c236b2763c46907313b16133826304ba34aa761c1e30705) (q (ReplayFast.packedGroup 6 0x2dbc1bb837916d12e1e592837706f244345b78b69858e0aec5c38b6922331944156510da22e0ddc0dd81c306ea1c0488651178aea3e2a88ad113170e0de41bb909916d2445488b837706ea0d8a88bd11306f20ddc84c8b6900721c8c1ba81f90aea445c0cb870306c9445e5c39115857a2dba889c0391f61444600c812aa21f193c37d8682a21b06741b1510b8102092a884c6a1062d441e2c18043076544162c18faea207192407e842ea20311fc87fc105025543f639486ba862b43d418a50fb80620e9287cc6fd06c943de1bc8375062543d639486b6a1e700bc2bc81f6a1e30ddc1bc82ad0556154400981f6a1df0de41bd804b0421427e300909ea1db103c7864ef388263bca1b7c36f0d862032875c34506962632874c7930f49439e2dd86368cab196432a50e583da105478650e39e1a06e43c250e18bae17c286fc1bf09b543763928636a1b7059436c84d6a1b319d435d50d7816202cc00d501da03a0e1a86ac1ef0a75434e34d82eea1a31cd42708532a19f07ac866c3111eb1432e7719042a1931e5c3cf50c78d861ff2862c081014133ee67d81471b29430e20088e485af0bf4098868905ad03ce0798a42a183430474a86a91d81430635286ab1d2d297625a84b914b942fe7d28a02a17b12cc25d8a06821b12ec76c4109821a04240e850bb886a128285cc4b713f942de007801501413d061bc830b1e8142d61bb815b03a129660ad8336916f228c50a840513e11a2e3458a77118e100c52c468b8d16101c2028a568d17230c20088b6826f04dc34550b383123c0a80cc32121660e120aac243067e1b1c0aa9019064242ce3ce87a6a1630204857507da0fa0e6a857c5d7049d417e1af905ea157078c80c48afa15622ba856c15b1f7942ae52284071491207e0a984e51f09171e406881e8b8b17142a685c6a15310d425250a7806a0272852c5710cf9428e0208200a127185c84950a18bbe094284fc28f0c51427613c82471dd1426e1538fea9e9f0a847a7509982060aaa84bc141094d1e6616a87990e351ff639a87fc841f09fc102820f063142567f5827ea127030413f468b8d160b52848c3f91f6e400a3fdc7fb0a65423e00b8124a11b0c2c7ac508b8ac20e6a844c03300dd1ba63ba86e8a10f1d2c4045083840609ec13c872521051d463a883caa10b080c13f9083838e0bb2840c4351e31400e0609002a0ff1d843de507d8b5241ee3a587b4a0f307a429d505786ee415a83bc1c101e141d601883a2a0e716541df501383c6404a838c103025541be2bc81f4a0db07cc0fa801120d7153c1275069805e3bd2833c38502ee41963b987aca0c715bc2e1415982ae0564342506182ae056400d481f903e18a282fc15b1f71417638e8708a0b708bc79250598d2a1cba82bc6d3066a195632a872ea0ab18141365053807207e23a8c7510ef541462ef8252a09f1b3427d87088ed3029c3008768a09b027c69d504b86a21cdc1c250498bae0932375c3850dd620743d3504784860c82822c7a3101d410e13c827f0c220942820c4fb0a7140fe77482eca07b02bc1f3503b87fe14da81cc013055d40de019809a81ab0e1480e80d4a06b02cc07848458c020a3481087af0c511dd63ba8844a0670a9c1735031849e0ce23fec7fd0a6540be2b983a0a05b07a4786502b8aea07d2814c15d09b1409e2cc83bea04b059436c84d8a0471c94253502183aa407e3a08384a03b1d9c3d6501b816a09f2284c509200d40663a18384a02f00bc0fb5015816a4012809c743070a3d4e7a98532a0232094315482b810602823d7c7af1055403e3a287b2a01b07b429c500b805e3dba804c1ed1e19401e0f48538900314cc4008828a00b183413e50038c2e09f27e6cfe51f993fa63a687b88ffb1bac40e87fc9fcf0dd47a04fad8f761dea7cfc0391edd3dfe0f38f589ea3011c02481d09e9715a42df4f138366203a3b4c0d50c521da44154ef38c160fea763c60b0c693b0e05480d69d7f00bc0f94deb998233d412f8cde9a6b3504736825f1bd52136306827a9097043c32d82b084ef0dec13b48499f3e0852423c55f1de521061bd8fac82e7075c0b9483f9fca3afa41dc2611a6920e61b68f50906f148c7f4483385223f9a417c0231f41209e3658f4a84df0dcc137480386da3dfa3fcc1bb1e250e1e1b6838684db0dcc13645338a3614ca16bc37105ad1f5e1b68ec287070db41c1438186da0e023d8c0291d8d0f9629083e48ef31ec43bc47af8f621eba3ccc7b10f311da63d887688367200c0d9477390061dca3d1c8030fad1d9e4018766801b1e8c00647618f461d823afc7a30ebd1d3e3fc874e8fef1fe43fb4825904e20923c8c8370f212076420883e8f3b21043ce478f90821e3a406c84910191d4e42487528fdf21243f747d590921f523cdc8490f351e4e42487929023207441747f5903a1fd23f6c81d0fd91fce41987f28fbb20cc3ee47cf90661f3a3f4c83b0fd11f6e41d87da900f20e4403474590721d123f0c8390fc11c6e426871a901f212c38d480d908e1c6a2a5c80d0a95202e405854a901320242a54807900e152a3bec8110a951dee407854a83671dec0d947798efa06ca3bbc77903651d4e3bb81b2801b1d4c006474f8e9e00323a4c74900191d163a2800ca00300ec24183a8863f0dbc18f432186de0c82263c51d098d0f9e29083e69d93) (ReplayFast.packedGroup 6 0xac28d6c5250a520f4c1e880110a9e0ea2055c0ab015a1d128d5c8110cd546a68bc91170339469e2bc8f8aa34b175c12891a3802207e28d0c5270a4a3dc28cfc019002e040c7bb8bef0aa62c7c1ec84bf18f546761918362a3370bbc18b5199a2261c0a8cbcf591c0146561758e00a0ab02bc82a51938a4e148c51951918a4e149451884e11471463e3f487b4a0230e1c3d5d0110f5545f635085230a4e12ec85f517ba2fa45ec2b89052a2f72c5c59184670d4a45ea8c6c5270a4a18fc3208b0d23170414224517b8ac245fc8b788170f7645ec1ce517d962e2b64014856108d20e743da874b22fa45fc8b7517d95b200a42b08469073a1ed43a587bd0ebe1ecc77686ab15e640ac10d917ca307149c2929182a313040c7cd51878c9e3f0a8c2c19b0a1d460e0828442a30315d480b517f843640aa8bec57503ea08dc1158aeb15122b7c2c280411613169c5848060a2f700a456c91798aea414a8bbc5250a5245d62ea83d0a2e7148c29287010a1945c602683baa2df15842938529220a2c041e08eeb15bd45b639a86eca2d71b640b28336a2d314fc1ce46eb8e6e1b04375502780ae409a861d0c311b5459e23d83a6a2cb41ec2d351638ac2458635582210b51450e11391428f3301140ff460383fe080430186890f312cf603b8b3ca2bf16341de43b3885e00241d95159884613748ac515d8e0245428adc6a5097945662699157897e289a8a8c5d70bf1453e2eb85f4a25717541ea5127897628a2891c5e107ad01ce0398744a23f01dc2e483c8a233160c02183b09563160c558510f85b2085a886c6cf0e0943e62c290a2a1e3160c2d450ef8f021d22833c2d9055d3fce2a7854d07d20ef47eec01507a92fee00c80a097c713247e34753a0961d4c3d24b9783aa419a5b3c37706ea43e258fc0fd0c9210c258cc5710d052c4e5b48b9696130a3c0ff4aef8ae2443a573c3e9010613241e94ae183320d8a56ac54f0aae19ea542c4bf08611d563aa87bc84a70ddc1bc9131055a15441298f8b163d094e1bb8379055a15445fd8253058a2a12129c37706f20ab42a88bfb04a62a167c58ad484a70ddc1bc82ab055a15442ab837b0032094c31f90f115ce2f8c5428f8b15f12a162398f8b04222bbc57082370472172c5428b13105e16147d64ae7a2623f747f98ae716320ddc1bc82ad0aa23e2a573cbfb221a08445b3911716122b8422d90ef15de43c410d823704722a145898ae7008220bc2c2826b0f663bb40ff50ef858a2b525f1cbe30ace158c7f9caf9222e31325f1c37706f22f8c2b291191fbb2c7c88b8cb6988f005404e4c138056447a04dc0130032026a600c01300320272545c56915152f8e14f8be297f70ddc1bc9098967b12fc1e54ab180862ac256dc0611f76169a563c58300860f743a383b095630f741d84155850a0552555c287052e25124dfc5830b4d22d631d80ef0c46033c45a421195b60de41bd8211045e3bf24b8c9bf12e12a862b486330be92a56011839d0eb20182545c6330b7908468a0821115b5206611487b50e960bf47d74211958e304c8778c47042208ac40c8bfb15562a2c01c814516792a2e5cb8bb903f215d412c8c4c90330844115821b224e0de41bd8819152a008c5508ab118022a2c0218061018a027400a82190a9a07e2558c819042208ac54a8aa115612b3e2a68f8a95630de439483751f622ac2550c023224e0844115821b06f20dec0078035043215f45458ff30d4241f2545cc0117622bbc021914e84230de41bd8211001e2a2a54acaa10af207e48778a97188e2a5401a825715092a868778aa106f21ca41ba8ab18d723802545c37906f63f7410948198ebe20648779123003a008c0148ab115163c045508fb1159e3ebc1128a96a2471d7c3de839a9fe70de41ba8e0099670864656c00f03f12b1e1bc872906f62b1c2a68579042608ac35c915096af154c2fc4ac7a1de32b489581f9158e00e40a28b56995b0de41bd821118a7003c0fb4c4786ee0de41bd824d2246092a609cc1306f20dec1158ff29827455c6238565195a159c659837706ea304c6298bed056a43e461551578aba1584626915596ce2e5c5dc911704ae2be2877c22d21dd1dde3cb87768f13154c2f84127832e049a137c28f213e1e2413751538baa3d6a8a8c37906ea380418b8c12959f2b3c3538aa0a29f032c030514d8be2452e2ab867ca29312541d95147801e005c095514586f20dd418a4c5386ee0de41bd82ad0556155400b821897c70ddc1bc8c5322322f8a558d12706f20dec2be85830432012c55851438c3e169a8a0c57b226544fe84385a8a27b172c403513b9f4a04360868a32a273173c1e4513784563dca89ac55307a926fe17e89bea26700f41d2513186ee0de488c4a73876610bc3e2c74d0f89230e2598a72917f22fc25988c2a25f44242d4512d8d7a3802895c22b182544a629080af0365449e1bc837b224b166402b8218a247154c00a8218a24317547ab511f80d2005404d511d8b060eb288dc4c91ead445602683be9d9715dc2408ecaa21b0ddc1bc8b87821e196c1594b838baa17c25b7c56d21f52da61bb837b22152d9e1bb837b20912c960c9836295b744545928b69222a2dbc5c38adb0e460ddc1ba8f8b06c615e40cc870295b72d9c5b78b8304ca2b6a5c3c37706ea0d925b7c37706ea2e1c1b28b2516d3))) (q (q (ReplayFast.packedGroup 6 0xa8e214854101561c9c35b88f91876315c35282a309322dcc24b85850d4a157c1e1449998ae1a942af85270a520f0461b8583092e0f0e25f8c4112060f0c31f855110121d2c2d4821b202d125e29185270a4a0f8e4618a6a87c3148c29385190a4a14a41f042a38156315c352846300ee2a0439386b70a46149c28c85250a522abc00f82a316e60f0461b83e193e228445068a0707c60f84298852f0986130424c84971e250a8e62b86a50abe149c2928585044601042d488131dda1d1487c877909123dc41518be491f31c9c2a086b7085202ac52a86a5004e1584230839f0f6a1d2c51f88f894ab02ac52a85850b0623f252ac0ab004e1584230839f0f66320c3da874b0e8e1c9c35b88f90d56307452a89030aaa154452b8a5b226e2e2a035c04b00d5296e25a8f3a94af149c29483b918dd295629185270a4a122464f84bf14c212c452d4a3f804e158429185250a8e16142c188fd147e11b4244839f14c6299c3dc84e1235528fe01385270a52460c225839f0f72204433586dd147e0f048bc8c6a947f45e45c248fd8a4e14a45c583c118dd23e601385610a4a23e46418461073e1ecc3df88fd100e28fc1e1c5230a4e14a41e18a5709662952481c5270a4a462a47ec5270a4a152431f8b3d2316327a47cc0270ac21c84291852508da0e7c3dc881111f212245318a6709c2138c3358a6911fa18fc32186410e0e0d7c1d38be891f3149c29281050892154401c81f704363eba214c5410156149c2928c77195601dc2af88f91206112c52e8429188a0e7c3da874b14e6324c08284490d4a3ebc2a8821b1e8929ce63b854100ee240c0558cab14ba10a47994a37818a186c20e4429815632ac2af87272372324c35b86a511f2148c29385250a5228dc24a8c63078247045bf8ac50082088c2d488130e8a10a44614a378a4e28da52ec44b11f200040028027003e311456291b92382324c6318641092a29ca481d183192632ac05587270d6e11443528a2c91f3149c29485850b062dfc1e08c628a83150488988f8920300fc2938529077523fe074841c91f3461c04781bd038a14945aa8b49033a2d4425f88ff089a23e247fcb4916aa461c5a884bf0e424564291852509d628ea2a0d11316aa2d2447f8b5f0156240c3d98b55011e06f40e2819d11fe2d7c0558a5d0dfa15c4225836912022d442a08b3506462cac12b8b308a8312fc58f87e50f9e2cf42a081f9003a00f41cf8b409207240c52ecb3b04c22cc2481c08f037a07140ce8b4916aa1bf43f087bf08960da44808b51097e2cf458f85cf166a0c8c59549018dfa15c422587210a4e07142928f7108f6193c19c8b411f12175c2b08027073e1a842ac85f30f6a15f430d874b0b4523fe293852511fe29745a848ff8b92112c59e87bf0f663e4c5a088058aee44ca1d3c103056102ae8e480ab22262d6a055cbef120602ac2918527037a0714292811311fe0e9c2ad8900874f240c4028c4b01562c5c01383a708964724291852508ee325c07c839d0f661f8421684b3141524060a48147182a2e9456548ff833a23fc259890097df240c4028c4b01562c5c01383a7089647240b3811b16b611fc7cd8c9702062fbc1cc8fe9163d2e9611b901692070e9c8e48903194a12145ad814715962a0e2bc84f69207240c8e485270a4a12fc64b8a5d8c9e112451cc0131f61240e0558b1718f60f645d2917704be32c227bc02f03f1131629285291ecd03d629185271406100450240ab874e03d465284f71206464c29485251ece31ec2858805189647242428b5b005211dc64b844b1506149c28c8c8f146228e450e87b3098a02aa481c3a701ea32948e4848516b6051c5658477237d13de1d391c90a4613dc33a8fa5021913de07a91b51949050e37d851281eb0e9c22591c90a4a14a464787b30fc203d40a184f708fe00cc64b849518ce467c09244f7828603d425984b516b6046c1d391c90a46240c33b8f8a828703d42598c8f0f721fd41d3844b2392059c27984f702862d6c0a38acb00563ec20a1c3a72392149423f8193192e30b425f86e318f6448465840f5991e1ecc3f087bf074e112c8e4852514ba11fc0198c9701ea04940c98f21224231ec25f842d0856002c2a483ca81eb47241d3847f192e112c07a810302853c8665884dd0e42149c61687090dc628e2647c80518960e9c22583970aca445c6584a5d8a4a137440283a70916149c8e4864f0892005c5ad8147159600ac79085270a46323c2968a02900b0e9c8e4848716b6051c565857721f51de63bc85230a4e297c2598a668ef3148c29384bb14b91c6e7658523037a071429287d323090e9e8e4871b18960e9c3e98b5a874f472438d8c4b0aee051c1d38aca8e6b1bfc286471ba392461c64b844f239d0f7e02285870761050e5f78649085d02ae3608735096607743f080f9028610bc05586450ef2201438d83df21a1473e2918527239b27d425989f8821b148c293810ca397149c292847508863f0c00b85551eed447e3e7911ea39345f48e3c5230a4e1c9c35b8ed8a38b01347bb51c388f6461a8e0c5270a5245c28dfc5270a52325c24a917118cd2d5e2a68b56a00315cc80051bd811e46ee29181bd038a14942879173033546e623e9182a36f005442451b58a46149428951b38e4e1af21ecc5250a5202342f083d8a3631bfc28851af8ca2) (ReplayFast.packedGroup 6 0x1a8e0de86a30af23d648d986c51f162bca362c1cb0e4e19f432891948d471a8c0de8b23197632ac3718c3303263d641b546a3837a3d642e6c6a30dba1b8458e85cd18611a8e5888ca90dbe30a42e6c19306d51306157833889330f8c2d2872b0c6e00e405587271f62126435c84c117b62ecc3538a4c898306f47ac84c10c3e32ec60c86a70532275a260c4c10a46149451e44c199522f346558c110c3e1a9c53c449980723ec439581cf1e02414c0f9827f0ab6153c2a8857b043608dc481849919522f346558b7f188a2b14649861f0082116c4b78287152912660e7872b04fe148c292852907a2126426085cd0c3e28f22e6cc7f097e326a260ca750512259a24cc525178213045e443e38b4a02b405587210a4e14942948ad909322d7c5aa855d0b9a2d8c38186dd1ece2d242e48a41097e2d447b88b350c86202c40d83e28b9b02b48d38ad88b4b02b48bc911715b1130625f8a408787421c2d240ad815a45dc1e1449788ee461a1e1c497078602b41ec825f16550f0e24b80ad07b20f0c260825f1735130605580ad092e13042e6810d07b21a8c362844f173d1b161ec911317561574013839b0f7220441ec85230a4a1a9433586df0db62e540cb85128d47097c24b45cd821a0f6435186410b991a8e1ec825f173d198683d8fae89830f0c05583d90cc2097c5cd802717461574293852908c20e6c3dc87b510221d2c260868b17563c9410d907d220a16145ce83c116c91a2e36e866a89832e6c013855d0a8e18fc83e890304362e7c792864109811a1e3a58fae8cc302ac35283d90b9b444c260c25f17550f0e1ec808f01561cac0e781bd0e4e15ec2e686b70cc22eac1e184c1226e3dcc13e863717b62e2c11b861f04d62b4c07480cb10e919868d6808f01561a9439385cd0d6e1c8424187030af602ac3958637039e148c0de85290cc243ec47f4661839e148c0de852901de1a2c6458bc50dba187c53c45cd890e46b224bc0ad16be149429483d10a9e414a151c019024902b615180ad092e45e4013801d0cc2150401382651779150624185318af60e82261c5270a4a130a24bc2a3015a02ac29885410b9a125a330cc5109060e8a24bc039021a326c2af81f903e615ec10d8c5108b60e7c3da874b0a4e14a43528faf220a161424b460387ba0f7a2e6d179015915268bc86368a8302b42989179222632ea298c0ad0a6200e41328fb117b514c629880ad0546148c292826504ce2edc0cb850e8a6302ac2ae82a3015a0434225848304ca2ef45e4839b0d4a190401c87b90f6a07cc408874b043619ac2f485ac8a5f1614020822303fd130e45c88c1084a22f224bcc6b07822e12213c1970a46149424291b087cf175c128410d88f2460a056c2a3169202b40868b4d07ba2d3404780ab0e56073c0de8529116a2cc2086c3e71682009c055856107361edc40d87bd0ec201dc04785230a4a14a4086850f0a1a46ec0b386db16be024c2e48a370bd504361f380ab084e1a843528b6308ee2d4424a810c884f2d0401380ab0ac20e6c3da874b09323ebc2d1829516610f9e09a81438a46149424087350e3504d605585230a4e1c9c5b186b70d4a3b62056c0ad22822d02056c2a3169204d405584990ac2009c056839b0f7646f45af85c9092e1dec36d863f1f862d4421383e6815b02ac5a28b49004e158415185290a4e0f04594849908960e7c3da874b015a1b6c24b8b5f0df6050c77d8b62892f1edc40d85610b920f8e1f185ea815b0a8c0478523037a071429280ad0336144a0a1c21d166102b65a4802701561584225839f0f6a1d2c3de87610f661efc3dd8b45054604d4294852707822ca403b849914fa148c28c852502861dec1e486c507ce2d7c8bf85130b52169c0b387390bfe024c20280ac87cf02ac24c80270ac20e7c3dd877b0c7e1edc40d87b50e960f8c2f585a30cc21a847c78b6287c7187c59840ad8f6a1d2c3d98eed0b521a1c40787a307ce02b405781fe82872d142e485cf16562d7c293852922ba15341dc4135968a01dc26e808f0156148c0de81c50a4a14a40a1816703360cec1f18b410ac2009c09a844b0a160e7c51d8a1f14821ecc3de87bf0ec20f2c04985c90b9a100c0f087fc826b2d140de81c5011e050c0cd83e3168202ac09a8a8f009a130c7bb8b630a9a155437f8682826b009c2b085290a4e2d141e08b2900ee126453e85190446010424b839b16c61ecc3da91871dda1efc3a2874b16a208041e5813501fa16a42d388190b9a1ce430143e380ee02ac24c85230a4a472c5a883e30a1a45cc37f8b5f16c615742e486410ea10f8e05585230a4e1c9c29283e2828702ac29185270e4e14940a18b410a1e0f8e2408b630d6e1a941f14143815601dc29185250ac2009c1cd87b30f7e0f2c2e48b5f0986050c5b144c381561c9c292865f0d4a1adc50644978abe0104111801f00ee0e6c3d987bd0f6a3bb43df875f0e9608040ff83cb078e01842d485a70d1202bc30085cd019a1a8c82283e68547023c0de81c50a820a8c5aa819d092d126629385290b0a160c59483c11689125e5b180ab0a461c9c35b86a5092e10a647384e314210a8e2a091c7085215041518499237202ac35285230a4a327c25f8a3b0a4e14942588a3089831a943558c1c893302ac64184990d4a0f0a24cc7270d6d0f0e29185271db10ece2a485450765)) (q (ReplayFast.packedGroup 6 0xddc7984ad98b0a458a565c027073d0dce1b99128957312ec85c4ab588ee2bba51ec13d147923e61a688f8954b088c87c4a9383aa412a3ebc7430fad2a1605b8ef29503149477343a987522e0253fc1b5038203ba53ec36514f70dac0ad833894f315847b64a758ace0e72093c039024d29ce34e909694df16242c5872e94d71a2416a4a698ade08fa531c4fd20f1297e040807d04f929760ae84d694b701541dd4a57837e06dc0ce4a558ba215a42ac4a4d8b220ef2520c72d0e4a149c09f84a7147f01440e84a3d84120bb251bc1e501660742518c23700d9275e11d900a92df3c947b9856f2289259e29480b703a1259635090be92bb12dc2578a6e9207445c31e48ff8c1e156247ec71f0f0920e63a1883891f30a6481048e983de14e2460c08104a1203638f870282ef054c0bb464783ae05d20bbc1d702ed1916115902a815b02b4322859d0aee050c32340ad8782203432285230a4e06f40e284dd015a12543e9819d118228cc293852509c628c2460c52711dd02b64068645238615dc2ce8b0d118202b2406c59d0c8a15dc8e183c1101a03d4460d0fb028e2afa406c5771d96191c07a84c5092a43ec40681471571203629385251181191e07a90fb0c8d1ff607c8a848ff7064c84447798cc20e72322c59d01ea0ea440787fd02260ea429185270c8a13743bc848b23991de6292864f0a4e11240098149028e0f8455246458c8a125c323c147158919161e087790ffa1584014839d0f6a1d2c3d987e10e8e148c2938147157e125407c8a0303ba1f2428c84bb028e12cc2d18abf14f60eb421785ff08021cfc3228647101a1fea3bcc77911d2051c55748e9901e0ea2258c6510cf90f862bc822b03ed0ea62ce83e116e603d41d4814715250f862ce80f50b3a12c42b087fd073a1ed43a583e116fe0f043e485230a4e14a42ce917d0b46186c47489eb1406100420b8b7891d3148c39384951f4a2dec24b86b687c3149c4ee84dd0782044c1ca849516f60f8424891a709ba044c29181bd038a2b7c0ce816b0966238a258c02901e910a6000839c87c3149c292859d1ee2461c5b580f5057e2e2a1d4c0310ffa044c2918527037a071439385250b3a0ea45bf83e116ee131456f819d02d6237446f88e311c212c4270842911d2230e33a86b687530f0429387270b3a0ea435b88c313fa281c23a849516f50ea62bb848107510f861e08a7f0226149c0de81c516fe0f845c5857711f2459c56f819d16f605ac24a88de87c31c9c2ce865f0d4a1adc1f048f9898a2ddc29385251d9615dc5bf916716f6125446048c38d4a2e2a460c4bf14011ff62d287518ea211a42358c568ea3114c2d2844b230e11a462045a58af6112c1d043c18b3a03d41e081470b4914461af8706878347045ba83c10a9a08b480b43c18b3a47145ba87fd07821d4428880f5101e0b1447e48b588ba0e7a3fed1c516ea1de440782bf11f91f262ce857d0b0a160c3fe85a5238a1f2407a4751a38a1d423e4c5850b061ff42d2857d16ea08b480b880f0aa223f416282c7057e14443e483c0901f08b48794809828e03d23fec1470ef11f2639581cf16ea308c16c82af055a005c191827d04311de62ce80f48783149c29483c08ea32dd4118804b221d1cee33a836a8e6b044c07a471b8f6e206c2f545cd832a143a1e0cbe707822daa2d2c5270a522ad41e08a928a23149c2948c0307822db2261c2311f891096776875687c7155c2a885f88767020412742218ebe1f220b9c45522ad04d616c82ac825b15cc78b40f5825a469c07a8134821b15ec7c540f5825a445c1f1812d032a148c292850f07c604340558727090a1adc07a8c9f0d4a279207ac3e3025a03d439384850d6e02ac39585270a5205cc31a8221159e0ee2110cc5d18d631bc30e86a5142903d639383e3090a1adc096819509ba125407a41738e56148c2948637082d03d6056872b0a46149c2928529140e237c4f58a0114061cec0a9817307fe18d407a412d87c602b40558ad90b4a2c742ae812d1602444c591918d04421a941d9861f15d508868898b23015604b4580810d161a149c39386b70d4a12542288a5e825b04b42d28b1d021a2c34055872b039e149c0de85250a520f0456f85cd04422c8c7928427046e0e44575863704fe03a430f8ccf09860a2c4b0895d084a2592110c5290a4e0f0456f85cd0aba0434586918d08a2088441685110d8b1a9433545118a46149436d86df0a22065c57b45cd8aba112c241848515fa2c8c8c682210f660e5a110c5850aba1c6a096c0ab0b4a2c742ae81cb0e4e2bcc2e682ed15be161411086c50d722c8c353918d025a120c57e916f10261c6e40384990b922b941ec8b04825b1b14591810d161a00e4228898905a62bb4081812d032e0b0c57b46c5884e3b7457b82b515d91a8e2e488068767160c0868b0d089612542d188130e8e1f841d988068b9b14a429383c116022bcc2d28b1d01561cac3938aeb044a18dc30f85cd045a3c9435c8b230d4e24da2e6caeb0b0615740868b0d1512010c8a188130e8e45222d2d17b20022bf224cc55d22790f8e39085a507c646641f185a5015a1264351871b0e6a00e40de8fb10d8a0e442e647358e561c840e781c503263e2c7c68f0104fe0dac1b4854f0aa20c2c7cd8ee1003240c238dcb11163a1b748898b228d8b32ec65586e31865) (ReplayFast.packedGroup 6 0x322c0408c9a91272aac449828510e934066478cb18622325e50a84bb141d323e4508297135d0f0e2b785790e4a3e341e18c82928b0a4414189449907228414989249237246c41988669737325c6474905844a320c0f8822b0a9e15344828cb1071234045958d9d194a2e6a6cec2891b3a36a64a884bb12a936765f38a678c2e105a4b2c96514cd3406144829b1a0221c430b841b0a79340614d8cdd913e333e25d88a2996324141128c8305120a6c14c888916f624fa652c41117992dee0f8822b0e4a2dea64dc417014203b264bc6230c4236ca647cdab0c3e36a2645c0b50c2e079420b80f099070a54144829b05323e34641838916562172641cf8d10b6241c59580ed0c2e31fe0f6841698f71c9435e4c6f85be0742635c13905612f9e2a7854d17cd1f1e3c187c71e75319e03f818101410b5e16b90e907052f360f6854f0a9a028c5e64c5d865202248214c5186520942625c72d0e560abc1568325020e07425cdcb9b0c3130ee0cb8128986f020413c4b81833212425bdcb7b170130b61ae82b09853079c04f4c158e5a1cac0c98f0a87872cac0f583c296572cac5f7c1c701d12f9e7ae8bcd81e202dc30c4bc59f7601825a4c5050e0509de38f820304e609dc381819906c62d240504bbd83d63d625cfc0430eb12e7630b841c9693006403f84c084ef09cc38f872b0e4a0d941b5815b031a2d2413b4b9b96ca2e16460808106b602825c0cb65016a03a418b81b703ca46741774b7b8a9e1cac5b280b511820204050818d216a3ba418b4b778aa2153c396871f06ca0dac0ad818d12ce02541278b4996920ce24eac199013d24162bc856f10d71c9435b43c38d6e0c6a112c2250786241412c826304ca0e342a7871f0e4a15e42b787050d723ac47408d5b1bfe0204127827310d60bfc4ea486b84c609946ad838d0c420a6414d85e910d63a9c44b80e314d12dce10182ec96d70fac7844b2b8a9e15343968b5b01d2259c05a86188eb3008c3ac4a4b809a457a48dc2970526245a435c299053617a414a886b1efa246a482c57b0ade241410d822b046e07c41318e9d1bae3404020802304c609646ff82651ab6156c5258ea701a21d6603087591ed927062f489c09497153c59588c0920b15bc13282631f1a356a1e1c225078615e4482856f1d820b0c74a4905844a0f0c4828a4a96cb02d413c49058e3e1c142a7856f046e07c41308255120a35a4703829905360204460824f04ea2d941c88ff103d601ba5b2c355112e0d4c46b81e5165603c2525c225078609842b78f8d1ad118963ff88250c490f0e2b78eae844b15e411283c30e3e1c142ce87250d72187c1c68a4b05fe2cf25a2c7bb14f12cf618289d29497167439286b904c6187c7428a170cca29224eac9d50cca274a112c57907861c7c382838d044a241414c8a3d86aa26ca427c2c31c1108962ce87250d720e342a8871f1d663a0c3538225109e07c415c82c51cee367408183a7055e28f400d8161066e091c48c89d3050a25b248cc2990512251a427c93705322462331c0b50bcf079407843c3909e086c5b2857b0af208ac11b81f10bce1c7c382826304ca156c5b583c316562cf22f3c25904c609942a785e70ab62dac4608ce3168a36e22f3cdf9118235521e1c25904c6099430f855b14962dac2f38b7716e63a846e886630cca16141e14b658af2213c38f870504360bc42ad857b045608dc0f88b8116f62cac5b28261120a34a46b18ccb05360a242124b7b8af6086c5bd89050c460a6c1448eb51a1610946ee4b81846e08ac2bd821b05e2153c5bd826104aa241414d8289170223046948d63084a332a5c0cdbb1c0a10946724b7b8af6156c5b24b79810202725adc1b5038203a2595c5510a9e1c7c3958b2b0102093c050809d04ea056c0728335216a0b6c5a4c107055d2cae19b8a5902c20282212c023008214bc2128060919307940cd484f909e188c4978291052626f47be88ac909f213c131884f0c3e099412c892f043a089c4648dd319ba349c6dc802f01023c9a464c8c91f1a34ba427c71f0af21c14595884f052a2412427c9050532213c7f8835512352cae5a885790af6156c7548e9f1d6636740148473073a1ecc3da8eed0e962d245958dd90b0a2d6c14485a696572d446ce85791d662cac15982bf1ced2dce311854f0ab62d145b98ce304d20eca5bbc6230ab637446ed8cdd14f21ed43a586a50b592dd602683bc96e716142d38813102e3bb43dd8ef907352cae2a8854f0e3e2324595833705b2042c1574b49844e2d225b5cd551a4e2d14662490586aa0d4c1a389051fe227525b2c21b1d3e3c1c5a28d0296bf45941cd4b458b0a2d125adc52f1dee340c0228ea316630fbc79548c98a9e1534598484f85320a6c464839103d621ac1ac884e9193246c1ac88c896a300e40f94b4d83ca03a25a4cebf1a052d160118a79161301043d987bd0f6a3bb43af874b16112cf62ad8ea90af608ac11b8e991ba633f42c28f6d20f62c02598c273042a00541274b2b8e3e0ccc19a82730112093a58ec27304990ace2a8854d05b2443c00b82b2962f158483e420f817a083a3b4c28f0ed103560ef80d48d17158c34548b5805222d2582c02707352c062ae914284df180413748458e822112577c46714e929562c48a5492bb12e44ae417789c605da3fec4590ff92b962b08ff895bf)))) (q (q (q (ReplayFast.packedGroup 6 0x3d726fbcb75157212cc74b8a0698bb12ec62e4a678a561834533406f806a01ba4c7c98f04c609546fb498f9be209647414933931e34ba430c8611265207e1a4881e870707541a483829e8b1bec2fc4f3389ee08fa798c5550aae18623bacec119a91cc60ba87750e613c9e0db84a49e433da40fb802f01d93c4e0e380f0886f10dc2524f07843208fa77dc6710e053be627c85389def17442f94ef38bb60eca773c5890b793b7e2e885f49db30c2c5de48ff8c2623fa765c1ef21993b0621b813f894a128409f83bc9d6b196c2ac4eb1861642343fcc2030ff13aa60c180a09d3b3c641894e97886e128274ac2250be93a4621b8f18927f24fc14388889d1f0d7c382413b894e04ec2504e77810a093a50cca190cce27fa6eecab913f212e45084d9d942612ec50c4d4f929612e44aa42259b3a08948728ddd044a353c14289a69bbb36746ee90cf1c13278425d89e49bbb08943068283923a0a0c4a44ddb9bb60a44141893e9bb7242414289129baf0a144384a658cf229926e8c503205136766ce88989b5312e444d4d9d850e08946a7c60d1291352e00c8017018523ee438828310b922160a082ee8d5b046c08e88fa86df17f47718361110a2314361836f0cca1ab2680cfd70a65219614d88648443010c883822100c1207640e916c991f0a2414d886c98ff17dc635c70111d1317614d88a2989706d426b4c29942a305625c89fa96ef07944b34b3d8a0a124209dc13b088d0eae1d58a728faf04c453547438e863d4c3eb42258aea0892598c35311a92c7662e81d094e3010c4c5cbc5137d0bee4c089af05f6285248cc4bb136122fe08581d09127161c1da486782ca057c223484382820bb241ec01700d120d638f835f0e111e662c3879890070664406432582160c923b8c35110051bb60748c7f01d91b9e08484468787199439987710ee620d442187310dda1c441e146ad907a1b9a1e1c61f0d5909de1de80bd04f108961e1827710ce224c11248af9f5e41ec1cb48939eb206dc5de8fe70e4a15e42b7822d0d720bb44c5886911262cc42538309117e0a6c53b8897896629c2449c7250d722c7418488ae90d321a414d8892844b219c13b83c3044a225c48c4969934e0c1c4f247c78b0e01143e381fe92331c942bc856f005e08b435c8b3d1c02246462e8968967b1c9435c8b2b861226c414c8a1492d3154439287f905da25a463582e8963b352c1328e90912f219c13b83c3112e0892570c9af05f2260249bc29905362232482c2990536225244bc02b0a9e15342bd85790ade08b444b806301c6036c07089050c3224dc0c0807f06c6057c34249378a9a1cb439581d1126e050477483bf01060fda49bc54f0766154438f8b7718962b82482c0db01c200ac60a80e30e4a1ae4396872b18ba2d9449b80811c021a146ce8109142a3c34246890492db06641b549378a9e323c8414897845a21bc0158d0100562de413c48679d7e09da184cdab21821a941328d4e84ef0f0c1128277112e3d645de81b7061215bc53487250af21ae44338c29126e224c101830512da0a1c463493785360a244348203060a21da434c30505ea2202433c54f0a9a1cb439282731bae2c72184c56f112e2ef442c86171fce15e420e8725177a1ae41848d9d19050c26434830905260c1449b430990ce0c24463486985360a541828868912f2cf46d4856f14d2153c2a6872d0e4a15e435c8897165606dc0f283631ba224646148dd7864646dc1274dd1840609cc7008c28912f21bc1018273112e30a46e8829705e621fa6e8c9d305ee25da614cc291aa2095c6fb489790de185c14c829b10f2225417b8dab0cca199c44b888d14ca10726d5cd5304ca3a5a6d4cb3d10662cac0f68a67120d30a613282591a592cf60768b7a84ef0f0c13b898b9eb22ef46144893860a0bd44c5486185360a5443042778786089413b894490df224c14c829b051221ba13bc579006a29a42a882771915246648c8b3d050a0c044b64919860a24626cecedf1d22187c74743c3994a0f0a647c96911812dee5bd8c8e9237020c04e487590960bba42dc4b51409216643a829b05120a5442c4833923620cc14c829b10b5340605c809c994b08dc75f4c9b9b520a2464b4c8b99160a64144893e921b17a44f34907921a0a641448295120d254e64d89250506254a64dc289052a24224a2cc9b1949245e0b28338921b251448b8285121932c602b8214994b249414889ae99370a5414c8912986f17a44984bcd80821d625c2c295053621725bdc29b053222225a4c0b9186d24ce499829311712aae2c2852f0efe169a16bc73d03b60b5a4e7c9cf09662722532c71f1691241625d84b914c90f0e48282250a9e15341e18aab07122dec5e68ca51656186401a8f8d01ba08ac5c2827896f714f420d861716f531760e08c5d04f12f9e0b2815d06d121d65f38867050621d25f3c287052624325bdc8a1050e254a192c32505612aae1e18905044a15bc2bc854f0a9a1c9464781ed194a2cac30c8f8d0d6e2dea4b4c969038e42724b4c72d0e561c940e8909b05dd0f0e48283c3196215e42b789051556299c4b4854f0a9a186443583ef062e12cc4d78a73050a2582570c33915c21c0a555c225120a0f0c6808aab07122f9a555c905078608ac68081f11556322e4d7828512a525a64e7828512d12aae076861716ca) (ReplayFast.packedGroup 6 0x39ac2308e4e93671654397499b94de16f219ed0eb067924de813827f0c2e317219ec9b3067a266a45cc8b9052e24da45cc8b91119231e14b88c686830d1c1a048b9853222e249bc9371385274e48289d2947b0d1c51e50198aaa014273ace751c9239ac2398d808f1315343c443a380760e8a805c5dd07a14006285870a90eb1c7c31b479d8e3e3fec31b478b828229cc78c8cb110e90cfe38e86b686431c7437886b6835f16d42d78f60834f0a1419f82430e8218040d3826d035206bc80c41a78f163d8c3ce87a50642069c80f4ffb8b6216dc7b040ad815a02aa7fcc5bb0c75262e021861f0aba089c4c54b058ac22c126bfc565160905560f181548faf06546bf429d83b20a7221bc695086d0bf617e87d69fcb181481e4aef80462bba6e8c6cd1ba1210e34e8842996316646584a4d86be42b21f7c3ef1499170631685c09faf16442ac453b83da14ea7e2c6a90d5639ba7e1c0e30c793ca6794846708d2361a7c2c04d149920fe41f8fe508d2113c6d74f778ad217d266cc59107e22dd2025c04b19b13d7627887f38fe61eda7a9c57503ed39d673a8d8708da35e273ac47108de393a6f7c63101d9200631780ec81d707b420880ea8b2702d407442138b26084a314c73f100218a223ac4750a6136d60768b5b17de36d23d7c7af070d189639f86250a65364612f8dee9b1f1ebc80f4b1d9cea278a3d7c7af1639343603d913882c7058c8954d0784d61092682cd8f1b2e116c6c84cd98b260852212c2230849334e669847308ba3a4a669ce8908be3a1a668cd0519a2334c22d8cd89a0b3414239845d1a193416683845f1a093ca6727846b1af135fe01984791ff535ee6bd8d811af205cc6bf4bfb80262fea2e0c5890ad21702789c9c710b603c44b380509ce712bc501460f8c1e3d5c7394ec5924e12ec4914a41877229347488ec5099a290277dc27311613b165268e91002e111a4c6c043008237124a1c65b1285233e467898d11a13b066f2825f1c793aa612d8ec51bd91eae3a087ab20413a5e2718a26919f0d3419f88ce888704242214df784864152503cdf713fa12bc5034e918e4a164409f8c5c9b5b36b422d8da28c8f054c2718646870f1d041c34e75880227626efcd410d4e351258ec7410c5129ae087848c917f1c7c0af88bf067106b653581ad063d299627f8702939313f48034961808a0802436c4ef1f090a2e145886c8d8313f4814435786ae1b020bcc11b02f121462828a650f8f39d466a429d83b6074c428428f8f8e377a145c28f053a0a2a04dc09b1e6d250e0878446927313ec381428f851e25da449c04511252256015806890db21e4436887e9103220418382fd10f1220644a82f911010a3e147893885170a2c49d486d851a21b245ec62d163921ce4a188bd10e5250e4a1828f051627224a1c943053a258245ec88f051a22f2742c105091139d638f8efa9a1f193c7c74d0b8df640324c6c343131925ae2b885f0917f1cb43958107117d258e06f900892bf08dc11682ec912f257c4b1889712d5258e4b1895f897612d44af496392d612cc4b14d099a12188c30f8d0a9a1334243108d0e9ce702dc1fb4059816601626fbc4b9096a27d26dac967082d36a62b58ee69a9f380464bca732275320e246850e98ff00641584c5d8b220ee25f7c1b717dd18662a6861895730aec73a49cb9d0a363415f8e72938f06dc7894965894e44ea4aec95d1572259243ec65110f9258e4b1828d1395257e4e3895e870726ac4d884ad135105e61a4838320ca05e260ac10321ad2e164d789ad080226d258ec5691dcd18662a7861894ef19e44064a6d8aca1d62454c72d0e3e1cac4544a678bb20f524e8c0b7082d25ae53b89d1051a25aa4e3ca6d051a271a4acc6511f1d253603f807d03a1251e865809e92131cb4395827304ea2c7247dcb8519052316396872b0d1239dc79448bb801e0044061405180a20ef2431c863050e23ea459c07f1d5122c62ed824e91533f0410c489d82f6028242dc1b520ed0a5614a885b13c50a5614a89e490fb3ad424648778c0e17e2398c011049d0a56398829490e307b441b4731a1ca1cc23bac77510ee0a5c4a34775850e0a1444a4295852a1dd4430c8a3050e25523bac861050e089443886090c161c9425c84b511361dd444e487190c20a1c42d88ac90c721c4149890890c3216c14a822512b2182430587251a9e12d43ba894c8e6312ec4f046c18d82139c0a987308f2b3d6c076478f8f1a0b2a164c7950f1e0b2242dc29510ab0a244a446898bb6093214ac2950c1a285411282950d12183430a86170e4a3eac760885a8d13183414a8c148bd3089476f4295852a0a644d3429593ca0a5430689e286df08940fa429586de2ef414a8319177a089411b8c5c852b0dbc76c8294878714144744295852a24721b7c8611d620a6c533861707860dbc7a48da886df3fc419d83610e7222cc43e88c50a421a242f4836e8787299c4318f83067618344308eb110d20a6c25c88e918fe22a41e18854915307bc41b88a68787137414d811b117613e4458811b03a60a6c1e1817502a622a245dc8bb025219fc2f486651b69219614d887a90c70a6c4554861852a299c306822510ca3eac7f3831905360a5425c84b510c23a444314c5d9f163cf2533c60d0a56325c14c891918ba12ec30b8615044a1c947d58df714ce)) (q (ReplayFast.packedGroup 6 0x27ba34ac5570d0519363f984f28c9707ac1c544d98236238a1f8c3f1087d0f3e3688559079e13621f8d03b0a3a0fc431ac4f913bd0fc61f889da8a3319343278a5c89df059436c833487e3147c277851b07e228ca0bcc2ff02f113be1f884ef07fe298c001865f0e2a06c40d5870f0a3e14f429b84fb1356237c504840b86a2102a277cc7307e30fc40dc83ff1e1a10fe28d89e0881713bc374886c881315e447f43f187e231521fcc57707410fce2b887de87e30fc41ff878507e60ffc1fd83b70f0a0f3c001851907f2156434a864b039212921fcc64f0ab10fce22580030a360ffc2bb85710ad618d41f983f918921874507853709923bc461443f9800615dc2b883f30ad6146c1ff840b13c2187429b84c9089e32521f9cc4f089e118464c84c9194d0fc61f9800307fe0fc432788fe87e715e400143f18e4a3c9c25283f111f9000e41583f307fe3c340dd81b9036e315400184090a320fe434a872511fe10fc25246958da21cbc3c28695206120ae29089d887f315541db90de8007148428f89eb07e631541ff853709f2147c4fa83f307fe3c340dc8c550a6e13e481690090a7a1024001851f223a0e8441583f90f0a182c43981b10356147c4dc88ef06a22a4c832886ca23b0fcc1ff8c550a6e13ec28f8a088fd3118c3f4482b88ce118c2288c43099230fa151c01105450fce290851b13de3154204851907fe0fcc415843f11fe437c24d83b70da215641e78785039a1cba86fc8ff07ea0fec1e781c7211744e42ac43f38a3e146c1f98a0291fb06fc0e388fd09b50fce62a83ff1e4e0fcc392871f07e2437c25243f387fe3c9c1db8c5508121b441ff8f2707e6127c28c81c90e5d0fce1ff8f27076e315420484a50e3a1a541f9878520630f3c2ac43f383820fcc26d4f27894612840e3872507f53bc678686911e4d31ce28e851f1401315628e89de97e743ec07646d58fae31ca368c6d10daa15625f1c0b707f52e263e283ae96c3159c62a482b8a3e146c5014099806a02623f5c46318851fa62358b528fbf17542ac462198361f8c3f486208fbb17542fa80351056020c7ad903101390f36290851d00f6173c1e647d98aa617d2002c3c5000a2b423adcc990fae2d72310c51f0a36456a205c5210eb510262bd85750fba188400185210a36313c20587df0fb22d8420447df8a9e1efc3f083c51872446c5c48c3e8817188457d856f0c42313c001851b0a421fac20587d90f7e0f1461c87df0fda1f742a88c490a3e146c35284bd089611ac2288b3f17c630fa3f5c62117e51f7631087dd0ade31223eec6210006310c290851f0a361a9423184bd0fd61f742048623177532e60b3809e98db1ee41cb4621800618842ad851f0a36119c3528397231e12f23edc4c913bd0f1e290851d078d1886001855b18da15bc23385210a360e5c3da87db081218845e84cb588f23f1a64ec47917c52b4628e851b15a1315622d8c5499033fa41ce4c6d8ade15d46574c55873a3fa460dc51d0a3e19042154b898c82147428f8b8897e7033c5dd4b8988a210aa5b0c621177515b628e851f08b619042b68f9095a31b74278456d9fd210aa001c56d18aa000c568803180623bc2590c07d01061e121e2c5210a3a17241e240038006051c5b048158a42147c88e456d80062d84290851b0f621ed43ed840b0292051c0628c1b14622b421e3c077078d00ee28e851f01f210b2002c7bf0fe1000e002800318aa32e401d852107fe0e942b68cb50c3a1d6e4f18ec713b110ce02183ae800b000c62a85731e8d000e290851d0a3e146c01c8b891642422c65a85610eb62b445ec862308121f643ed87470f7e1f843da839b0006001440a83c718da32040268083003604140818c9d17e61924219475ba11632d43ad822717b1422e01c8f6f13ae086c3ad8ad09713456456880270072148428d8bd9019e102c5c487db04761ed48458cb49713009c290851b1711456601380390a42146c3ad80cd04362e2620587db0f6a3dec7a98cb88eb700e401185210a3645643ad806100822e2420587db0f6a29e465a822f1edd1d6e290851b0eb61f74205515981a22f621e5c5c90795206600f80608e8716143d988191dda428a299c73f0a65078e0f18742880722644f0840313b1455e336867311fd45261bc86930e5d423614b908c9ff318347fc5123811a448a8a2c413016a3c4489ec0572279450e2da85af0ab13b961128ee49d9b3b3410c513d8b320ef289cc699094d428619590a0a1cb183478890e504f544ae2a9854f0b8544a632a82ac94332864334866513f931be6378f10a24309ec13e80bd042d441e00a80b9042e3c4287cc6570ca61cba875c6950e5e195c25450e98ba617e2865cf831fce432c7fa860d0c8a15d4788827b0bae45441ae90e581720942868d15f0b1a014402b8f10a1973f9c860c239025d42fe2c78fd5061a085a85cc89900be2472856c7dd0f6d4276326864b0e5d3f561198fd4a13715e434150978d9e0ce2846c1df070b0d3c1c250898242048c7f550878ad216f283ec68f0d1a156283bcfed0d1a19b435c504b8842424206bc1df01ad1e2e34e878aa08b141429b501d8d221ada06bd01d01ad410e207860b0c7540f6380819ca06340c4209860b13ae18ea818c413016e179a810c66d0d6d407e34884a698bb15342a8813f0276111c00b83bc9387) (ReplayFast.packedGroup 6 0x23c426f88eca3a3155c2a885f4a39f010402183c0988f003c6234c41988246845f246e78c2e14a41bd86e6a3970dd487c51c9996229ca44ec56f1139471e2bd9052885f03e422e842e896315ac35a84b0a3871a941cb90478f721ed4408874b108d1c4e1368713208d470634886baa25f3bb43a58aa505a244ba8dfc11b1a29467e21a84a2947f21ac31d45e180aa28fa046c08d0bc2093a854c0bf00353dce04b88c8913b08e47b9407f80fe22724d9c7250d710ace11582b303ed16b623c8fbe8b5713e429c81b7215114fe2d6853f0b5516462c889b2a04304bc622d02b0c6d29960138a5d07390d9e78783668733009c1cc487d8386467a3a1c55110f9139e88b8c4486a30d44273421f843e1d0a484c6cd14c9231648488c4854f057c1534c298ace30a2504c5231411324634690209697000c5a54bc380062f0a61ec00318792aee0018aba991b000c6464c8980063222604c00318112c1e0018b06990b000c6484c71800631c262dc00319092f8e0018c5a94831644520487d8aaa21f2307c60f17c505e60ed8178918b176c462481f83aa207a16bc2f905ad17ae2b285eaa37b02dc3c241e18e7e07828ddd09706c5423639b908c81af02a406b473d81521cf23d3c76f0f4e0e0281bc6cd0e0d1cf639e80d6949307a4283819c94430c4403642a7854e0ce2200ca45144210045245011866a0cc42ef83b293ff065404190368e37151438d47698c5e42721a2c9f7132627fc4fa834512f9135626d84d50d9a145a3a0c1db0701101e3a0901083c307842038768a37316ec35c4d0d8f7e34323a9c71f0e0d0db61b681530ea546de34982eca36b1c7438346478236191a8d9c56115ca160c7d651b18c1618da8d6c2950c6d3ade285848e9d27105431c4da39d92368c2298eb6889b11346d04e879d0e119c2278e92a35702dc1fe4d658e6e035a312c1d7080217fc3124d61946635842288d6482eb07540a98174a33f0714397519d845e085a8ccc5831de126e634989b8a32b15947b649619e5e0e722c3c58712c1464e35c918d8e3a1c128c5c1e72199461e0608efea30b0c341c65183861a1a4c17581b7072516be2a685550b5e23f28bec4911bb945ee37a872ea15b15c48b3440da15a10328bbd0f9088d34060eb84e31a0145ce2ef824e9f0b1bdc5ab481d8c163e123b8d1af05dd13b6276877106a220743d3516f8ba2174c397516da2da241a86fd0df072145b641982951e4d459e7d585590bae09f28b2c6ef0dea12428b1c5d10bae406a83cc19520f1452e2a7914aa2c342843974ea18c9e111a744c66d0ce615624e9c1b904f9241612885570561231e4e98905118d36667448d9908ce367a744c46908d63a825c0d1a717013a1e74384511d11457637f909aa2b7093c12585df066945661cb858522c945567d886be9e130f6c784511d846e43ca877c22503f143b61128ef6a017175c80550df837209fa864c0b701620f5283fc02720cb15842c28b5ea0b30a5431d503d94be028281dc64f07e540c6392863aa0170f9c126808504fd25ae37d896a9fe71a4435e4f53867e1c127a7ce6308ce3912793c0b504fd3c5601780689d5302dc30584130f09208634884a48dcb43b420781b90f0a175478a46278dca2084313483b867634bc41d8ea8910b1a744424ef18cc229e26b3ce711b2235121a2c34505423d3c86481369a0b16148b04c6388ee318a669c22d005e01aa3c7c01f0f1d32ae1f4913c995316d483e4087810e0fb41e94c938aaa15442de44cf899e402a63bcff307d20e940078011226a0ef25c4c043092a2e242164c638c9e13242234c4d89d620e23bbc1310eee0bf234ac54f0d2931161bb81bb03860dd41b1903d06c930a62368aca964b0ddc1ba8b24982344ec5cbc52720b117c622581291ce906a62a885f0833f07940cf40d98ae207e2069c0d303520362273c73702a6139c5cb4beb9f0637725dcd13d14e52e8e7c68f3c96ff158454a4b558a9a155434141ad868a06b2373c0c121f21b9a589c30d16231a4c35e4af999a63412562c5d507ad25ce17a8972952716ec31e4a638b6616e42ac4a5da0fe024a519c44f08ce359a511c5690be216fe2a9854f0b7d283e2a9854f0b7928261bd860d0e5d26e62dd830f0d7926d634982ea920341840cd48fd99aa18da475d0ef03fd20ae1f48a4a901345546268bb904ca09645898af88e1f3c0c016812a8d4723b451784ed145103de4758809158a03dc58880f5234e329447e40f7a282311447580ab0ac203d4014839b0f6620ac63b802f0f9201dc07b8b7f015a08b4655870f1ea61a8c65440f7a282311447580f5005203dc3a28901008a318a4c5c0750e892026475880891fb32ac1628c1091d7275c562886d16aa04bc11c8145182121b62b7905290570f64262917717462c4412f8ca88fbf18cc2fb478f8196262a374c5270a5206c207bc0f901ee1ba2387c6430c821ba65f591a1192510c63208430835b0bdc15086c30cca1e3c3c9879b035919de0ae81e909fa067a337c6910941120633b866f0ab1102e1bd86150e5d0fc666a863a836316341dc41ab89020fe2001c3f10a4214744f683ff0dd214f441587df0a6e1ba41f880030cbe1c5429081b103561c3c27c840a8fbf0ffc3748a630fbd20ae27d8536881726d4511840b14351f7e1f8852111d51ba628d852107e2))) (q (q (ReplayFast.packedGroup 6 0x71403d8337001a073c8a080f5004a0a0405581cb23a606f464f8bab15a6315c7e780f900ea473c1454281994a072a0e7c07b001a072c0e78237223a460486c8cba839f1c840e2807b066e00348a080ab0f92072c8e981bd16462eac5698c571f9e00d488b882f056632ec3d98b8b1dda126411190a30c7e0b4415641bd81ea072c27580f70e56073c29185270ca215e48d78135055a004c14081f706160c3c7c786fb098a224203dc1bd001a072c03d842f015603d43e48513223a15e405681f504360f645758a89161a00844478afd0ac21174584882e87b3072c88e821b07b2098454d43d9815a02ac3e480f507b2473c1308bc100ee00943288bc901f21d243c090a305a2114a289c07b164609845ed428ba01e20ba0dec00d0396474c2918527184e2cec61980f9037a1ad489d41bd8a2601ec57b83d9184a01dc0e591d316760034619911d15520084089828b05961e343c986510e56073c29381bd015602b43e491cf044623ac3a782690f06428c1688137055e00648578637176e0e4407488728a27003461985790ca2072c27580f70e561c840e785230a4e071419b91af026a0ab4009828103ee08e4185830f176e3e3c37d84c58c6e225a006c42f01ea0b1c2e58af700f600345ca407b806a072c39581cf03f23e342a7822b04fe0eca006c5250a4e072c8e985131ee210bc07a82c70b962bdc61380f90c8202ac2af87c90a521df42e78aa90042473c006807b098a30922e7c5250a4e072c8e985131ee210bc07a82c7184e117c32080ab046e3e1c80b8c210a9a46cc8e28c228b97149429381cb23a6144c7b8842f01ea0b1c613845f01f21904055855f0f9200943248b9500ea14a4403877b0f661d3c8e78aa9046e3e1c8c08c211f2630c2294c5250a52172c2e78e971861192621780f5058e19248a08c208c93149429381cb23a6144c7b8842f01ea0b1c1ec8c2500ee009461380ab0abe22d43248ca51551192621780ab239e1ecc29285270396474c2898f71085e03d41638c2701f21d12289c11317c20b1c59a442fa182072e14581cb183a10bc5fc82c7167221b407a442f885e0a2c0898bdf0e56073c2b78513064604bc0fc822f002209fc1254513851610bc2b78f8b17220a2c5798257176510be14585250a4e044c5ef8f711816072c60e86410a5202ac3e4855f085e144c07a8f8b08be2bcc3248b910dd230648ba8c072282173c5ff88070f662b2a374c28b039630743e485250a4e044c5ef8f711816190424c87b31f2644cc5ff4649837a0c8c7ac83648a270a2c292852702262f7c7b88c0b039630748a08bff08b613ac07b8701183210bc05587c90c823e2c5798f930f6612645c8832303f200440098904885f072c1458c1d02262f7c21784eb01ee1c0460c854f015614942938f71181603d42bd8bff0abe1f2432085250a520f4460385c91f5a3c7a217c54f03960a2c60e85250a4e044c5ef8f71181613ac07b80f50aea15ec22f842f03320a2c5798bff1832072c60e80ab0abe1f24292852702262f7c7b88c0b0c8214a41e88c07159617247d6442f8a4a13ac07b85230a25072e145811317be194439381cb085e02b40fd82ed08a728e4157442f8a46149c89d828b039e06f44eb812f234e16ec7ac8bb301d22dea089c735057e0a7c14584eb01ee072c393811305d6307424b8579181610bc05584530c922db41178c530f89192614584eb01ee125c60586e90be6300a217c59d0a46149c39386bd2275044e6528735218222342bc81f50e6a044c27580f7092e02ac3e4821b111e2d040a38aaf157e1d442b08649073a1ecc3da87e10e9610bc25a85a89123051c54d488f89d6050c07b488da18202ac15f829f15a6223410d822b17162f6c4478f8b164622448a08c569123032c02085610eb1223e3e4855b0aea15ec4788c570c3e169c40b87bb2329223686080ab0f920afc14f8f872056315c4788a790f6a1d2c580473585162fc459c85cda18203d2255c00f211d0a2e39a89d70516052c54d428b8e6a275c14584ab0b9a052c54745cd8e6a275c15b8145153d12ae39a856f095608bc0fa44ab92be19440de873513ae073c25580e903960bc47ac856f0e561c9c176827f1c020abc00981f70b7621ba255d1a712bd0a2e0de82f11eb2257c39a89d709d603dc0e785230a4e00e4242907105160ad41bf8a9f0b9a03a457680cb111a2244255888e8b9b13ac07b84850a4614942e6428b8072416c27580f7090a41c40e7872b04fe0bc439381cb05da109c79289d70a4614945b88be105a6173455481bd05e23d640e780e915ee0a2c06585bb1101257e0de81cb05e21c9c4af81fb05da3d6435d8e0092bf1cd42b7812f20a608bc5c582c51651085600782148e6b1cd407a82c5232e02b41d481cb0e4e2d8c7ef895f1d7d465e1788727039607ec17681bd0d7a465a5b1cb63028a2b4a5a0cb410052008c5474b419682008455747c58b1e46722f9c4950be61f1488151d586060bfc4894125805a04928e9c89d0e692c065808bdaa3230c3c15745f3892a3cea218c5d70dfa17ca1e5c3cb001610c286ccbdb04b22eaa10fc21f14f10a361468d8e9d2f45d46124bf1a0a615bc39a44eb89d6148c4f044eb8a46149c89d8a2509d61c9c86c90c11185289625984b7144923c65f882bf197513ae259919089bf137c2758e9689bf) (ReplayFast.packedGroup 6 0x450412c826304c208e4115823705ae25345bd42d784d2031405a8fe10bd2358c6b48d29084a332a12ccf8b222e469c2a7856f044a0b5c1d9861f131e25c44d7884f1736202c3ba86a71d660964701480b8c3e25c4405484f84aa098c42749afa1ce0e3443749718c3e0b5c32582848c3f3e2c2a782d7076615bc88b9141045608dc5ca8b9b17162d7c1138b9085af3e2c112803514be02747c582250ade445c79381fb0456080c5f886371f16192c2b791a7222e1afc4b88e831d02187c4d7898105ae28525f8cf8b0a9e089480d88c11e4e08ac32591a7222e443451e47799d4609946ab405580aa1de25f4c1bb039a03c25f2d13d17b52f866aa82571bf12f7e6ad82571bfd2f6e6ab82571bf52f263968636978b008c2b08a7097833d7c2fc497185f60a644b8429791020a5c4b84bb7a0fa1ae25d9c6450c0617e25d7cb5b11912d8e1448b6d16822d8c1328eaf044e3a7a5d5d03903f12e6e6ff82591d5d2e5612a82631b76381c67282271c092e46681825919c52e2e6fc82591d3d2dc613f9095038e0214819825096db340c1328cc496c7356c1138d54961b09541308d231a6632fc1138d3091e323c47de4293961a3562144c26304c2332c6b48d291ac6089e1498289044d2d7e6dc82591bb12d0669382651bb12cee040901104952ce66dc82571a4d2a2630a8a88966b338c12b8cc4965326cc8734b238d261ae2586c0cf019633f2584c57521c12c062a6821695fb18dc112829519aa19b44d94af784ca032c68148d38122234a07ac0f501a23562575caeb04c609846a8450f8a1e09541308d2c95e72b8414c829b05ea21e2576c1fb042210bc17286450ab12bae6a382651d052b7e07a81451a31143e6a382571be10c1e1838b8489ab13542874ad3845e04ba55fc1fb0422050c77484ea955f08947c549058aea2412555cd09028a2e6a523d11701d90a461488a4680d708d40354aa99dbe09ea54fc71d0d712a6e1b08b7a8307063c0c18142933702d48b1899a951f3c241d84a898e4a089414a85d11dee3a2435c45e98bd209fa53dc2f9134d285e452829b142d0a4e113829b08490a461488293111129be2b88f44935326a414b889a900f17bc32a86ef100d291e489829710b928e657786a50ef71dec3da4a3793f60a644d4499b9d2a09fa4afd07d050125361c68311052a437a486c90d083d24fe3528467208e2bba49acecf121b3e0c5bd4905a2c617d2478c2dd097d22d62b08b5e844f01042c282270046158445a47c58c5a42bc2eb900b01121f12475c2db055d22d655585a7050e2f12448c0410b0a2b6a142c9a7050a2522447c62d0f8922362b4914e8eaf008c0308d0d0ead21ce49f82971bad215e2dd8f991372209e1598218903f149404e480b9f66027a403c2b30ab11f2635e86bf0ae241f23e2c5b10ad20f042ac47c38206006a3d3c11d0236215a3c9c6f7092d134e36884d28f1f46dc176858b0b791e063f684bc827f1a4409f454b8032425225fc42f055d0f2e2b185c9097e1904405854b0f9e1d341e5477d82c2057c00d477b8e9614fa3bcc49f20e511ee23d83f88ed312c485b45738ae618f401b8b6f01d915ce096857317e51d462dd8ff48e9f29ec1994749a2d6250a39ac1e507b11cbe191884a899b126c26584cd0e5706f42f083ee80a7014c02781428e4f157c78e47218abe3baa387c70f0e4236bc2368da08e43115422b8da68e1f36b46d846e98112050a357c90d13c5003600691ca8bc300342f04591801a164232ac00d0ed1192600691288c8b00348b7463f801a45da301c00d22f5173e00691608817003420545cd801a1c3a221c00d0885172e00690ea8a5300344cd4527801a31ba292c00d1299148e00690f88a27003484e44eb801a3b32262c00d229112c60068a36892f0034537445f801a2b7a217c00d0ca9109e00690b287b3003485a4109801a04221e0c00d20ad0ea60068f508633003441342b3801a3f02145c00d148d0a060068f78843b003435741d1801a3c6a0e7c00d1e99072e0068f0a838b003478141bd801a1cba0a1c00d03a1044e0ea83490f4e207a07cc00d02f63c2a07bc00d0bc20ef207acd27045a3312035c02b00d502b630183dd223e1f0a055c1531a0101ee25989aa80eb0ecc2a78f8a801b0a040e590c10396003403a872701561adc1d483c1045619147c6831905b201ea006c1cb001a02b46528a9a801b0034056c1cb028e1732006d141015a45040e5800d194a072c8e98075022613ac07b85230a4e149454f8f71190500368a0800d09d603dc0cc81cb23a601d408985270e4e149407a8a8916462bb411b89d71ee202ac35b848d0d4a087449a40f58396173403a8025194a43045698aaf01561f24352821d162d02b60e591d300ea044c2938525015a2fd47b88fce815b072c2e6811308be11cc620407b8396173403a8113153e23c4576878f175d01d60e5800d09d603dc37f807b096202ac3e480ad0ca2223c03a8427223a256484d8b410d42112c0a38aaf1536158410e877880f7044c03a81cb223a051c54f4075801a13ac07b86ff084e072c08980f509622cd2006c11309d603dc0068075092e46845fa4075801a072c08984eb01ee01d45fa8be9223a2a7c21780ab015a01ec0a18be480f7088c3e481cb23a6044c59a80210ac211744178b09175d01d60e590c10e42)) (q (ReplayFast.packedGroup 6 0x43340da81b904fa08944d98fab041e3e541b44205852a24ca04cc06f111e032c1b1836b0d9e0814841823f040e083c80d827d038202e419c8099044e1afc18442279f2a114a107c2950c223a244d9420581960dac037822b04f608944bb41f18dae1562037c0cb03e201bc1ad8205005e08b42a5420583e2032c037835b0ef23cf48c583611d620dfa037c20500de08fc13180b5017a3c52037c1f1040a4504758888f0436032c1168207041e01bc11391130af207e400890a104e609c47f3837b019609a443486a1037a144c83e86911f9209248138eff06d2107c33a825505362602113c1f11d620814116820f00de223c11382690d7e21a2134c86511c9089e0f88eb1040a08b4107806f111e032c829854f1f360064128835d0d7e21a414b8daa841f09cc79e8035207908168a081f1111e32941158311052a3c9c037820f22263ea4102420f83e2032c1bd8311052a08ac13f80b90b9e4284793806f041e424c65291411d62223c10d8269131e09944418865044e00e4829854b0a9a15441ae869f052e124c147422792e225cc66b82271b49263e0f880cb06f60c4414a822b04fe02e42e78f2700de083c65291411d62223c4c7820590ca08144b8498f81960a5413f80b92142071c849837b1f36414c082854d0aa21a7c44184a291eb052c0a48cd6915b3e8c0a48cbc853722b414d809111e922b655588ac9303347c65e8d1d2332346a4b9cd1f04ca36ca4a9c03516f10c26463830905330bdc18082988a9707e42a782250a960942102ccbd1a36089c68f41f196f6032c05a8263040a07c41af8b4d0ef31de47c541f1840a02d4131888f06f6032c1b1824912a600e401a81f1130208fc103820304e6257c4b94981816a08ac13f8977852a32447d549719a2209946b64953911e07e42bc82251e4e08ac101895312e125ce700893492e31afc7008b2a92a7089481e4205816a0814131c02f045a098c0fc4205816a032c1b581e506ca091c8a0837b169a00d455791a70332064c793822b040a006c084848f146e1c3c668814515f125360848444926b24d41328cfa926b3e8c66148e59a2e09946ca488f911e15d406581f9002223944868a891267274c7ac490d84560c4414a827a91cb2c241ae83e684af2394670814704ae330a482cd4904ae37ca478cdf504ae3532472cd1704ae35c2447c0cb22f215d41bd8f8b03f2004c43c888f1512420c13e81c103722204796819c911f21e42ba822b1551220e2c883bc91030d8c1b584bf212d21e62ba914e8d371a6c34b855890cb046c472829b10a50a3e1478ebc909f0d6c1b0837e852f0a5c3328a1686ff0a5c1bf8a17035a265c14d888290171854308848110d51e9e2ee81bc8f333a2435b47798a9e23023bac6b10379187e805827a8a1f175c2ac437f90ca26021b7c48d107e0b5e89389fc853321e414d8976852f228c14d8a1484c30ca404483e680f701ec4d642558f4e0a6c35640f58dee06f2065c0cb01ea098412a856f1ede3da400889331162093c12585df22560ddc145838d1bb5095606580f504aa0a261b7863684ab0954130c0cb025e0982131c22504fd098613080f51fe9098613080cb11f63e3475f8f3c84c3032c4a242598aea17e212ac0cb12a503d681580cb819603d411c826081eb032c12c80f512660954017823703f2153c12782850c963c8a12ac0cb04aa08ac130c38d0509095607a825922822d8a07ac0f5047215d40fc802f0196096412a8633071a03b443940f5819615d40fc8011215e00bc12c9141043603d45f08b3517be089c59c822b04c2186c1c68873018a03b42098bc517c9098607a8259019615d40fc8011215e45045f08bdf005e2cd41138b39045609561c68c8a81eb032c2ba81f9002242bc017917904b2450412a82611a262c3411582c10a1d032e12c821b04d2098c06580f50ade275c117823903f2414c5b6909316822bac007801d22be01043bc87990f061d740a2806115ee346207ac0cb1fea03d4144802f045a07e41c687748513032c12c80f515d608fc1018289071a2dea144cf3d12e60a6457040f584c609648a0822b046e424c14480b50dd9032e2ba81f90022032c117884f05ad032e12c857503f200bc1bf823f05ae186c0fd801d22f2098c8a0821b01ea400c2878be117be2cd489e856117b629c40658ade81eb09642ba81f9002200bc1bf823f040e0b5c405860d071a186c10181fb22f2098c1bd91410436175c1f385590da603d40de8b9720fa409c14b8e7d1d0233e473d80cb178903d61c6837b1a32351c07a8655058a357a07acff901ea22022f4d14f20050b5e16b837f8aea07e4009837b045617a41159093047215d40fc802f04c645044cd8289921a24d46e98ea71d32089c67e426384b2098c13082890c3e2bac1bf856f20a60b04690437f8c3e0a241bf838d15fa28f21bfc28906fe08fc1c6802f03f21dd61128f2716f50dfe14482590c3e2bac1bf8203071a25ca30fc57503f200443ba822f0c3e213e4268f110bae0f9c0e0888e9017183480d80b516b60f9c1e091668eeb187c144838d0aea07e4017823f0406081c8bc826106f6096451e85ed1ffe201c83b8e011a2e0b1c6a9461f85120b5e1c6890516f50a2612c9141047208ac11b828904560dec2ba81f900260b5c2f4c60d109a3c442eb900b038217e4478845e85af) (ReplayFast.packedGroup 6 0x156434f831904c60da24a3c5130a461232218c5d7086241f435d493b8c8a17d2499c569210e1e2437b852880ff00cc03f406f80de003449d8933016a275c11790930dd924ee006893b0b723e2a49dc933001a0a541178f26926701bc64549178ade3e2a486c7250d7523ee406828091d7163489c426386ee06f40e7c1cf04c5223e39481c9094d21fe1348b96844b275c5f4885b138e1da401a8f1303ca457c59080a080df0034142822f1fc100360068ebf00de223c43f822491cb41f435b488f80de003444788e521ce21ac88e8c7a91cb46b4037488f91ca01bc0068237005e223c2ba829511f63d647f388eb0c7523ee472894691d73c540dc804d0bf210642ea83fc91cb01bc43f893a91970194447c23722a901be447800d00de232c4378a2110ed232e447806f219e322a454cfef0d721a4c10c488f80de223c4548fe7191522a60378c9a8657177c195488f994a0032440c84322751b6636c891690ff41a4006487789ee15e435f48558ae2195434146e58b0a160c6e743278ae24532154c52501410a2628990a4801b0a240068855044b18dc14a822511c90a2642a800d051201bc06583270c6e08940c486e503e9062666a86070e3e26cc32881f503f208fc00780111152093c8c182a882fb06240be487386ca3e2c3a7855111d51b961888872864f21548d6800d801a0a240378862801b215403780cb11020dd419386fd0dee17bc2f6887f052a06f434d9141111e032c4408389064e1c048bc853911020c9c06588550bda0dd437b85ef0dfa21fc14a81bd0e0223ec14a800d091e24ca193c855110201bc06588770c5e0c9c18880cb00de220442a88770c5e0c9c1ba86e50caa4292193cb57064d1b968a08971119615d42fc85570baa1b9448686c11e9245e40fc8013088e24ce144806f107e226c143894a921b032c440835b10aa21dc31783ff0bc60a24037833b08320ff414784dd1b3a24341438cdc921b24cc4a846e596ae2154440837510ee18bc065830b12e206f42ba85f90aae1a7c24d890d0dca45e41b748cb819601bc4408375061625c442a88770c5e0a241b4857522a207e400984bf06722f9c44c828712ae253c465895503b20d5e08d8356921b32b448643279eb208fc4328575036a079c8a8832706d125c62e9825886570cac12644458a4611124a3c06f10e5220603788730513215444082891102215449dc93b0c6e433c14a493b80de0a12440c855110201bc065833b0bc6445c0768b5b100224145a683ff082a02c4857857505360a3c0fa81f90bf213745d980130ba6130c19c8365177a433c05cc30b1b3a24cc4ca80b912fd24ce25d81dd218e2662261c4c3097d220642a88810512220442a893310024082499c8811f1921de31d8ee510ed24364418f85077924160dd81cd01d1220642a80cb110218dc1128295219e0dac472cc9119a9220642a88e501da10545ad80cb00de20048bc857509ce07e40088013215e22045de90cf061612fc47886f7037a304447dcfed0d3244ea478c36916ae09a419c488186d60d8c44085ed0d36117a472c855222e2abc31b48c78496093400888698a9e07e22e7cc8f10d105f6829817d0b9d223e11f82b310c921fe1888bb690d321fc143893a90cb08fc2ba8cb2864f0dd47ac81b7064e06f4172833890ab01bc42a89e28daf003c00a906b03f118560f2819c89870b9416e823e887b00e460a437f8df206f2184c0e501ba050a037c37f200601bc306901506122192037c06f0dae0dfc21e806d20362d940f58bbd052a18541c984c290cb0dfc037843d202a0a4236bc37f200601bc36b860d202a0c2414846d780de23ec36b843c909f17b42f786f70a971a6c0de43278e3a0c9c17542a986ca0aa43a7404f8196152c37b837b04f609f402782048a971e2487691208927013c10b437f80de3afc249854b1e7a0dfc0378ff511f5173e2a680f68a97152c1bf85cf04ea18dc03788fa8b9f173c2a58081128e124a36bc06f1745173e1bf806f04e618dc47d854b80de2e8c249c43d06fe3fd221ec06f128910e60f981f5001e2c021bfc06f022221e42f781f4848f2fec79b42058566085a037c06f0c1a08148019015048e0c2686584190c75091e0378ff5048e01bc102900501960d941b1829b8e020a3a14cc46f0e1d0a5e38784731d750a3e0dc81c12351091e1238ff500dd091e0378205109a080c1039005038240542ba9179228207e4134801306720abc79f82270aae1d0c12342698ba6098e369855884ab2e5c34c8558840b0814037802f03f215d47fa4247907e26a2107c55704a10816037860d0196083c31b8575040a0d748d2420f80de032c1078ff50aea175c306837b0dee06f483e869b0dfa1c048bc9141062e08fc103827122ce148c5cb848f140d083e03782059fea04462ba9150817306b4508409986f6091c195801b037a044421c843d0d3d01be065806f040a026413180b91d62462c42740b980de081404c8263111e032c12a9083047e081c05c826904fa1c7c11289b31f56083c3288a7c84d309a41478af304ad0a3e8a080cb0072444c84481971fd622e45798105120a3b5447842698172469c35f40b9852a231c13e82990172429c184911304ad098e10280b520362abc5a6425580de08ac5b28b7a840b00bc11690ef04f5026603780cb0132243411f8207040a))))) (q (q (q (ReplayFast.packedGroup 6 0x8b43a38dc11f4a3cea1c4ce31227a37042c2838919d6008c0208ada871344f411b91711c36210c7004355809e4504062821b045e08ec319800d06a90dbe1ee875686ab370471e8ceb1c5e0ca60208a6c844f380470d4189868e0d4c1aa88d6817317b42f78f610a95013e0278389017203b488b8a9281730e2402790cf0b7602e4187822b1fc206248bc85750c5e139c10681f90022004c1b790af097e29f20c4c04f071202e41158fe1061e450420990cf0b761a8430d821b179221d487385af03120d941b5815b03ca03dc11380dd1de60c2445f8872844f00341b581e506ca056c0628bef169a23141328d350e9e2634141853f044e3cfc21e88171f9a1d7454a88191a79062630385af21ba1e6205cc5bb047e07ec10881890aea18bc10681bd098a41f48b180b8841b1bdc87440b98b7608fc1948015041a42bc83b80b8831316ec8738ff50b5e2ca430385791d1206221c4c04f0b76232a1b7c6fd0bda17bc4724339a1ba1af2124ce8910d5013e02783390492240a19cc04f051f00d42db81f882ab277c4a489e1134e05544c8417d8976239a05ccb57202a2192027c389120a05f40768575100218cc20a917922820dbc2fc86450ba60ffc5ad85e3009e0cec21b81f90026130c4788339169a0a3c1b284dd017110de0be8575071203b44008633082a45e48a0836f0bf2174c5ab8b5b009e40545de823f06ca21945768338871341a40be432983f6084410c8f85104d0a166f38d3d04be3932141c5610aba3932132c00d1bd505f613290dd009e0a0c0768415120a2d6c5f78285045605f40f586370e3e1cac4b2417da1ba03b48a0841508260ffc4828bef062e05f417742e78ca223f2143d0d7169905f60068d35067644ec6ee8c97086e05f4143857911f90a1e006826109221a9426e89b1202628420bec17d23110a16132804f050603b420a8413177a095c11f913d1a9d099614180ed082a013c860822f177a0992141c04f194a275c1168bbd0c7a1054132c25711023802131c57d0b0a160c1de8dc484c300346b34257801a08ce6f18e2b04be34e2027c233222e013a119c23301da092620a8e08846741a402740e1973e387a027c04f0c1a3f841178636809f013c1ba81eb177a0c2c0708ef30766442c74986390aa6153c1ad835d01ba3c5c123826281c3013c5de81eb01c218dc4628ca517dd03860278bbd047a37bc7498e08819728a441c89b6809f032c31e841521ba013c0468ea9062e44ec64b81411e3244f439782ee8197032c88583291de62da4027832b0c720c240de82e3062d032e027823d120a0cac6f780ed037a105404cd13b0d3a0c5a027c04f0c7a026404083b322163f0c07280dd0aa60ca411f8035157d026602790dd0c7a10545e4808d1d52186c04c8bef047e44f44b24099a282086c006822d150602640658d391b7e38746ba8e29004a4192065cfc512f2291442190bc8133039c06f8065018a003482981c50ab61a1409581cb00e2112c0b389691a72299470e406f81c21b4a027c5b7011a3aa4062821b001a275c1178f8b0dae231c8a08bef22be0c8c1738e011b7e387c70e8e2b19d20114536403d8292052c666400d8196003403782650ad200f4119885910661e4c04c8249061a3b7c0274249813208cc037803d019600341328793106621647ac81b904fa1c9487686fd0d7508ce00689d701320994006822f007a15a4554809904ca032c006822f218200f42b4806f10de0dd449990cd231606dc3c785cf11ea0034860826522f20bd412b409984ca0034446803d8466092401e800d013209942b48283200a213405e90be849308cc0378099007a3d640dc900510c508ce04c800d049208cc42682650c66032c01e83890b763c3414342498132003401e8f59037240147f385bb050d0266132800d007a15a40658375050a092413083890a4e021404c83e6850b092413285d7007a0dd4006862d0ad23d640db81b91e22163c2ac842f050a0a4634d82ea850b00f41248f59001a032c13281b91e22163c0db85690bae1564142809912690a160068f110b1e00f4865837504ca18b42dd887f0b9644ea124c265019600f40068569209202661ae9150807b09948bc806f05220a14006803d045e213201ec0cb001a099414282490c5a0dec2b485b10bae156421782610b764304117803d0a62187c7888b71038e02f404c424980de0924148487f86f618b4319856921a20304848887f126d092600685b10b760a141bd82650c5a15a406590c1045e187c788884d04920c8c0e3855905ce144c2918e0115f20a141bd8265001a18b4037894713510b7e0e382df04fd25160448c50926b0944872858f220d0996006812f001a275c0068239126a00342b78264926b003411c800d045e21865348f8a850f01bc14384bb10c10a1e037828684cb414c13289348937126c0de4287913e0a1c4a848f580de027a3c9c5691fa645b41ba879280df00344eb88f512ae3cf44aa806f1289255e4aa806f001a241c8608bbc92ab255400685b500de3c84318902092ab0a540379020929f275c076479394461e4c7a548f5801a01bc7b548ad8326091a369c0db038a1a12132c8ad04ca23d234fc1eb06ea36d2037c06f001a08e45de41f186721b4c0f8436f8dfa1c048be426384c60ecc19485572296050c34f849d06dd0aa64e382a88d3f) (q (ReplayFast.packedGroup 6 0x3b246d18465089904ce09981d4869726dc1a58a2e86db06fc1b6498f832206140a1470f8e1e38a226bc6d109ad26060c68181028513062a68ff6820f041c260470f8c3a38aa238cd771c7e0afc7064299838a04aa14bc2970e1e11c414c497f86360c4c4bcc6930d6d25de39486b88f4f1e9c1e849739b0639bc15f8e1492e33b6c32880598216041c02c82ac92cb35d471682bf1c15176623084691b0116fe2ec85dd051616fa4afc11b11b90c9630e832492af0bfc5c249559c3a11a46ba49478d0624ee79885128f4f17643d349359e52276a446c88d126700a40138d14920b19d435f4225844a2782481c10314d5177e2ef85db0ee923d61bc86930c89139e81184e691e30fa489a8b7491cf06e41fe454b86f2152a46bd0031f6e461a32ec7250e3e197447f48d19c7e35dc2398e2e89a72c744f0443b8876134a465d0c311c5117670e8d7508ba3892462c9c308ce118c72448bf9f8a38a43528e2c91233eac13f488d9a7a00946bc487f8ae224ea3ecc54d0fb106a62ab81a890e71c941774865a39a289473940d78e6e035a431c6b10c8a12021b6c1b7033507560ea836c90b3064c5c04777801a34d23a1c5570e850ace19185510a9e31fc12841fb83f60aca313c7330c4d0db628e836c8ddb0dc43bb44ed803a1bb20ebc1d709d91ab622586ac8a0312342488501089120ee00e806c90673aac74c84731b3520764f389e511b2277c1abc1d306ad206677482ea88b3046c468429988b20a6475c4801910a44ea2d7c30513891306085814282c300640b084c0835b27944c889e7035a25ea124c5af0c6e181c12442979d760a5c7ed870e8f8f14ac4ae463f821218fa3e2c5ef1fda3d845cb45bb8b761f1440087c70f1d20065e488008f8b18ec3e2863c900343742d78b2906323a223e3c1fb042217bc2f68807176d1f1630490768f3333540de4793a2be292c81a40e781ce037c0a1478fa0d208fa05cc1fb042202e212ac25503791dfe0d7828a84271834109475da0fa239437781bc8eaf022c1e94735801e014c4598c670e151cc604a809700351cae4e3872786d61cd41b2470986d6386a36bcc910cea230c38e868f1fda1c12369c6cd03791a2638f87088cf746ec1b545cf94ee1f1a159c2110565172e52d8cb121a60ee2027d1c91109007600e804f205516de2af840c8343257c7ec402d8342068c01690608b6b009c52e83988b4f025404b85a68b6315c433d415f866e057c25f83328b4f0de4774801b0286042c17744e58ae22d9c2724573a0620fc42b886b889cb08343ba44df89be28ec51484e511e5149e27189e083fb24740fe894889cf172c84544b38d32166a025c60d009510f67318d7d057e384202cc3770285007600e80590c7910de744870488270714084848c881b088c448421583ea07cc2a6821480b3013c7b58058864b10347bd4263864a0bba0fec1fd12f5089625989dc80b3253c00ec22500b20074349804f03ea15e435b422580b2013c2da81f4803b013c7c680590d42104c027800d0c3603147c38225086e07d40f9854d0ab615e4007801d0072085c1de8fe120da09841328d35131a098c2d188170eba1eec03082231b861c9c6b5443780b2013c879841590d618da1eecbb911090e264f09013134d01660278f8d00b10d5671d8ceb0446370202cc05917de104c11290dd009e10540fa81f30a9a003c1de8964851f34e471582671c350896027812e825b20ec0068ec11a5d016675f804f80b2445c02c804f051e18f202cc04f01da08ec834863c809f013c7be812d00b2089488b85bb06a90896027812d00b20e242ba862f1efa0894027812d00b241a41c4c5bb10ea20ec31b8ff511621a24008801902c20cd47d881f9165215448c8405980b215d47c580590aea18bc1c4804f1efa04b4112cb5b044a07e48bc8a3d1ee60dbe7dc88ce844b2d6c2ba812d009e3df48bc81f9175e004446790af078202d47f0820722cd02e610580b880b304b40278f7d00b208941aa8059051e08962099145025a20ec36b83bd0a9a154c39881f880b304b40278f7d00b208941aac875234e1c1451e4225851e01661c49141082a104c096804f1efa186c10d800d17de0dbc21b822507ba08ac02c826306a910de11c83dc86df00341b743dd801a0f744b48d3887bb003413389691c550e26834822d01c6275c0319141082a104c096861b04360034112826306aa0dbe69e82671c990d5600682830b4e205c3dd8ddd08960e5a112c00d1a82099c736412d825a08945498227a0d2291a112c04f001a04b42dd8e3b018a186c10d8413228238bc2b082251c6244f46e0822719d6008c448422788263cac27b4225801a38ec062821b178a232c675412d86aa013c006822701da04b40868e2e825b0d5411380ed1206013c006822719d60d54076812d018a086c2d8822f1b8201045368e3d0c5a0892113c12d06aa275c40e863a825b013c0068355018a186c10d8a851c62089c67580ed06de38ec31e8bc5025a38ba1b7c04f001a38d402180c5043616dc1178fe10712454c09687c51c6638bc1b78de48713010c0628e3d14da3c5c7174227809e00341aa8f7d0c36086c11b822d13ae37042b98e3b1c5e089c2b082d1137e1dfc2c34355809e3df4062861b043600342098415228238bc1aa8e3b0ac20e242b080c504362f144df8ceb1026) (ReplayFast.packedGroup 6 0x1f4248807d1fa2058429d86b71bb905861c48f8b0a9e08ac03e880d1e4e0ecc7e88551006a1adc0b08361061623a41ae85a7055a003426f85fe82c30c5c0b081bf04c5058618482db1dd2025433d407d87123e2c2a8803503321be449f8505014201f40408a4901e207ac1b18161061e3822524c389006a02840408c671f161544072830914924334704493f8712066436d810d0436003479488dd01a2046c6668d83127e361a524c3630cf60b6c0b04389a2820e247be800d018a086c5b6844b04560e245b1810106910e265b68b5b0712079452489d0871345041c44b3d803e0094666469f96ca007444b438996da0e2434f81eb092213e459e90cd10390e265b68389167a0daa1c4cb6d0922137419d80ed07fe00341c442018b0a08025bcc1e513a12dd60068b6296e320fc4ed4b6d8a622bde0068934908b1abc4224a2384563e324cac71f0e090c561ba911d062916463578e3c877f16441df43d59b062bdc66641739c6e38e471781731c650cb615582ad0026288a045c08b07a90226044832d041e2652254c97509512d9e05e828696bf2d7c5c58b91152a2dfc2b28eae96c733ac6e0804116bf38bc6758b7f1c751d5e4678fbd0311134626887568a4f0e2446c852713bd230e46184858e3a41742428704968b2d6c33d49d1803a27440764367a1b60d9a362c55f0d891a7e00e869e93a327440744b41867e10da59cce711c2e0afc6c24b359cc238d412e8de89657088c737481f8b0a3eba0c7c09f031e207a1cbc561072d240e48184be9653263454a4b219a2a351415f8d368e831ea43a045cd98021da225fc5cd097d061e04f8033030d1b4632286d088ab11b422a8e68963b47441d34493a00a124c13d467d8ae20f8c33e4b0d99da033469e45ff8bfe39aa4adccc104463492403ce4508d235f2205ce8920fa102a3b4c0330255188e0fd821885f7188c17d47498cca3bc2369ce6508b639aa2edc5ed100d070e3b48c4681f3070c07c45c1803a17d2259c6130965169e1ba86d2870b1cdc1c242758bb609d20d0c5c1034115ce0f285a688af15cc31e43cb88ae0f2a07cc1b501f117fe6c082bf1c25096e2ff895a82df003412d416d961205bc0b68d1682471d242eb8eb48243048c090801a9613363473f816b1a8d2bf62af84672385222e4458d3e82170abc156810b1f712be627d903684eb09d473b426984d20cda376c0a70dd929ae57e8af8939729ac4e5449b88f2126a580ce1b1c5a0af47054afd95fa361c1608e3e95fb0b0c1628d7695f3386c71682c71ae9041e08382aa82bf174c1bb8f0502be1e161bc82dd0c890fde3c283f70c260efa57bc2231ad52bce54983fc94bf337c69580cd1bd108f611e8ebe862b0de418a4937a01a44ea41ec013107922be2b088ae817702ec1fd45cd86ee0aaa1f7c04d07dd066e2e6819a8b9703048924279910a172a13bc48915e61122060d00304ed02f649b80bd01820eea13bc279227a153413b40d19eea33b2067c0d1019e331a475c8eb203e421a149c29314bd14a6377852895e73a142484501888220fa209c4130a012bae425848e8937148c24d433386663f3256fc491091204147cd48419c8e393c22b8e48850f400c891918682032d6c14388c881373cdc04d80ff02020c2213cd003227a210480c827895b700e483847558eaa2a92562d1891f3603fc1774aaf999a339c15f8cf695570cf42384aa9a2ce2a4e0e081b903350a1e0908123050d2a2671c8dd519fe3a6c6fe8d071d59202e4058feb04f929c653b812b1dd2040c177487d85b60b74538887d028502ee05d90a8950b0fec05d8ac48693269c1a488d8908b278c4d388d9108a25220b1c16322e912ce1db84b294f725d4252418b831605fc0a149c3910a270c78c4a778022444232bc58b0c05126e65a84cb0936195a32cd0991dc2196452c4a7182860cbc4ca4867802e443a32bc5231f7d0cce8b5894306660cc432b8866938b1c7439282549387250c8b5884a931326241568f310c91262619b815f03823cc44e149758e3a1c94394825480b3016415747498e922e1a368c5910ab117762ee8f5a830f061c40f44db803a0c06538863c85ef1b4426d42f385ee0c04179898885ef25d417b89c494e346c420c488b915620e44454a6d801a34e2455c8ab012223ca535ca6b058a0ae46c54a6b9b3e0adc73c45879b86161c7204a659ec21c12149c293019e03446624a5f9a7638d40668cea8dd3021437441b187720eec2a98fdc802b06c41df8015017e2b143c24a5d9ff61c0a52dc00d1f5234e2469c98d14d9222e469888a949729ec4bd4a47801a36146b7825f1a29096e69c8de304b6386a51bc5130dde16447f64a2d8d9e0d8a512c1a322261c2a511c55103f1288615e82c71b111c6e1cd871b1169283625d8a0c942f0c0c534800d20a600f2338c6710cf2156250ac52308810f067e483c11f6d00f601e8f9c93a723b404888a6893b12744a649ada27a26b24e1c107055d0a3e006828e80ab01541fe49c1803a10624d8c8bf145926be24b85588d371a6c17649ad90860ee452d859505d91e0e2978b450f0526a600e809e933727044de49998f721e063528780870b00341c2438783b60e1a181c00d13320c0c0f980391f392666837899886070c0c1828926933304bc35f4997816a39da4cac1070561113661b892e83ab))) (q (q (ReplayFast.packedGroup 6 0x1c7436486f50b1a3e7c24884df13b516be0fe801d0c8a44ac359824e83a315a40e884971952170a0fec1c304220de41bd81fc85b30b6421c43278dfa0c9a11ac2351d7d055e06681568b57003470c45a7846e001a2b9c255077d14ee4e5851794422ae46cb450d85fe16ba280c9950c6d13be2d985b914c9137e09d8500838708e40e144d58ce619b447e41af835e21d2259c8c10965121638184850d961b2453144b3928a0672258c7f3073d115642084550da512ae1b08316890b2a7c3814417a14209d40de43d78842104c36586c907ae450c19f43d788261b341eb913a8827108420c860b0e0a18cc2f6841704aa104a20bc37506ee00344678bb488271b5c89d43d788421064305871d1ec21b2c02883b7038e0ff48d183d6881b45e42484055838e0152202c37921ea0c5a1e4c6bf1bb90e760ac8ebe8713311c44a405990fa01621b7c5510a9a219c833434d8ad61bbc2f6862d0a2626ba1a5cf490683270420b433586f606f422f8f61040e4392199c40f1d8d0b8e75f830285b73afc07642ad9d7e03c204dc19501350aa68b981bc841f0aac1568019041d0a8e0ee81db13750a1617f89ba84f30074269424f80da0c0a125c10918c5071627c84350b5614e438e8c4a838708bc11d8a1682f702f48c340f993c6226420289d880ff18bc3e24051876e129a01fc4b30f8900866588278800f001c8bc8020800f008444e8021000e00fc03f80510e1606540764051800e03b403f803f03ca001c02890cf004200740bd89c712ce41e4269800d147a38d203fc03f000e00840c980ec807f001c010824701d9001e0108051061e001c01f81e50b2601fc5bc8f4914ee401c35b817f0d1a3b848ad812c81d7065c19f870280ff001c0108197200e079401f89d080fb01847dd90f0807f001c0f28051061e433c010821b003a031401980dd01f202540c98195038a1c2c3b4801b08963d2401f8053238e07e42a884171dc2424c59d8a3d16bd001e02890cf0042086c04d807d00fe04a422586a1003a031420b83db118606248e386af1aba3abc74f8eb31a06157c013839d16fe1ecc3da80070082010c3df874b1bb23a8c7d78cab0a8a0f24752407f80420144187807d0252026c25590cf003a0dac1b186cf203a1c0c484848310d6240c20b83bf2356448c5a2407d813604a41ff90cf003a07b42c9883703122112028c021113a00848bc8021038604a40f2807f13a201fc01081c3025207942c9914714ee086c06280eb074608ac01c81f90f8643fc5a6854d0ab6153c0288e7700fa30ec0068265131a1d6442089da8387070c0f5807f049e27420e1c24f0386112c03f80210436031418b822b238e2d6c08082a323122b14442871d0e4a121419a8f270312092c34f8b62849f070c7c181c3049e01fc22580210436031411591c7020206245ba424f8a0a1c2a0e1c07f00422d6c5f781c3004200e40fc854f045601fc5f782a323120a141278f3d1e4e21cc18b42858042471c03f821b05521b6c006877704c22bf414242a9a3120da436c881c838712c40e18b4c80fb3e0c03e8316838702c409040e5837a0b84413407f80420394123807f012a065429d89c7038604846ee40e58552008401980dd01ca026c07c8143012a3ba42fd83171f0644ea154c8ad004308e4010426983da02dc20880f0837f0d3446e41618f12438413441578c3a1032044c2d900b1020616d8089028501f61ee8a0680430e2488b807d1efa0084225807d071200d4115821b018a020442d914103f2153c0068b6302c206240ab89951e4e0eca0b0c19f0a1628f20abc36f0311028600e89ce8103008403e8389006a08ac10d80dd01ca02048a081f90aa2112c062800d16c6062404a8491030617ec20940818042112c03e8389006a08ac10d80c50e16142c8a088b3014202047dc800d119e2d8a010c07d004207ac8668bea8043055c03e8389006a08ac10d8161228207e42a782a9012a198c1278021001a0cf4199834a804303140df88331da2003471d8d771b8233ac71f80210b6d0aa610d801d031206fc4198ed10d5a098e0068d7682c3055c03e8389006a08ac10d89951e4e45040fc854f0766216c7dc8161068205ce0068f2882c336640df415780fa0e2401a822b043614c40b0870b03f215440b98263033e19dc0ab815b088e0a5c1a081be84c71c2c00e80a103122d240df8c8b0be106fe0628b7482e700d40fc85510a9e06fc0cf8ed702ae05740ad8447001a0a5c1a08172837f0314050818901022a246cc86a282c314c41c4807d006a05840fc88b30aa20c240df8263012a19dc2fd844116e1098e0c48d9913b506fe01a88b3061207e42a8853101ca037428b850d012a17ec774894d00b213bc0068fcd068211c20b0c3890a62039406e807d132a0584820863f16e105861c4822b00fa2654793803503f2153c1d988b3061215442a680e501ba2d0418b82e313863ba409e8573129a020c26a407d871204340b08491037e058403e826303d6433486a8ddc84c7271c00e8727016e14ec269800d0d5e39820dfc16107120434248838901ca058403e8f8b0aa2153c0868035037e43344748ddc837f039406e836b0e4e0d9404a85fb1dd2253402c90db1eae00346bd8147155d058603e83891f16154401a819912da07ac18582a9003a037402c800d0d5e2ce203ec389021a) (ReplayFast.packedGroup 6 0x2a040ae8f63011a212c7c0826d20aa378442f80a512520a840f28b770212243c75f813d0e622fba18ac60d17390b7e16f8420842300341088367176216dc202421186ce2ec42db8315152e08441ba8487028e2cb21bac53104210d9e1b38bcf04222dbc0a58a9686cf16741788366842300341088bb10b3616741b342118b36167418a800d0422166c2c2880906f20dd454b822322123bc218ac2370629166e00685b1165a166c2e685bd175917368988bd7058a16dc5d845bd8b6e0adc5d845b7847243da2d8c86d0b3510161ba84048b3700345e74555892e1af2297c6811fae1dd2294c00d1c991456111872089cf08e483144df806a4312261c5450b45018653c87bd0ebe1ecc7768585044601042978aa5115e1bb403044bf828e33aa255c35516c512966e0856122b101f6021807c893b35dc12e8d6e89070104111875888fb09048b540ff9f36462407f89b480df142c2818942806f00dc037446f83421f22198c46f15c907360e68330813700dc04d44458ac226fa206c5550819102e0db840a82cb1c940b240558e4a0152028c69900a110ee00e8878802b163400a442f8aba1c6a212c7250985057e2e8815e882f223c2734413834223aa206c5510875102e0e3849c880319d438143d783da3be21e0c6cd12710e0e31d81a10c710b7e3058340849b093412882df0dd10dee00e840286ef001c18943699da6156410582ae82db05b45848d4d02d2364a19fc0b511210c1e1838400863b102c5db42fb9e2a08fa0d6c0e303590ad62848fa8805700ac48d426b801a361a129c1c30c79077e2b488bd0b7a195c3c441ad912a304c0238049030500fe8a085ed0bde06b4129803f0a16141488b81a1003a077c31d90590c16100c7d48d3e83bf00fc38085ef0a16141437a86fb003a104a0d6c03f0a0a06b41888e08835b0bc401f850b0a0a137488b801d035a18bc305800d0806222a0d6c03f0a16141437a87010df617bc0d0801d082618ea01fc26b222e068410d82b505f600fc0d69179034506b60d085ef0bda1bdc37e854b11ca12aa01fc26b007e0dd41bc83770e460c5c1b18f42807f068410d9117056a0bec31d801d03be106401f81a10436445c15a82fb0c7600740ef85ef035a28dc18e83d6835b068410d9117056a0bec0ef85ef0bda06b483e913a863b1bf456f41df801a0c720d6c5ef0bda117c0ef859b03590c7688b801d0a1245e47d491bf11b10bee00e861b0c5e182c00682fb0a6e100a17dce451a7e397c83f8dc6856b08ac135c5ef04d6414c8b2426b8bda0684206867103f61e3a129d07d0cea46e20efc36306d20dd407a41ad8ce2137a0caceef15da210a0c3c65d07f902764a9809f0b9a3d240ca91130b9a00cc04e8083006e061c6009117032621b47c681ad067e1afc52c90290622202c0aa41ada2261c2c89d814103be06b2123ce0d1c7e0ae470d41e18f6644bc3da41c9832a1c2a0ddcb01056a0b0c2d54037806e06ec29c8195048d00de59280370706444c0e4872906f60dd40f087d7094a225c87e90f5047225ba0f0cb69176a2e3412e917917a900de047803704a60e0c889837b06ea2da4592826b10de1c8c383837706f62f5c5d68bcb171a2ed4370831d04ba268c44389a503c224f2135cb2516d2023c01b825322260de41ba80c505f6245c13582f112ee3802135c26b17ae2eb415e8bb484d72024108826b17da2f745c78d0712de08dc54e426b90121c8c38383c104d61b843719179196d0f061088b9318562fdc683896f046e2a9a135c26b057a2ea2135c21106ee0dec135831d12790bee01b88090706444c48b821117962da45d0826b018a0de41ba8ca1084a2b0475f80e3046e321c606897705f500de1e091130e5200dc35b43c1874607240dd872908fa120c252853922750e0e396886d0a910d9e1bc872906ea44b21a6c571069a14a219ace0f1af20afc7274331810a105a0efc15b0cb20cc202cc42f00b106fe3be8fb882e720fc24689fc82cb0b7425f40bd86f617b42f7862f066a271405e900321262d9c0bd88d7040e05941e0835f1fda1c041ae865306cd04fe03f813f07c616c48178575001a276c8298f28827f04fc7f38311205504fe00b807f16ae04fc2ba801d081e276c0b984af135505ce2fc85d516ae07f44ec83ff0bc6226426e80a913ce077c006834f0e6e03542db86c11f5104fe20781a1027e2ad480e407f802e14d43808391003a06842f786fb0bda2394284809f0a0a0e8427d8fa900fe15544ed8d61196a05ca03fc01d1f5218bc7f68445119e0ddc03f8523070635840df4445801a34ea00bc1a10be2005c2f786fb05ef17b447240178be20bdc00b84770c59005e2f882f71e1a06ec81681a1003a145426585ff049e2c4463d8ff31ff2111400b883d104e285a2ffc1a1147e15c435885fe85ef40b478681bb036a14f40d082f7147d18b60d08a3e85ef2d5c1f1801d013e15c453783f303fa335447a82f70eea14547d481890e76292c6a345ff8c9e132c3cc45f19f4e3c340db81b5205a14f40d0801d013e3ea41f885ef0bda411427d870114f641644a187571a750fc61f181a10aea0fc22dbc9e713be1bac4d345af802a2a148ba41a183860682250c9c50941137e0fe87070bf107f62e98bc083a3264c44d894b0486003452f41a1a28207f42b485af0bf207441a681a10d9a)) (q (ReplayFast.packedGroup 6 0x196623986708ae7445c0c58659160e15cc346d141187915ce2ea868d191a1ab436d867719121bd42b9845b0d46316c8e884c9063e182c1e84573804e175432a8be30d3e1ee44178abb0aea336402685728d5b175412c46a388e6116c5a58c9d18b51a7e28f851b0f011a362ea81a11eed19de28e851b185211b47ae4659801a1754550818b0aea17d45e886a511ca1962338c3c70f962b2a331c6a90979197628e851f0a36282c4fc8a0312ea42ea32cc5210a3627c42078a108caf114461f465594ea17be79788148867266453a43ed8a3a146c2848dd114c109560b39188834b20543f383cc831f148428f8432831700345ec40558caa17b42f7801d0c1606f40d281bd0e0e3f8c02a818b20a60db20c5c1bd00aa09542ed84dd20fa152c7f8902f07fe063c1f6818b107e380400680ca831f3bd400780390ae62bca02acf57006a01540c746558bde1bd488b90530345194e10d80d59d7e0bc418140a9801a27644d389e7113202a439b834f01a9192628385090cfd133626688e4897717bc2f684ba8c8b0a541c1463f8786457a31cc07501e117160328fb0833707940ac80e3033508160298204841700744eb80070b89039610582091ec20392108c70b145a1c0a0d6c21103590dde1088376849b0844126452f842214ba2aac2110aa918b61088b76869b08441a641df8422077a301c2110dd1169e10885a68ae708442b944a184221282003c211000d0efe10883be81030844040405984220162125c2110495039610880e48bff084447d41078422041a2f8c2110da1063e108818e8bc30844427419b8422066a24dc2110935177e1088988831708440c545db842228520c1c2110305102e108840a8b9b08444c745bf842216fa2dec2110bbd16de10889808b6308443d3459b842224ea292c21110fd148e108877e8a2708443e240f5842203d2275c21110c5039e10880e6899b084442a42558422095225dc2110eb912b6108873486ff08441bf428984220a22212c21108490c2610883088933084444142058422081224bc2110bb5110e10884cc884f084442b40538422014a1eac211176503de10880f6878708442f043a9842219521c8c2110c910dee108864486e30844301435d8422110a1a1c2110a490c7e108852286330844289430b8422125a16ac211084d04261088108859308441d442bd84220c6215dc21110910a2e108828a85030844140429984223d9210ec2110439072e10881ca837b08440de41438422050a061c211228e030c14c41d385760af413541cf801a2aaa0b8c71d039d05361bd84d2814b0d0c0f5839106ba0cec1b08499029a0bc4185831103d602941b08171097220dc476417185e20c2c18881eb014a0e441ae84b9095a20dc4ce40a5842204c41b8839106ba0cec1b0800d11ee26840e9811b02a20a8416482d50e2e1c441e1831f02521e846b981b3014a041a0a6c13106e207ac18882f109760f5447b89a1148a046c0a882a10a360b2416a8711063e1e7c3d0876b0ee606cc0a68171014a016c7fe44bb83ba074c47943d585e20f5425d899f095b046c15082c905f91266188830b130e126425d8984893307ac25c883712f90d0e188830b068621ec4c384bb130a07bc284809f119a024441b800d09310d0e18889e509720d0c0f78509013e20dc00688ed13a6126609491be86870c2c25d800d06c2027c47988ab06a6046c68a8d3b06ba267c84c82a11a6d0b2615083430591121e7a48e08889b400c1a044059ffe068479c43d5897623ca1c5c211128d07ee108849703f608fa1aac13f0bed0456141875880bb18f4767400b84363afc006821b001601747c68d4080bb002c10d805d205639b202ec487011e002c10d902b0eee086c0fa8b5120de002c15989728017086c0058b5107a9002e202821b0446002c7c68d24801712641c5840504363e1c7cb844d105e1ef43b087b304460b1c1aa805f0436002c0fa802300ba0afc4c58dbd056636da005c023001604540494499843641ba226c44d08d20f52226c21b1e4a119c1c54405843610148378cf6880b33cc226803512b645fc67a84050c8619046738cf104be337c397848784ce0d52202ccf3080a0f54226803512b6086c66d8f8719da11cc2c28f930f66126466f81f5057e339c15982c706a9113610d81f2880b086c5a8438b99ee2cac6e642e785ce44321b3c22b06de07da13ac6a504d5088613a822086631c041c6425d94aa26ca123c3311fd21ff20ddc6b51b5105ce0068e22821f06ec1234075816a0704006803521ae0aa4511837504ba469c1b3810d00ea043c0c98f35177a19ea087c1c70372043c4da89651eb225a2087c10f164622fc0b943799cbe160c7284367842206e40e08acf09d509761548375001a036c06e825d1c6a0d9c6754375845e3daa1b3ca231c3638f471d8ed1045245048d38e2f1c7e008c7bd86a70ef509760dc82a914460e2c05a807504ba084451180b7016a06e40e0801d1f1a469c7c5822f0a9a18642758969153e131212ec00d1c5609746f142a9806a3ec406d8f8d1f1615bc10885a7047d09d654a84ad00f9069e1088275055104f6483813d20da0d7c2fb844d12623e347c3821520de3afc0978e4d1b96098413287770b0a1d2209ec211121624544978601120e0cec1b289110a12090c0d3892d0d8e42ac49587a51ba2) (ReplayFast.packedGroup 6 0x2382035c5d5170625ac377830b20760fcc0b183eb0631019e8898004807700e488040338ac2320401d402b8bde2b92012c5d3043900168a0818b013600143f581a5000b00ac082809b000a008c1d18067004a01ac019891a804b026c002802b00460e8c082806700660094653823d123631d2035c18b0ace0e7c3dc87f50f661efc012851d0a3606b42788c7d0dc20f3461787fb174d019e04d80050056008c0a3802503162d4c0d68b5c800b041404d8127004a062c28e851b15f6313c62186dd000a1fc40334005824e2bec0c58025189e026c62186dd020a147428d800500cf32e427a4005824e2bec08287f7106202740c5874700fe0094627809b1886001461c86dd0056148428e851b167e019c61a83e90922294452783c114a5019e290851f008644641da8c490afa151c34582c50d42139c5fe402b820a026c09380250316019c57d8c4f18862ab40358005005630e2035c0670136104a033c18b08ce019c082809b02922b0c035809d16a501ae012809b194e01fc0c58029047a31d404188f118c21954651806b16fa102c3a387b31e3d0526012818b041600a40d68acd0292275c6574149831600a40a4420b820a019c012820b013a2d72105c18b0ace2b443fa8c6c80cf062c082809b00fe049c0128b1b161e2a1c2368ad10fe21d1c3df83c51606019c56e840b15fe0fb44158b14820b026c0c5820b020a10cc1dc846d08a10ee61dc807e88a3049c0c58a8713ae0fb458a443380fe049c58780e31585082e04d820b0d45104e3f5818a8417082c20941ad8ace06b2105c18b08ce008c0c5851f0a362bbc21987b902961fb43fa84bd0d422b44607820b1945104e01180250316329c2368433029632bc8608c168773038c1dc43a38316159c093802516362c3c0d6c4b115a1041603f812715f6038c556409b8d4606b4082807f0746026c209845b08a22adc0a38b4688b7008c0148a8c88a300740c584670a3e146c2198b6114ea1ee43f684bd0d52116c0a38451169e2cdc88d80070b7d0e8e0d6810508260e8c55b89ff08b72a340c58467005210cc564807f0a3e146c78f8b610f661ee455e87470fda132488d84bd1ece153c35086a907d22a8c559840b1faa2a421d1c07f0316008c57781470f662d843a3818f0746116c5a38ae7169d116e4ff86d48827062c23380250772008c0a3823d16c21d6a1dcc00d15310e8e62c89ff168506b603f81ad020b049c0c58afb020a2b5c014847308662c540a38412847b0f143e58f90820b049c0c581051616116c60d874d0f7208f45778a86847b049c0c589d7162a116c310410588f204140c58127004a2c6c57a86df0a3a146c0d28a27145e413c5144127847a062c0128c85024e322436e86770d19049e11e818b004a32142b18127187a009c233839f07da1ee464687ed08ce147c28d84bd0d5230244eb889d1576051c5a54127874611d462d4105820a049a1d1c68d004e15b211ec18b047a0ee4013856d08c60e8c1dc818b047a158c338850f0ae615045a3847913b515ce0138563073e1ee43fa8ad10fda2d4c28f851b07da328c44e8663181d143e0c5823d07460ee40138563073e1ee43fa8ad10a1e062c11e83a30772158c3388541001a2efa2a0c51d0fb5143e1f68ca313ae126e0a38ac28773450435143a38316112c1dc849b08ce1fa41d18c42893708f40c5849b08ce143c2a081050896049c1338c1e8a1f112c233846b0a622cfa24dc5a508ce195a231c00d178d102e290851f11250ee6231818a847b009411e8c4f07722b342bd8025047a43ec62743b9804a08f4627857b004a051c7a38b5c847b00940c58567004e119c0a48671195e31f411e8c6907722d8464c423d804a062c0a48caf08ce147c28d8a750f661ee43a387ed031e12f456686a9047a305a1dcc5210a3a16341f4840b077111460a38b58886b17bc7bd44298a42147428f8a1d0817287c21a8a1a834b119c0c5414988ce10ca03fc00d178500960a480252282445c0c586c10aea01fc0d2856708ce19c458783ed162a18cc2058aef0827275c543440b8a3a146c3d987b90f7e1fd41e686b509e10fb628f851b0d4a12f48c78396834b45e459f407f8316445c8a081490d8215d4012857309361b141ea859500fe2bec59f83ed0896114461f831f0b5a102c34c84130a1e31240d28b9887db148428f851b07da2e641e687d10f9a1fb43e084bd102a0eb43508c490afa2a2a1f6c43b0bae3ea42fc850b07d901fe2ca85750ace19642338429079a2b8c2eb914f0bf201fc32e44298a42147c3e687bf0f821ecc21483ae8d832c1c32c8c3c8b2b30d432c8afe8937450435185750d8a062c88b9141004a0524363849b07aa165432c8b0b1466306c36087e50db61f3c1f183cd0a1e2b8a363cb3f0cb22b5a362c62f1dbd1b060c58467222e190460d874d0fc21ee44168aef0d8a2a1c4eb8b148cb3159c2338670829315cc0129179168d00968a08573222e062c0a4869f004a196461c84730867147c28d84328cb3062c88b857322821a7c0a4855f0cb21a8e0068bba8d3f003457441498d3e1a8c58a85690c662a8476f85d3141e0a2c0a48af08d6b2b8c36d90e08d4711ac3518c790c6615a45508edf0ba6283c14582c518091a8e35185670ce11a8e62486330ad22a8476f85d3141e0a2c1628bfc8d3f2c1c6388c3d0ace)))) (q (q (q (ReplayFast.packedGroup 6 0x154412882b1148e0984132803709ba140c28584471f9a229c51489b7058a2c840668838806f07cc009802d06be07d42a882b10022153c128854d001e40ac7c68037001a00942848a57101a3f4431b82ef0576400c767841d0879010e1af860304e20f9c2e68702806f40ac01b871f005a20340c88185040a002c48e4037805a0d8462280370872010c13d800b0279010e38e832b039a09fa01bc02d06be0d84622902b0e0606f40c88185006e165c0298216806f002c0f981f50022153c128827b027900ce0d784c4805b40ac1b08995005a3e34549827f04fa07cc0fa80110a9e4754128828f06de2932016cf8d20da04b2012c02d234e00dc0198025005a037404a809701c607941b0870b101a0d7c0c085b700861de47c58f8d2036153455f8a688087038c7748376806f445c01640338a120d84012802d01c606642858097012a03740c185fb1dd2445c8d38377231a1aec4ae402da282079428489d1006600b40cb850b004a3afc06f819a805b00340168b4d004a142405b8340805b142401289d71d7e018c0f2802d01be00cc65282d500ca04ac1af8361068245e401b88c7045a424a01bc2331f6225a454f8400806700cc30a839d16b500ce28581e50a12274475f806500c6240437f8af6804b07941b08509004a29fc07780b500660674464850306be0552019c1e5004a03bc05882db01da019453f82c90f86293405a83610a12048487f8a8102a900ae0c981c8804b009404b802b10d2265a015c025006602d41b0850920be00ac01b8dd102a900de04a801d21920f4c2ee8f5514ce283c281821d0e0500ae01280b3006600ac1de8599055100ae01280db005645040068e5f1ca2391467780370016194c5118e22806f008c2b08043018a0882012c1e5055a03c40318095012e0a640ac80370a1200940cf850b10c900960f282ad01e2025401580330d0a042454083d300c6025c14c83bb13ae0664012800d1cc20de472e8e571cb6469c1e58e6280670794028402b83ca1424015803300a302dc15680f100ce06040cc8063016e025404b81e50d0a0a6408483f71e1e0142033c063016e025404b81e5006e056414c819f07ee140c028cf570c1e154c88a40338a1209e2015c0ef016e09e2012c1e5222e0a6c07740098bda11ba002c00514aa0022002c789000900261a686ef0439001652a856b210e00942ac40038006469c00240038006026c019869f00a2009c290851d0a3e113c015842d085600242a18961075d00ae028809b0066000c227869f004e148428f87e30e9a1f043dc91690759000e04d8033000a01fc0828003087e14d4043806700a22d3c234802b00d6325204dc07f020a000c21f853507d21344267811e8067001403f8105000610fc29a808700ce1a7c02880271686026c62f846900663192043c4c9010e092a04dc05100ce2d0c234800500d715ac21f80030a3a052421f8003020a001428f84f909f6132409389f480073154033800302d2041403f80510d3e001407e8b5900d62d747c987b30e8e026c5a1818f08162a3411a8b268137041403f83e9013503f6033800302d2041421f807f0a42147c0d289db168607141f489ea800710fc03f809b081e1044001409b82d2019c02883950a42286c214848a800710fc0b4810500fe106c1f4800302c6276a001c09b087e23a44d3800d00ce147c6398a3501fa000c47741638a3a07144ef409b82d2041421f807f00a214840c581630136328c0158c6107d206c48ba81c513d1026e21f900702d21a7c28e851f02d6026c476416382d21a7c02880270a3a146c6538caf02c619347d0418b82d2041403f8051000a147428d806b194e058c0c5406b834201aa0d2c0510ac21a7c01385ef073505a603381a500a10416033805102d204140d2c46908c22d4a082c69f020a0f1c3df87b307320142082c16900ce014434f851d0a3631d45a3810502d6062e27987f50f721ec20b4c43f18aa13ec27c84dd00ce014434f8169078e00343df87b3160a062c2348b2e83171a7c028800d087e01fc01380050cbe1c6438a8521047a286c5178627081e28aa0b4c43f18aa13e408289da82930524513410580ce01442348b4680071a7c001871902d605a463081050f55058e033869f16ba05ac653411f87861262082c69f00a2009c21a406b8ad601aa028c51f00a2277207ec4fd02ba07a40ce405180ce03f459f869f00a20414621816b11b10416028806701fa04140a489db167e047c46c41498a3a18d2082c05100ce03f459f851b09b1014603380fd167e146c02889e10a3a13f4283811d13ed0146033851d00a207a40ce815d13bd01460338a57000a148428e851b141627bc28c815d0af201441e740fd8d1a019c00285210a3a147c28d857701fa041426e814902c6282c4f78a030a3205741e788ff033a0edc473416381fa00142bb8f490741052607e84dd14ae001428e851f18ee05240f4819d02ba280423d84a2829331dc07e84dd14ae00142bb851d0a3e146c1d08a0b233e280a082c067000a06ac0824127894219bc56a410596a600142bb90fb093503f634f80050aee43ec28e851f03560e841d2847b0896004c0828127151a2d3c07e8b330ca246bc15790db1e32280207ec5210a3a03f458f8b890fca2d0c3e78c77078e2d1a093c16b0935041628e851f0a36238c04dc8df038a) (ReplayFast.packedGroup 6 0x64828806680b301645d291a701d9016602c81b9036e06d40218f7d0ca20c240738081062e0b740de88ff09d902060408059036e07b432886750b7a14bc20b8864810301640da80430ca20cdc158801303f1018e02c81ed036e06d402186510dde10ec085833705ba1e1442585f1095240ac187913a80b3010c00e865100c60204377843b00b2177c3c285c08103194403180431efa019c0408085132e16f418b82dd034d0206040897080cf3e2c0964063867e02d4044405991fe02dc02c4043808619cc0319113001a07d427b830f0079010e02180638ca2114a021c04300c619e4503406380861bfc49b806300a20b9416e806703863cca033c06300a20b7412740638ca215e47d582950dfa018c016802506760a7c32f81f920a6004400988b1185a25a452382cb08b21e443a0406380861bfc49b40438ca2010c2bc8680808719443798a730d3a014433c88ff0932003c7d8402d804a027a015c34705990096012906f0055009601580250df61bf48898096804b00ac0218675005a00941b08509234e289402880990056010c33c800d09ee444c33a836112d23e72030c69d2275000e001806080bb000c2e34053800606ca028c6f30379010e021802d004a00ac00691a70af213dc51286f3063206f434086b10079010e889802a805b009401586f1037a0c6428585090af21a043488864804b070c0159113005600940168651081100b6015802d00a2009430991570c2e1c941b0857909ee07e400780430576466a028c36d0dfe295a021c02d004a185c30987250056014411f86ff06da0aea012c02b234e010c0128051805615e4889800d0e3e1c941b0883514ae2a0c7d881fb047e003c00880131df646bc17582bb0c220c74700823280871c940158361005a010c41a80510cea0c5c889822b1f62295c009877080a3010c016802b0a1201447d8801100a6299c6e8405380263a848898a5703aa0b5c410886480a30fe40154043805a00962848025008600ac37f8095062a10740968579118e0b9c526404387fe0172016d1a700570034015802d032e142c0288adb021d00b6015802500860d84016886f00a214247da8ecf00c500b601680250a12070c180802b005a070c02885bb00861c0437a85750bda3bd4834800f047e188c2a5829514d500ae015804300a200b4012836100ce026c3858fd1101a12148a0835f00a60cb44378e7512ca1244179409b808600ac04d806700a20d84006832d1496259204bc5751f16068a033c02b0086019c8a0809b001a025a04dd05f06be42c40d14097805639d40338575008601441b091171dea41a452b800f0026026c75b80bd0562155c34d8ad31152143404b40bd9cea26d428689648137212c77782eb05221a5c2ea809a812f01447ce40678056010c028802d004a0d843858fd1101a12148a0835f00a6231c4378e7500ce3e2c48b80350aa2025c70e8e271c5a35d471482bf1c16212c712891b0c82091c7104097806a025c77782eb1032143409c8083091e026e6e88448812f212c75b850c80cf39d452b82330a1a2bac175402ba2f21c2c1af802b004a00b4028848500860d84033886f118e25a4119406f809a08fa033c02d00ce15248bc880c80cf068452e40438086014401680670e4a203430686110ea6025c03790830ff2080c2598b1d05d101be0338051001a183401283610a12243470083151d9e388a033c043005a01bc033809b0f3a1c0a04dc04300a201bc0338097005a16ec284803f0c3e081c289895c812f1b3c288406f80860144016908504063f448da835f0c3d019e028802506c21424033835f00de3804825841f1d9e05ca037c06700a2010c01684850d7e0d7c30f822f0059019e021870b00a200348bc8a6a8087019c2028067008600942848ecf00de02543ec91d122f215d45544095801a38d473082671a7d01be01a8c01222e254c7f5899504f9019e021802d004a14247da8341017a1e743824043804a1424033831506fe064437c85030a120d048019093050e2d9c24f804280cf1c040cb8051004a142479c8ecf001a018e7318d7d00ab0b14711405386fe297431b4051805a08e40338051222e1404401863680a301441ff8067005a08e402980550c6e3fd4006880d0a16018c463806e80ab00941b08509007e18bc20c80550bc20c5a028c067228200b411c823700a60144012850904a618ec7ff8645222e15d401f860b03f2100c0088e631afa3914857847320be0742043c61d004610ba033c509004a1084033406f89ba450402882f106c214240658fcd04c2291c0378473066901fe2c281e080cf00b411b8051004a142476780671afa01ae0a38cee80cf009454d405380a200b40128509061e014c86085751dea004c00682f71d9e474421082af0879014e860805280c71b3c747405380a221ac35b8fd10d22140c28585db22822dc2028d179005a01440298f53005a45e402880eb00a713bc2dc85b30d66065c2ff4051913a45e4028918d200200b41b08053062e080c01c8a7080a71424012917900a21404767917900a240042848361004a1c2c280886f02fe00e453b907122b6108459a4051a2f2065c7e8835f06c214248298f010aa20e9c18b82ef028244ea01bc1a10b723b7c145402d96a204bc006802d06be00941b085091f1a3afc8a0902b03e607d400880130a9e)) (q (ReplayFast.packedGroup 6 0x183477989a914b200947f8800d122e00d400e809d0c3607cc19e821b04c638ec71f8e2f11a20b1470d8a230949063688b801d122e26a44ea818d003a14e418041918d1e155208fc11f0a2d063e33a8908831701d404e40cb803a032a0c2c00d0a4d033e0678b0c82bf175c0af41839bbe34e20c0c06b1779040e08188d882ff18e4076417b88420002081c129020505ce08d80e282e30d94012836282df00346fb41558ac20552082c01d020905ae20f81699d9e00020b1c1c300d9040e08d826281ef15d43ee40e78d2640fa00bc0170a6d032e306860b1a95005600a8a6d04ae0034713857520a6038c0b580cb0bee036601288d8819705bc12b800d0c3618cc71480d90c660ea4065401584ae003400a85f707c61f7c714816f0c36003406580d99c5a15d4006914103ea41a470e821b147233a2065c0d920de003c7c4878f0196109a03fcfe700d73294052807f00d640aa052cf8d234e169a03fd0c1194a45040f5801d018a03b45ad8f3d13a2104403f800d0d5e14a47368cf50506029418885a70b363e3a052d0c116a241bc0fa82151e52153400580f7165101fe65281eb13a23cf48609141001a02945a8906f042a3ca40058837124101ae0038311003a0c9c7be4055801a000602a8e63100a00044eb807e800301fc0008d7d1c8a00a440380551cc6397c2b08579174a388c0aa880f1b8d01568a080011afa11ac722802900d600bc4eb8e5f0d4a3e8415f87b51c221d2c02a83671b8e002c390406b800235f42358cef00d6397c0a590c11c4501fe6778001028e35f2000d141222600046778f4f00d6397c44e81028003275c72f8ca51c4601fc792821b045a371c0738e4515b2204c77681630002080416882d31dba38420b1cca51c4601fc792822d1b8e275c72f80e71c8a2b6440b87bb22f23dec73040e78fa601fe65289d71cbe058c731400583420012035ccef00d635f403f8e1101ce040e0a58e2281cf040c01c8e450b3a008c1b38dc7001616140b482d11db605c4731407f80d635f401c8e4519de20bc3da874b0ac205cc711817f1cc63c941f0817b0436371c073807f0d4214f46ee417f9afa391441787b50e961a9428a8f011b8d05ee7118039105e1ed43a587b30fc20f8423f8dc71cb6039c25a910282e701ac6be82b92226398a0b1ccd31c461a9c32f859d0d7e058a0b8c65f1c8a3d3c7d086a50cc105a63aa882e82c725a417a8fe71102260a0acc44b1cea3f1c22a41578346332446c41559a0a41ec7d04151914a214c44f8889114619940eb4149802a05241988a4a829315d41988015029223d44b441498bea0cc400a800912d103f62b480fc825b1bd438086fb02920054325890d0259052600a87010c9625a209ec12901c6048e08e895e802b1bec00a86bf0246141470441238e021bec00a86bf027a1f648e8902f0792281c57c85751dbe06544ed8e8702463f1c29d413d803a009404f8a5a802b1bd4185856901fa005409e814906e21a441124015802a1bd4185856901fa1bec8e0813d10c9005637a830b0ad203f42ce86fb09ba178c28284ff0a16054423c890d2382068400a85af07ea05347468e8b092a280c46f8a050c4a27aa0a8c4ff22821bd4185856901fa1c0437d91c1091a3dc429d4149807a0b7a09ec6fb0d7e14148178701071e142437d8af9238204f40d0809f23a2110474389d3117234e209ec6fb0e0200748e8825d0a0a40bc1b8869115f2176c74389da82730624384406582720194704413993ae329443b41359cda1a947384065994a0192096c4c5149501960328fe713ae41a400e812d12d22c44525412d801a1abc715412b82362362032cebf00ca009409589d710e241d409686bf001a3ca44d8412d8b8a3afa095c1ed12c6072a093c6930a4a2c8a08fc2c3058209aa002c005192619b40d4410f803e15740ab410b8aa6153c07e4109804a04a2082c0250bed03f60e185c281df032c06ec1c3025d032e3068ff50196037407e85530bae23d442684930456041206ec60d1fea04240778b13021615d418880dc821703bc0848ff50c1a1afc7ac8319037242b2077c0ef0c1a032c06d41099fea18340658b5681df18340848ff50aea032c47280ef16ae1202084c0ef1e92183431d8ff50bae1132077cff50c1a18ec07e85530a9e155c2eb9167200606e41a080ef0a71041634a86be81df3fd430680cb0c7603bc801834106960d5207ec0cb0c7615d426640ef8c1a3fd4065811081d729cc78c84431286013c37383dc81cf088c40f40e3801a35d206fc66904d5037631b84930bae120447240db86d6062400680d581aa00747d4904c81ab17dc2c840cb8976092205ec0bd05e23dfc4b440bd817a032c2ab82f108dd032e05e82f10196154c23740cb813602f417880250d7e15d434182f1013602f42ba86bd0d2603540658ef509ee003c78340cb85e2026c05e84570d7a1afc1f9869102f60d2a05ec09b05e20ce204dc1c305e20074127409982a2090c389403d8132003400e89d70376444c01e4099803a02642b78ee68133430448640979f1a070c04b91a710d5025e7c6911721cd0256244831f04ed02262ec84651af101be0e1801d00de0bea042c3fb038e129a040c4f90a0a2072033ca1912fa264c15085aa80c713e42d8405986ca05c453e40198af2010c03180590ca21b3c09a833f0562) (ReplayFast.packedGroup 6 0x22a028c059004a024c006807b003a001c52183870f5a1dcc1a38059003203ac8a088d9023605d451d818f025224d200cc059011a19d40c0800713b6006425b828480330164046802511b219d44ed807b001a060400383ff027a313400c86b1068e044c0818a3b0de61bfc1b18051012a2dac36c409385fe01ea046c0071c11022e012821080f7060400389bb00b2009402c808b030203ac03d84dd042212dc03b407b87fe077404685330ffe209439f807b011601640068181000e12dc03b89790b3a18ac2fe84c50d9a06c40c2408d80f60604003801d012627340558b3111aa023432384e302a61c343b687ef098e108c78c80a08157009402c4093803a03ac0458059031e12dc4fd408d83020ffc00e8b3111aa06b4055408b8302246203dc181123201640c0800700ca12dc03b8377238201ea03bc67513b5016600680590302269a02cc2ff030228f40c080eb2282019406280591c5638746748139004615940b381e5015e03840748d390f7a02d412f87611bc6024c04680771c4101660c0812700b20d940ad80a5000e0604151806507fe00745f78b4d0c5a02d404580b501aa137405884b713b5022e4dd8a4301e6022a06ac00703020a8c1ff801d03c6266c4de80d50c510166075800700ca007471e80f3096e01644ed819f0201049e0c0914100ca03141b588d90206046c225826321823c0425540eb81d6445c093803708760052093c133006e0074525812712d103ae0e180ea826700dc5de40eb80ca00dc18140e19afe3db466140d58c022502057c06519d2386c0c980d4811706a412d8d8e80fb08a400f807c80ff452c26083d10116135a02cc4bf04c500f600e803d0bed001e1ff807f01c2001c0a8800d129210444ec860500b200744f189a70d5e142446c88f90f4a3d8c82a824105fe005202cc01d13c6269c0ed82ff0f5d00f6096900c8043077c29c400787fe104403f81510042001c006821b05e200744ee894913b2269c4f181db070e12d430080af0f5e1ea43d689e5080e15743cb87a3061e0f947f2897b0b92160c09b82a5227d001e01e80650042001c03f8411062e0f7400c8958807b0194010800702a203840f68411003a1ac429c803d037a016423b8e910cdd016630c859b148201641c5403d800e00740f685390d62430419081b308ee132c62e838a804305440f6807f082204fc09980eb007a0a2c189878b14e60084197863e81d704fc0f68539026601fc80e8e9d08ee03aa099c15707ae3d24438815100fe104400688d9129227644d389dd13ce277c057813282af276c86081ed0a72054403f8411003a25fc2cd81a71e4a426c284811d0692098a0a8c0e103da01942c9413f80fe0c6a070c0a501c2019418140e180ca0294430837500ca02948a0821b00fe104411f913d027e445c7c591a70a9a156c00681ed018a05440708b2312d1054600e8a4b043238ac25686ae827f10440528065047e44f48a0821b00fe031400682031f16292c2ad80e199d2038470e40f58b16162407a87888277259416282b91ae5037e08e80de820f068c0ab88d9029605b2072d157050103560a380e280b3410409d40338c6618c40e1803301de148c4eb8efd142d00fe178824e806f00fc0128111007e00941f18b570aea45048bc81f90bf207f406a80130baa00dc8148491088e0a5c4ed4037806e15d40fc8013007e00941f18b5701aa33540fe917920560f540b280590622039202cc037007e009402c874f039d039601b902b038603948218e0881cb00dc072803f06823d2409f40e5806e00fc01283f081ab42942758b18807f00dc06a902b007e04a400e809f001a3ea44ed811d1a2903568a0800d006e007406a862f2056070c06d83110512027c30d821b1f5208dc09040d5a05600dc0e1801d0c36086c17885e322820354083815906d606240af830f001a38bc71d8d3b004e054483280e482bf070c30d821b080a00347178e3b1a76009c45a90650b0637048928e3082b300dc81580d506220e0c322860b0339041e4d4803681ab003429e818906d60352072cdc104620a4a04ad02520520d8a01bc037012a041c5bd80e502d1041e0dd85f681cb025401b8420812b40ac04a85710876041c01b8341200601ac2fb85251dbe0064358831701ca2002083c0a500ca03b207cc585162d00de2ba85f7006e342c01b80958b4e40aa01bc5f50bee14248a78037013e3e0c04a841b02be233c801886f1f5234ea04ac5f50baa3b7c006800121c603e201bc5f70e0214dc2fb8701201a041c2fb81bb0bea17543808509229e474420d8363200640944378037205e05644ed40378bea17542fb8701020e06ec2848363204a453c1068edf23a240ac0c38037203a450404a418786c60dec2ea83170f0a1a74153867b089207040c38cad077d06ee0dd8c6b1f0506ee81583110376071601f8ddc837701ac767842100a906ce5f788208363233c3678188835f13bc8c9419d829a0002090cd3d1a82330451c8d44811317640448e48820f1bf42fc85d10dfa139433e40cb81960e42058c1e5038202c40598121033903ae075831281970aac0658106835b007408d88d48357162c07e41a98c020a3208fc11f1395069e2cd915c834b0af4367845f0c1210da0cfc0a50139066e1638d72832b074c238418d831a245c88b8636831b45048d3871f031a))) (q (q (ReplayFast.packedGroup 6 0x5c006809122763774762908106a6017c06987650ede05dc5064033934e00ae01589e100660bc400b8055081e013c028804f00aa103c1be808500c20a7401982f1002e0034031869300ce0e043d6876721720034021406780120cec0d288ce80c7005c019837d0635018600b802b00c2248c042889f00be00cc178837d001a0c6c0128a131aca029c077895080c3005c01982f100aa103c284804f00a3003404290b913b2035c4f3404f810a2262021cec313b100ce0428017049d00ae019805500560034028883909ba00cc1be80170012018401280630c1a20342e786890086013c3e340638a56117c0de88cf0d9a0612030c52b00c101461be801723a900ce2958e090d2600cc178809b0d7900ce4f3800d107213844ef800d13ce20e4274852b13b64204112402b801200cc124401780a200ac00b867f002e026400481c30af223f43278051066643740158f4900ce018c03f4067903a13e420640178132005c7a4805100ce0df406d40178012070c04c807d2282437443a8a090666007400689db1e52231401c8535002d019e02889a701323e0c0e1807d03de3d0400486370c1600ac006914111d20284771834b032e19240658f2900cd028604c801d1f0623a44ea8fe7045608dc0e191410436007430d800d1f5235040908d3d1a4a444c4999064813300740e18009060101460e18009003a18dc180802500120074006885102523ea404f81231a2900ae0e18009003a0c0400481c300561354028402b83860024199802a80a3070c00484148057028430d8051003a003444c89e7134e2764053908d069e00ac30287a51f5223647b1879b01320d44136899113be0dac23e40a180121d444a440518386002400e90cd03de0c02015c9e30386002400e830113c60024050875100a2070c0ed83850f4a3d8c3d6800d06663d244ed897b1292276417c813120aa0dcc0b78241029e26447a481db070a1ea43c886db095e047433489dd00561a4480e829f139231745aa81f08143279425c848713b501460ed89e3014202941c287a51ec6070c0048e09066601444ec816f129102964f180a103861b6c004801d1322279425a815b13ba0504704833303d23d24028814313b619fc45d801701bd02864dc89e2812b3b3c0bd4093800e1082043c01b013d020e00d809f0036469c04e9141001a066473a885913b500b6016801b800e0194042809501421b6c00d80ed014a2ef404591411f1a086c5258075801a02ac7148e2b010e33a200dc00700363b64054401b800e019442d809501da01d44e3814303da029401a91a70142009404280c501163e2c0868f8d10c205c4591854f0406082436783b30cf60a9c79a801b0106024c1ed91bd052a25a446c80e3015638a471581190649024e042801d012605cc46540ad818a0ca2055c00d1c3902a67c682da8143019400380ed012a01d40c08065000e1caa04ac007044d024e042801d060d023600e843b0aea3ee40b0408b800e15bc7c5894e810b001c02a405b856607e2025c01d00da070c025800909b5012e00e816300fa45047f38009009620ec0e190dd0d7a25a2025c9d7081e0ffc7f38009003a186c86e86370d7a0fbc0068e1f1c3a38ac714804b0436111440b87bb1afe0e2469c404b801a007402d804b0016249c48f89130e7a217203ec0090c7901ee11582d880df00242fb405183863fd200bca770185002600483ff00a200dc0d090310d7a005c305904300dd005e00b814d0011005e00483ff002d01be042913a801301bc02a807b003a00dc004840f038a093a03dc06f0c16014435683fd017e461c02a8633003a00dc03d86bd1f32064434982190f1e093a03dc055006e01bc30580510d5a0ff40dc8f590c66007430d828900f6450400689691c3a38a47168ce9117e3f2c51c407b80de02fc00e8f1480df41a40068055006e06342ba8a17006e0d047f3801d00de02a48a88fa9017a0052037c633003a00dc15a8009092e060c4f24051803a00dc028824e80b306240df88ce80a300dc03789ad0c160164421869d0172014202cd02700b101be02c8599204e44f42e5860b0a26044202cc03700dd01461bd8258808b01143a387b310263dec72a91051cd901160228f7b0f6a1d2c0288dc9220a3712028c3df01f2394a022ce5507be372a00cc0550d4200347258e410b06014475f822d0436370c02280191a7a01641418e4d0b52097c05688131bce390c3a38a8e80b341a40284019801a392c02a80190c3a445c7264019801a39040288ebf045a370c022821b00b20064725858300aa1a8429f88130e8e3bb41d8858707b60b442698ecb15c1014602c82f1003200347208e4b00aa1a84676822900a214fc0a288131af21d1c5588e4300f603dc0c5809d01e22ef40f280ff15c101ee07680cf1141014667686a10c3a3934028855f1c9e05148898d7880a333b4114805121e203dc4098ac71c8501660068e4b1c3a00dc1418e410b061a8402a8e4d0c3a168c40987470032329467680591562446401c8e4307b601ec0fb89250a9e017c3ca88a080f700dc726822b1b86043c0cf8d3c80b3003406840519a7a33b4067807c8033003431d863d2062182430380370d72387424080bd0252048c6bc4007800e3824049801900f6003402c818101d60ffc028808b1071014602c8019030203ac028808b89ba) (ReplayFast.packedGroup 6 0x43046c1801900f635ac2c2800b111a00fc58b8d78800f00540068007004a141400088e90421000e8a08e4f003639bc13580290022007c53580191c7e00dc03d829f002e37340108035194a00c467b8e590082465400487b303b2045c08e874500f2000a010c01704ce351200fc01f0002005a00fc01f0106178c130401f84d6004c2d582b71c5a09ac652814719ed004600d826b0436002c00f80190b563e3481582b71c5a098483681f3087209cc00882e1214206f200fc01b0016086c737807b14d638b4041902b0452351400b8cf7005e016c6c8401b825e275c67b826b04720514716401988e206540cd85aa802f005c67a8cd31b96005c67a9141004200f46a18e4d004e3294715801902aa006a00cd1411c9a008422784671cce00ec73840178042008c3e98021004615e400f80191cda005c89b86ab1c55008e00f80190269005e00c800b1b96008401e8d431cda393414180171799007e010803d1a86007c01c80191cda2f4c8a08e4d050629e43d987b90f6a1e1c408874b004638ac114821f162e441429f8dcb0a8a151c2c0857f1caa015c0198e71008a385c56d87c30086112c0388ded0cd61ccc02380cd04de01743618244808f2b6c22582550b6901160198e7100460ae47154043806639c401080231c5600e402d82c31c7900ce8898020804745047268021007a350c00f8039003239b40118e711e4a0f8410d80f91b95008e8a080191cda393453c87b50e96008428a8f011b9500860108d85028e33d2010d1411b0a39340108ca51c55008623480291d7e08ec736815519a6372a00dc9d71cd90066860814b1c55005e2c280c70192033400f804117a60a0c7268b171eda419439c87b31dda2a940ff8131213e208c414879700a60bf407d8072802b037403e83ff002e247400a800b04260062009c323041e231c15981f51d6205c2007c00f002601dc339867507420034044401380261bfc33a80250205004e1a980d8801f19d40844009872a0452001c023000500162b284828003003c2b480050002002401b886d023e00cc07a8fe701fa05c479684310a7206d40f8400f801e001401b86bf000200cc7f380130012322a009d17912d22592007c00f0aea00242f4400f806e0024019806f00360082002c03722262a0c88b806f0dfa1bec0834001806601bc01b8043000a2c4428491890002196c78c91410e86281a000c0370002010c002857506063bd40a4800f002614e415881b7084a00dc1bd8b7306d20bb2021c575175615d400485570be900860a48536800b00dc0108693000a1aea010c009006e03f40d5858f05da06dc0104033801200cc0498054803b009400e403f84ea360a003c007012900f6003809c8067001c7674031800e246a00ec007013d006e20d8007800e00744f14007800e4024042814d000e019407680b700ca001c2f3801b00d6269c4f0873f011e0214296817911b1006e00d8065000e00c40f2802500de05fa018c0430066192c01f8031007a25a434986bd05c616e42d9828101ca1d4c09681ae8087192c525803e8067010c0328033029600fa021c64b031100fe8a0803f0036192c0068065000e216c0828e1b011a233a01fc2e3007e08bc055800d05c6086c0328dbf1c5602b4674403f803600fc00e82e30c960214006821b00ca001c03a817f1c360d641a781e511a900fe042800d0e1d00f6042801d12ad00c68a08065000e03b4018803d003a278c01a800d00360e3c0f6808500ca001c4e380f1014638a470d83430166187471590af020a016201ec031001a07b40328007018a3dac1ba803d04d21e4c0558ce91c56086c469403180360e3c4b4808b234e2c8c5254019801218da000c00d00ca28c4025809500620194518802f1e46334c00080e7001a01a4023804d00923f9c80f8a4b00323d240f48531228e0b241ec815d068a0d7422e401999a60194518802f1e4600040738fe7149601a4026806d0476003471486e50d42086c00c91410f6a1a1c70e403180ca28c40178f2319a60004073806d047600940188fe71496241409e403180ca28c4006804b012900060328a3100960034000809480330194518800d00da08ec714883d024a04f48a080e308962b9470e4001806201945188fe712d2334c0178069009a01b411d800d1c521b9470f8dbf0002012c10d883d1c3a106c1ed83df0e8e1ecc4098faf117e0064012812512aa0e5a00ccd0f0cfe2564712844b0be6382a000c00d00ca28c4025806d0476000400c803f116e2a0c45f403f803201940178069009a28c4024883d01761c94253913b1fce14dc8168969010204f200cc06500da08ec0178069009a450401f800d000228c4025821b107a3c8c66986a101ce00640218a4b1fce462c1c6816b024a020c77a83db12660112021ce290dca18747d78e2b102e445c3dd8b051a7100fe00b89e280670034675402b9f5a35fa00ac055002a103c0198fe703de0c3401589f1096a12e44f589e91e9220dc84088db13e60d5c4f6402b806600547f3830d2196021400b800d2172279444c894903b23b0c3b187d5096a3f941d589dc802b021400a8017007d005601589a70086005400b8f7f2276079c0048a731fe20d6c3c58ff50c1a0304085824c808700540f38392802b010c019801700aa0c3404b8015230a460c15981f4808727840be8085199e)) (q (ReplayFast.packedGroup 3 0x9400a8003001e0014071830513c9000e002800d000629ac09d802d0002004c5234005804a1b6c00680370032005c00280070012003404384df093900260068037002e000c2b180091a2a291c1318ca5218245040098ccd12e635e46b98a790c861ee43da87b710221d2c40d801b002217ac33384c2803700346bc80170ac61794015859f0b423ca44234005801a00dc00b801905e21b6c32f90c10036360c00e8d1504be32948a0906f059e333459e8d79043608ac3c6842f1ad63d8c0028f810f05006e006801704ce469c68a4019804a005688980070251004600a89fa801700543574009a282000c163833b14d6) (ReplayFast.packedGroup 0 0x400680170016000c012812a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27423 : (runProg 6 (evenMask 217) (s27423,get4 s27423 0) p27423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have u26 := (R (R (R (R (R Z5542 u36 36) u38 38) u90 90) u100 100) u102 102)
  have good : Claims4 f s27423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u17 17),(R (R Z5774 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2038,Z6458,Z2038,Z2038⟩,⟨(R u63 Z2815 63),Z7442,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4836,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5914,Z1181,Z1181⟩,⟨Z2179,Z6627,Z2179,Z2179⟩,⟨(R Z3015 u90 90),Z7640,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z5183,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),Z6068,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2381,Z6836,Z2381,Z2381⟩,Z3223⟩,⟨⟨Z705,(R (R Z5614 u36 36) u100 100),Z705,Z705⟩,⟨Z1627,Z6284,Z1627,Z1627⟩,⟨(R u49 Z2596 49),(R Z7091 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5794 u38 38) u102 102),Z979,Z979⟩,⟨(R (R Z2082 u100 100) u102 102),Z6496,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2875,(R Z7504 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4865 u36 36) u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1236 26),Z5982,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u108 108),Z6690,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z7696,Z3071,Z3071⟩⟩,⟨⟨Z492,(R (R Z5270 u36 36) u100 100),Z492,Z492⟩,⟨Z1471,Z6099,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6899,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨Z721,(R (R Z5678 u38 38) u102 102),Z721,Z721⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6334,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2654,Z7131,Z2654,Z2654⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5810 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2130 u97 97),Z6548,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2920 49),(R Z7522 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4895,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),Z6014,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2303,(R Z6717 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7852,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5455 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 (R u22 Z1505 22) 26),Z6132,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2510 49),(R Z6956 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z5724 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u97 97),(R Z6372 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2696 u100 100),(R Z7309 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4777,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1090 22),Z5843,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u44 Z2147 44),Z6587,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2966,(R Z7550 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z390,(R (R Z5152 u36 36) u100 100),Z390,Z390⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨Z2351,Z6781,Z2351,Z2351⟩,Z3196⟩,⟨⟨(R u79 Z658 79),Z5496,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z6167,Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6995,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3380⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,Z6408,Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z7398 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,(R (R Z5778 u36 36) u100 100),Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),Z6467,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z7488,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4849 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1186 22),Z5956,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2183 u108 108),Z6639,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),Z7651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5212 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1414 12),Z6078,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2390,Z6866,Z2390,Z2390⟩,(R Z3227 u128 128)⟩,⟨⟨Z709,Z5636,Z709,Z709⟩,⟨Z1644,Z6291,Z1644,Z1644⟩,⟨(R u113 Z2621 113),Z7095,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5798 u38 38) u102 102),Z990,Z990⟩,⟨Z2096,Z6520,Z2096,Z2096⟩,⟨Z2883,(R Z7509 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4871 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5988,Z1274,Z1274⟩,⟨Z2241,Z6696,Z2241,Z2241⟩,⟨(R u44 Z3087 44),Z7716,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5277 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,Z6108,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6930,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5710 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6346,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2671 u36 36),Z7155,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,(R (R Z5814 u38 38) u102 102),Z1064,Z1064⟩,⟨(R Z2135 u97 97),Z6559,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2932 49),(R Z7527 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z5062,Z364,Z364⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6019,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2326,Z6727,Z2326,Z2326⟩,(R u127 Z3151 127)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u26 Z1512 26),Z6140,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),Z6972,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3319⟩,⟨⟨(R u79 Z752 79),Z5740,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6380 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),(R Z7317 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4782,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,Z5852,Z1129,Z1129⟩,⟨(R u44 Z2151 44),Z6595,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u26 Z2984 26),(R Z7556 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5156 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z6047 u88 88),Z1389,Z1389⟩,⟨Z2360,(R Z6794 u88 88),Z2360,Z2360⟩,Z3200⟩,⟨⟨Z688,Z5503,Z688,Z688⟩,⟨(R (R Z1551 u86 86) u90 90),Z6242,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),Z7034,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3399⟩,⟨⟨(R u79 Z788 79),(R (R Z5761 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,Z6428,Z2004,Z2004⟩,⟨(R u22 Z2768 22),(R Z7404 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),(R (R Z5784 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,Z6480,Z2065,Z2065⟩,⟨(R u127 Z2847 127),(R Z7494 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4855,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1193 22),Z5967,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2188 u108 108),Z6647,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),Z7671,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R Z5249 u38 38) u102 102),Z455,Z455⟩,⟨Z1438,Z6088,Z1438,Z1438⟩,⟨Z2397,Z6885,Z2397,Z2397⟩,(R u63 Z3237 63)⟩,⟨⟨Z713,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z713,Z713⟩,⟨(R (R Z1656 u88 88) u128 128),Z6304,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2632 113),Z7112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5802 u38 38) u102 102),Z1004,Z1004⟩,⟨(R Z2108 u33 33),Z6528,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2891,(R Z7513 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4875 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5994,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2248 44),Z6704,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3101,Z7731,Z3101,Z3101⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5284 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1494,(R Z6116 u88 88),Z1494,Z1494⟩,⟨(R u44 Z2467 44),Z6936,(R u44 Z2467 44),(R u44 Z2467 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z734 15),(R (R Z5715 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6354 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2680,Z7169,Z2680,Z2680⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5819,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u44 Z2139 44),Z6564,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2947 113),(R Z7532 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z372,(R (R Z5138 u36 36) u100 100),Z372,Z372⟩,⟨Z1341,Z6027,Z1341,Z1341⟩,⟨Z2330,Z6738,Z2330,Z2330⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5469 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z6148,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6980,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R u79 Z757 79),Z5748,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6391 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2727 113),Z7343,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩⟩,⟨⟨⟨Z194,(R (R Z4803 u36 36) u100 100),Z194,Z194⟩,⟨Z1167,Z5860,Z1167,Z1167⟩,⟨Z2155,Z6603,Z2155,Z2155⟩,⟨Z2997,(R Z7566 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5160 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1394,Z6055,Z1394,Z1394⟩,⟨(R Z2369 u38 38),(R Z6800 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3209⟩,⟨⟨Z692,(R (R Z5598 u36 36) u100 100),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6252,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z7070,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3454⟩,⟨⟨(R u82 Z906 82),(R (R Z5766 u36 36) u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2015,Z6444,Z2015,Z2015⟩,⟨(R Z2800 u102 102),Z7423,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),(R (R Z5788 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6488,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2855,(R Z7500 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1197 22),(R Z5975 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2198 44),Z6667,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3061 127),Z7690,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z470 12),Z5266,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6094,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,(R u63 Z3244 63)⟩,⟨⟨Z717,(R (R Z5670 u36 36) u100 100),Z717,Z717⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6311,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z7118,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1011 82),(R (R Z5806 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2113,Z6539,Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7518 u88 88),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z4886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),Z6000,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6711,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3119 u128 128),Z7758,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z5432,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z6124,Z1499,Z1499⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6947 u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z5719 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6362 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2688,Z7296,Z2688,Z2688⟩,Z3637⟩⟩,⟨⟨⟨Z139,Z4769,Z139,Z139⟩,⟨(R u22 Z1080 22),Z5835,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2143,Z6571,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R Z7545 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z379,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z379,Z379⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5478 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1520 22),Z6159,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6985,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3352⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1923 u97 97),(R Z6399 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2738 113),Z7351,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4827,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1176 u88 88),Z5872,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,Z6619,Z2169,Z2169⟩,⟨Z3008,Z7587,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),Z5173,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u12 Z1400 12),Z6062,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2375,Z6818,Z2375,Z2375⟩,Z3213⟩,⟨⟨Z697,Z5606,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6268,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7085 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3463⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5770 u36 36) u100 100),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2027,Z6452,Z2027,Z2027⟩,⟨(R (R Z2804 u86 86) u102 102),Z7434,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R (R Z5775 u36 36) u100 100),Z948,Z948⟩,⟨Z2039,Z6460,Z2039,Z2039⟩,⟨(R u63 Z2821 63),Z7443,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4839 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1183 22),Z5942,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2180,Z6628,Z2180,Z2180⟩,⟨(R Z3016 u90 90),Z7641,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),Z5188,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6071,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨Z2384,Z6837,Z2384,Z2384⟩,(R Z3224 u128 128)⟩,⟨⟨Z706,(R (R Z5615 u36 36) u100 100),Z706,Z706⟩,⟨Z1629,Z6286,Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z7092 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5795 u38 38) u102 102),Z980,Z980⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨Z2878,(R Z7505 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4866 u36 36) u100 100),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1238 26),Z5983,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2237 u108 108),Z6691,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3082,Z7703,Z3082,Z3082⟩⟩,⟨⟨Z503,(R (R Z5273 u36 36) u100 100),Z503,Z503⟩,⟨Z1478,Z6100,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6917,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨Z722,Z5704,Z722,Z722⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6336,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R Z2668 u36 36),Z7133,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1025 22),(R (R Z5811 u38 38) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2131 u97 97),Z6555,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2921 49),(R Z7523 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z4899,Z349,Z349⟩,⟨(R u26 Z1301 26),Z6015,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2304,Z6719,Z2304,Z2304⟩,(R u63 Z3128 63)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5458,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u26 Z1506 26),Z6135,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2511 49),(R Z6957 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z749 79),Z5735,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z6375 u88 88),Z1885,Z1885⟩,⟨(R Z2697 u100 100),(R Z7310 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3645⟩⟩,⟨⟨⟨Z173,Z4778,Z173,Z173⟩,⟨(R u22 Z1091 22),Z5845,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u44 Z2148 44),Z6588,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u26 Z2972 26),(R Z7551 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z392,(R (R Z5153 u36 36) u100 100),Z392,Z392⟩,⟨Z1377,Z6043,Z1377,Z1377⟩,⟨Z2352,Z6782,Z2352,Z2352⟩,Z3197⟩,⟨⟨(R u79 Z659 79),Z5497,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6168,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3392⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨Z2753,(R Z7399 u88 88),Z2753,Z2753⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,(R (R Z5779 u36 36) u100 100),Z952,Z952⟩,⟨(R (R Z2052 u36 36) u38 38),Z6472,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z7489 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4850 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,Z5958,Z1190,Z1190⟩,⟨(R Z2184 u108 108),Z6640,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z7653,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5213 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,Z6079,Z1425,Z1425⟩,⟨Z2393,Z6867,Z2393,Z2393⟩,(R Z3229 u128 128)⟩,⟨⟨Z710,Z5650,Z710,Z710⟩,⟨(R Z1653 u88 88),Z6292,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2622 113),Z7096,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z998 82),(R (R Z5799 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2104 u33 33),Z6522,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2884,(R Z7510 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4872 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5990,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2243 44),Z6700,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3091 44),Z7717,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5280 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,Z6112,Z1482,Z1482⟩,⟨Z2454,(R Z6932 u88 88),Z2454,Z2454⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5711 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z6348,Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z7156,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5815 u38 38) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z7528 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,(R (R Z5092 u36 36) u100 100),Z365,Z365⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6020,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2327,Z6729,Z2327,Z2327⟩,(R u127 Z3152 127)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5466 u36 36) u100 100),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u26 Z1513 26),Z6143,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6975,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3320⟩,⟨⟨(R u79 Z753 79),Z5741,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6386 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2707 49),(R Z7318 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4783,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,Z5855,Z1130,Z1130⟩,⟨(R u44 Z2152 44),Z6596,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,(R Z7563 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z401,(R (R Z5157 u38 38) u102 102),Z401,Z401⟩,⟨Z1390,(R Z6048 u88 88),Z1390,Z1390⟩,⟨Z2361,(R Z6795 u88 88),Z2361,Z2361⟩,Z3201⟩,⟨⟨Z689,Z5504,Z689,Z689⟩,⟨(R (R Z1552 u86 86) u90 90),Z6244,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),(R Z7054 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3434⟩,⟨⟨(R u79 Z792 79),(R (R Z5762 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2006,Z6436,Z2006,Z2006⟩,⟨(R Z2774 u38 38),(R Z7408 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),(R (R Z5785 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2066,Z6482,Z2066,Z2066⟩,⟨(R u127 Z2849 127),(R Z7497 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4856,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1194 22),Z5968,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z7677,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R (R Z5258 u36 36) u100 100),Z459,Z459⟩,⟨(R (R Z1441 u76 76) u90 90),Z6090,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2398 u102 102),Z6886,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3238 63)⟩,⟨⟨Z714,(R (R Z5665 u36 36) u100 100),Z714,Z714⟩,⟨(R (R Z1657 u88 88) u128 128),Z6306,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2633 113),Z7114,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5803 u38 38) u102 102),Z1005,Z1005⟩,⟨(R Z2109 u33 33),Z6532,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2897,(R Z7514 u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z331 79),Z4879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z5995,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6706,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3106,Z7732,Z3106,Z3106⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5295,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1495,Z6119,Z1495,Z1495⟩,⟨Z2478,Z6943,Z2478,Z2478⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z741 15),(R (R Z5716 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6356 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2682,Z7170,Z2682,Z2682⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4758 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),Z5822,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2140 44),Z6566,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),(R Z7536 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z376,(R (R Z5139 u38 38) u102 102),Z376,Z376⟩,⟨Z1343,Z6028,Z1343,Z1343⟩,⟨Z2342,Z6742,Z2342,Z2342⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5470 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z6155,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2530 113),Z6981,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5750,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6393 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2731 113),Z7346,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4807,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1168,Z5864,Z1168,Z1168⟩,⟨Z2156,Z6607,Z2156,Z2156⟩,⟨Z3002,Z7567,Z3002,Z3002⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5161 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1395 26),Z6056,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2370 u38 38),(R Z6803 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3210⟩,⟨⟨Z693,(R (R Z5599 u38 38) u102 102),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6256,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),(R Z7082 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z5767 u36 36) u100 100),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2016,Z6447,Z2016,Z2016⟩,⟨(R Z2801 u86 86),Z7424,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3813,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z970,(R (R Z5789 u38 38) u102 102),Z970,Z970⟩,⟨(R (R Z2079 u100 100) u102 102),Z6491,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2859,(R Z7501 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4861 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1198 22),(R Z5976 u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2229,Z6668,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z7693,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z5267,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6095,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6891,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨Z718,(R (R Z5671 u36 36) u100 100),Z718,Z718⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6312,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2645,Z7121,Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1012 82),(R (R Z5807 u38 38) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2115,Z6540,Z2115,Z2115⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7519 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),Z4888,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),Z6003,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6712,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7765,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z5440,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z6128,Z1500,Z1500⟩,⟨(R Z2504 u128 128),(R Z6948 u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z5721 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6363 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2691,Z7305,Z2691,Z2691⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u22 Z1084 22),Z5838,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2144,Z6575,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R Z7546 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R (R Z5149 u36 36) u100 100),Z380,Z380⟩,⟨Z1370,Z6038,Z1370,Z1370⟩,⟨Z2347,(R Z6765 u88 88),Z2347,Z2347⟩,Z3177⟩,⟨⟨(R u79 Z647 79),Z5484,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,Z6160,Z1529,Z1529⟩,⟨Z2541,Z6989,Z2541,Z2541⟩,Z3353⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1977,(R Z6400 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z7352,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4829 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z5874,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,Z6620,Z2170,Z2170⟩,⟨Z3012,Z7633,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z423 1),Z5175,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1401,Z6063,Z1401,Z1401⟩,⟨Z2377,Z6827,Z2377,Z2377⟩,Z3220⟩,⟨⟨Z702,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7087 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3465⟩,⟨⟨Z917,(R (R Z5771 u36 36) u100 100),Z917,Z917⟩,⟨Z2028,Z6454,Z2028,Z2028⟩,⟨(R (R Z2805 u86 86) u102 102),Z7435,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,(R (R Z5776 u36 36) u100 100),Z949,Z949⟩,⟨Z2040,Z6463,Z2040,Z2040⟩,⟨(R u63 Z2826 63),Z7451,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1184 22),Z5954,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2181,Z6631,Z2181,Z2181⟩,⟨(R Z3017 u90 90),Z7642,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),Z5191,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6072,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨Z2386,Z6842,Z2386,Z2386⟩,(R Z3225 u128 128)⟩,⟨⟨Z707,(R (R Z5621 u38 38) u102 102),Z707,Z707⟩,⟨Z1630,Z6288,Z1630,Z1630⟩,⟨(R u49 Z2598 49),(R Z7093 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z5796 u38 38) u102 102),Z988,Z988⟩,⟨Z2084,Z6504,Z2084,Z2084⟩,⟨Z2880,(R Z7506 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z300,(R (R Z4867 u36 36) u100 100),Z300,Z300⟩,⟨(R u26 Z1239 26),Z5984,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2238 u108 108),Z6692,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3085 44),Z7710,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5274 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z6106,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6918 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨Z723,Z5706,Z723,Z723⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6340,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2669,Z7135,Z2669,Z2669⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1049 u17 17),(R (R Z5812 u38 38) u102 102),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2133 u97 97),Z6556,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2926 49),(R Z7524 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u26 Z1304 26),Z6016,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2313,Z6720,Z2313,Z2313⟩,(R u63 Z3136 63)⟩,⟨⟨(R u12 Z579 12),Z5461,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u26 Z1507 26),Z6136,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),(R Z6958 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R u79 Z750 79),Z5736,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6376 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2698 u100 100),(R Z7311 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3647⟩⟩,⟨⟨⟨Z179,Z4780,Z179,Z179⟩,⟨(R u22 Z1092 22),Z5847,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2149 44),Z6591,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u26 Z2978 26),(R Z7553 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z394,(R (R Z5154 u36 36) u100 100),Z394,Z394⟩,⟨Z1382,Z6044,Z1382,Z1382⟩,⟨Z2355,Z6791,Z2355,Z2355⟩,Z3198⟩,⟨⟨(R u79 Z660 79),Z5500,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6236,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z7000,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3393⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,Z6412,Z2001,Z2001⟩,⟨(R u22 Z2757 22),(R Z7400 u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3771,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z953,(R (R Z5781 u36 36) u100 100),Z953,Z953⟩,⟨(R (R Z2053 u36 36) u38 38),Z6478,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z7490 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4852,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z5959,Z1191,Z1191⟩,⟨(R Z2186 u108 108),Z6643,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3045 127),Z7667,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5219,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,Z6080,Z1427,Z1427⟩,⟨(R Z2395 u102 102),Z6873,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3232 63)⟩,⟨⟨Z711,(R (R Z5653 u36 36) u100 100),Z711,Z711⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6294 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2623 113),Z7107,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z999 82),(R (R Z5800 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2105 u33 33),Z6524,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2886,(R Z7511 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4873 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5991,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2245 44),Z6702,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3093,Z7727,Z3093,Z3093⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5281 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1490,(R Z6114 u88 88),Z1490,Z1490⟩,⟨(R u44 Z2465 44),Z6934,(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5713 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6350 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2673 u36 36),Z7159,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5816 u38 38) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u44 Z2137 44),Z6562,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2943 113),(R Z7529 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,(R (R Z5118 u38 38) u102 102),Z366,Z366⟩,⟨(R u26 Z1311 26),Z6023,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2328,(R Z6734 u88 88),Z2328,Z2328⟩,(R u127 Z3153 127)⟩,⟨⟨(R u12 Z586 12),(R (R Z5467 u36 36) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u22 Z1514 22),Z6144,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),Z6978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨(R u79 Z754 79),Z5744,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1897 u33 33),(R Z6388 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2717 49),(R Z7319 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4800,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,Z5857,Z1153,Z1153⟩,⟨Z2153,Z6599,Z2153,Z2153⟩,⟨Z2992,(R Z7564 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5158 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1392,Z6052,Z1392,Z1392⟩,⟨Z2364,(R Z6796 u88 88),Z2364,Z2364⟩,Z3203⟩,⟨⟨Z690,Z5506,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6248,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z7066,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3451⟩,⟨⟨(R u79 Z793 79),(R (R Z5763 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2007,Z6438,Z2007,Z2007⟩,⟨Z2781,(R Z7409 u88 88),Z2781,Z2781⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),(R (R Z5786 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2076,Z6484,Z2076,Z2076⟩,⟨(R u127 Z2850 127),(R Z7498 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z4857,Z275,Z275⟩,⟨(R u22 Z1195 22),Z5970,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 Z2191 44),Z6663,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z7685,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5259 u38 38) u102 102),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1442 u90 90),Z6091,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2399 u102 102),(R Z6887 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3239 63)⟩,⟨⟨Z715,(R (R Z5668 u36 36) u100 100),Z715,Z715⟩,⟨Z1712,Z6308,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z7116,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1006,(R (R Z5804 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2110,Z6535,Z2110,Z2110⟩,⟨(R Z2906 u128 128),(R Z7515 u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z334 79),Z4880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),Z5996,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6707,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3112,Z7752,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z524 15),Z5296,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1496,Z6120,Z1496,Z1496⟩,⟨Z2495,Z6944,Z2495,Z2495⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5717 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1791 u33 33),(R Z6358 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2684,Z7172,Z2684,Z2684⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4759 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1078 22),Z5826,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2141,Z6567,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z7537 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z377,Z5145,Z377,Z377⟩,⟨Z1364,Z6030,Z1364,Z1364⟩,⟨Z2343,Z6744,Z2343,Z2343⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5471 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z6156,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2531 113),Z6982,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328⟩,⟨⟨(R u15 Z761 15),Z5751,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6394 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2732 113),Z7349,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5867,Z1171,Z1171⟩,⟨Z2167,Z6615,Z2167,Z2167⟩,⟨Z3003,Z7577,Z3003,Z3003⟩⟩,⟨⟨Z406,(R (R Z5162 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6059,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2371,(R Z6804 u88 88),Z2371,Z2371⟩,Z3211⟩,⟨⟨Z694,Z5601,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6260,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7083 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3458⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z5768 u36 36) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2024,Z6448,Z2024,Z2024⟩,⟨(R (R Z2802 u86 86) u102 102),Z7430,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z977,(R (R Z5790 u38 38) u102 102),Z977,Z977⟩,⟨(R Z2080 u102 102),Z6492,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2871,(R Z7502 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4862 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1202,Z5978,Z1202,Z1202⟩,⟨Z2231,Z6671,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z7694,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1452,Z6096,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6892,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨Z719,(R (R Z5673 u38 38) u102 102),Z719,Z719⟩,⟨(R (R Z1736 u33 33) u36 36),Z6316,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2647,Z7126,Z2647,Z2647⟩,Z3591⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1016,(R (R Z5808 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2119,Z6543,Z2119,Z2119⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7520 u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4891,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z6007,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6713,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R (R Z3122 u108 108) u128 128),Z7796,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z5453,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1501 26),Z6130,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6949 u88 88),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z5722 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6364 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),(R Z7307 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4774 u36 36) u100 100),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u22 Z1085 22),Z5839,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2145,Z6576,Z2145,Z2145⟩,⟨Z2961,(R Z7548 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z383,(R (R Z5150 u36 36) u100 100),Z383,Z383⟩,⟨Z1371,Z6039,Z1371,Z1371⟩,⟨Z2348,Z6768,Z2348,Z2348⟩,Z3194⟩,⟨⟨(R u79 Z648 79),Z5491,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,Z6163,Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6990,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1978,Z6402,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z7381,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4834,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),Z5882,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2171,Z6623,Z2171,Z2171⟩,⟨(R Z3013 u90 90),Z7634,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z5176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1404 12),Z6064,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2378,Z6832,Z2378,Z2378⟩,Z3221⟩,⟨⟨Z703,(R (R Z5610 u36 36) u100 100),Z703,Z703⟩,⟨Z1606,Z6279,Z1606,Z1606⟩,⟨Z2594,(R Z7088 u88 88),Z2594,Z2594⟩,Z3467⟩,⟨⟨Z922,(R (R Z5772 u36 36) u100 100),Z922,Z922⟩,⟨Z2029,Z6455,Z2029,Z2029⟩,⟨Z2806,Z7440,Z2806,Z2806⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R (R Z5777 u36 36) u100 100),Z950,Z950⟩,⟨Z2050,Z6464,Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z7486,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1185 22),Z5955,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2182,Z6638,Z2182,Z2182⟩,⟨(R u63 Z3019 63),Z7646,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),Z5211,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1413 12),Z6075,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2387,Z6847,Z2387,Z2387⟩,(R Z3226 u128 128)⟩,⟨⟨Z708,(R (R Z5623 u38 38) u102 102),Z708,Z708⟩,⟨Z1631,Z6290,Z1631,Z1631⟩,⟨(R u49 Z2610 49),(R Z7094 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R Z5797 u38 38) u102 102),Z989,Z989⟩,⟨Z2089,Z6512,Z2089,Z2089⟩,⟨Z2881,(R Z7508 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4869 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,Z5986,Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6695,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,Z7715,Z3086,Z3086⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5275 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1480,Z6107,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6921,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6343,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2670 u36 36),Z7136,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5813 u38 38) u102 102),Z1063,Z1063⟩,⟨(R Z2134 u97 97),Z6558,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2929 49),(R Z7525 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z4901,Z354,Z354⟩,⟨(R u26 Z1307 26),Z6018,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2318,Z6721,Z2318,Z2318⟩,(R u63 Z3140 63)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5462,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z6139,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u49 Z2515 49),Z6971,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u79 Z751 79),Z5739,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6379 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2699 u100 100),(R Z7313 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3649⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4781,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1096 22),Z5848,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u44 Z2150 44),Z6592,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u26 Z2981 26),(R Z7555 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z397,(R (R Z5155 u36 36) u100 100),Z397,Z397⟩,⟨Z1388,(R Z6046 u88 88),Z1388,Z1388⟩,⟨Z2358,(R Z6793 u88 88),Z2358,Z2358⟩,Z3199⟩,⟨⟨Z671,Z5502,Z671,Z671⟩,⟨(R Z1549 u90 90),(R Z6238 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z7026,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3397⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,Z6416,Z2002,Z2002⟩,⟨(R u22 Z2762 22),(R Z7401 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z5783 u36 36) u100 100),Z960,Z960⟩,⟨Z2064,Z6479,Z2064,Z2064⟩,⟨(R u127 Z2846 127),(R Z7491 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4853,Z247,Z247⟩,⟨Z1192,Z5960,Z1192,Z1192⟩,⟨Z2187,Z6644,Z2187,Z2187⟩,⟨(R u127 Z3049 127),Z7670,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5238 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,Z6087,Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6881,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3235 63)⟩,⟨⟨Z712,Z5656,Z712,Z712⟩,⟨(R Z1655 u128 128),Z6298,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2624 113),Z7108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3847,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1000 82),(R (R Z5801 u38 38) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2107 u33 33),Z6527,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2888,(R Z7512 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4874 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5992,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6703,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3099,Z7730,Z3099,Z3099⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5282 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1492,(R Z6115 u88 88),Z1492,Z1492⟩,⟨(R u44 Z2466 44),Z6935,(R u44 Z2466 44),(R u44 Z2466 44)⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R u15 Z732 15),(R (R Z5714 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6352 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2678,Z7162,Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5818,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u44 Z2138 44),Z6563,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2946 113),(R Z7530 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z369,(R (R Z5128 u36 36) u100 100),Z369,Z369⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6026,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2329,Z6737,Z2329,Z2329⟩,(R u127 Z3154 127)⟩,⟨⟨Z618,(R (R Z5468 u36 36) u100 100),Z618,Z618⟩,⟨(R u22 Z1515 22),Z6147,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2526 113),Z6979,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨(R u79 Z755 79),Z5747,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6390 u88 88),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z7334,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4802,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1154,Z5858,Z1154,Z1154⟩,⟨Z2154,Z6600,Z2154,Z2154⟩,⟨Z2994,(R Z7565 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5159 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,Z6054,Z1393,Z1393⟩,⟨Z2367,(R Z6799 u88 88),Z2367,Z2367⟩,Z3208⟩,⟨⟨Z691,Z5507,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6250,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7068 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3452⟩,⟨⟨(R u79 Z794 79),(R (R Z5764 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2009,Z6440,Z2009,Z2009⟩,⟨Z2790,(R Z7410 u88 88),Z2790,Z2790⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),(R (R Z5787 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6487,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z7499 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z4858,Z284,Z284⟩,⟨(R u22 Z1196 22),(R Z5974 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u44 Z2197 44),Z6664,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3057 127),Z7687,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z5265,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6092,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),Z6889,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3242 63)⟩,⟨⟨Z716,(R (R Z5669 u36 36) u100 100),Z716,Z716⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6310,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z7117,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1010 82),(R (R Z5805 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2112,Z6536,Z2112,Z2112⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7516 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z335 79),Z4881,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),Z5999,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6710,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7755,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),Z5310,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,Z6123,Z1497,Z1497⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6946 u88 88),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z743 79),(R (R Z5718 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z6360 u88 88),Z1808,Z1808⟩,⟨Z2686,(R Z7293 u88 88),Z2686,Z2686⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1079 22),Z5833,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2142,Z6568,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R Z7539 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z378,Z5147,Z378,Z378⟩,⟨Z1366,Z6031,Z1366,Z1366⟩,⟨Z2344,Z6746,Z2344,Z2344⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5472 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),Z6158,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2534 113),Z6983,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3351⟩,⟨⟨(R u15 Z762 15),Z5752,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6398 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2733 113),Z7350,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4811,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,Z5869,Z1174,Z1174⟩,⟨Z2168,Z6616,Z2168,Z2168⟩,⟨Z3005,Z7586,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5163 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1398 26),Z6060,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2374 u38 38),(R Z6805 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3212⟩,⟨⟨Z695,Z5605,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6264,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z7084 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3460⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5769 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2025,Z6450,Z2025,Z2025⟩,⟨(R (R Z2803 u86 86) u102 102),Z7432,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,(R (R Z5791 u38 38) u102 102),Z978,Z978⟩,⟨(R Z2081 u100 100),Z6495,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2872,(R Z7503 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4864 u36 36) u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨Z2235,Z6672,Z2235,Z2235⟩,⟨Z3068,Z7695,Z3068,Z3068⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5269 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1470,Z6098,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6898,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z720,(R (R Z5676 u38 38) u102 102),Z720,Z720⟩,⟨(R (R Z1737 u33 33) u38 38),Z6328,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2652,Z7127,Z2652,Z2652⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R Z1021 u88 88),(R (R Z5809 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,Z6547,Z2121,Z2121⟩,⟨Z2912,(R Z7521 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4892,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1298 26),Z6008,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2300,Z6716,Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u128 128),Z7839,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5454 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1502 22),Z6131,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),(R Z6952 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z5723 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6371 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2695,(R Z7308 u88 88),Z2695,Z2695⟩,Z3642⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4775 u38 38) u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u22 Z1086 22),Z5841,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2146,Z6579,Z2146,Z2146⟩,⟨Z2965,(R Z7549 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z386,(R (R Z5151 u36 36) u100 100),Z386,Z386⟩,⟨Z1375,Z6040,Z1375,Z1375⟩,⟨Z2349,(R Z6779 u88 88),Z2349,Z2349⟩,Z3195⟩,⟨⟨(R u79 Z656 79),Z5495,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,Z6164,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6991,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1980,Z6404,Z1980,Z1980⟩,⟨(R u113 Z2744 113),Z7397,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4835,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),Z5890,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z6624,Z2172,Z2172⟩,⟨(R Z3014 u90 90),Z7639,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6067,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨Z2380,Z6835,Z2380,Z2380⟩,Z3222⟩,⟨⟨Z704,(R (R Z5613 u36 36) u100 100),Z704,Z704⟩,⟨Z1617,Z6280,Z1617,Z1617⟩,⟨(R u49 Z2595 49),(R Z7089 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3498⟩,⟨⟨(R Z940 u17 17),(R (R Z5773 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,Z6456,Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z7441,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27423 ok27423)
