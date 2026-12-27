import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s36758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 129756331606096) (lf 57349)) (node (lf 4362346525) (lf 7822347312344609701912) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 16107044960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1044950569250971730) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3277173) (lf 7674755365147364638780) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 7896134290838605381660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5704818709) (lf 1044909887320743944) (lf 5704818709) (lf 5704818709)) (node (lf 8121147497) (lf 8117396129536604045320) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403094675) (lf 7895891089861657165840) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 136347495694376) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1062972118746890278) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 7674611227969055965204) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 6420169582758764707864) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 117660227125306) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1004410481391730744) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 7674674290458467172394) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3211609) (lf 8117414167024857743410) (lf 872488965)) (node (lf 352291) (lf 1116976278525444120) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 9150666037728258162766) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 8117197971152999383048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537246859) (lf 107212584583192) (lf 8707773037675025088580) (lf 10537246859)) (node (lf 12282388627) (lf 819750793317302312) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1004411577950584844) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 945830696323792904) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 963849490866176016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 117659421818926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 14966734898) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658034753) (lf 9933062164) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 864774695634141208) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 113262583201856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 1004410481660166204) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 101167015591986) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 7231970454783723536440) (lf 11208302727)) (node (lf 1035927981531652230) (lf 1134992876326158364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222141603906) (lf 1135024762163822678) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 7231889363602151653384) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 6442778659) (lf 1044956067614490716) (lf 11745222791)) (node (lf 103366442500244) (lf 1116994970222805032) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967255) (lf 828743701672427540) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 101164465455116) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 7822284257551779889168) (lf 3691192343) (lf 3691192343)) (node (lf 1581245) (lf 9150422830154240180278) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 14094426194) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 8707745989688981749780) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 9297942723055982067736) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995657) (lf 963875879816708160) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 1062957277017636932) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 120958627840056) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098951421956) (lf 3178861) (lf 8707854095871248138296) (lf 9740061028098951421956)) (node (lf 15772016811) (lf 9297996768450533867548) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 666607518017028104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 129751499767816) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114908697043081) (lf 116561319559252) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 16643981352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910140) (lf 7674692288364302270476) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3825410069) (lf 7896161305839299887120) (lf 3825410069) (lf 3825410069)) (node (lf 1564855) (lf 9150539923744552026166) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004406082942500914) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 8560136018197622521894) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 105563317338136) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 138552290541646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 1004417079669555274) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 120959433146436) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 129756465823826) (lf 90119)) (node (lf 6509830169) (lf 7896161310237346398232) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967755) (lf 138554572243056) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 1044956066809110620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 3449251) (lf 8707800054874742849596) (lf 13624369291)) (node (lf 131403384971431) (lf 9150539909450900865052) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 1004384090159480844) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034793) (lf 8707709954294892953608) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 7084369475098456277038) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 1004400584847409194) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 8707628896098669903892) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 85772107743256) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1004413779926663224) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 8117414162626811232298) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 8560172053591711318066) (lf 4630618117)) (node (lf 30239321546759) (lf 9298275989428408090648) (lf 30239321546759) (lf 30239321546759)) (node (lf 62128917192721) (lf 8855401042256591503444) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 6789068426640514777096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1140973575) (lf 13087473688) (lf 8560280149878373056580) (lf 1140973575)) (node (lf 16308920467) (lf 12214255656) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 990868890211549196) (lf 5839052823) (lf 5839052823)) (node (lf 8255266907) (lf 1044909888126124040) (lf 8255266907) (lf 8255266907))) (node (node (lf 117108257235091) (lf 7084369458605781860368) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026781) (lf 136351119769646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 12819333180) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 963853888912687128) (lf 51129237020685) (lf 51129237020685)) (node (lf 15503843527) (lf 12885688384) (lf 15503843527) (lf 15503843527)) (node (lf 8255283307) (lf 1062972120223285308) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 114361155321906) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 8707709980683172020280) (lf 11208417415)) (node (lf 57728185999369) (lf 7822203199355556839452) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 1117012562409160794) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 8707628889501600137224) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 12885450816) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 954868679756480552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 1004410478975811604) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366109) (lf 114358605185036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 864791190456238134) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 14764728412) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 8707908119275567382548) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 7822239225953552613400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638077577) (lf 1080969471202164800) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 122608700784708) (lf 1941613) (lf 1941613)) (node (lf 3244349) (lf 107764756545596) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10268844169) (lf 3309933) (lf 7305793462074738245692) (lf 10268844169)) (node (lf 1053944579064422538) (lf 864776896805077020) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820755) (lf 9127583752) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 7231925392399170682888) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674566190327676371080) (lf 1080981571400237142) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 1117005965339246632) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 12819152934) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060608667254972) (lf 8707709956493916209164) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 88520954912905) (lf 9150539902853831098384) (lf 88520954912905) (lf 88520954912905)) (node (lf 96718788228421268288241696) (lf 1116992771199860790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 1004411580500721714) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 97867943788586) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 864774697781821464) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 131955623329876) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960527) (lf 1044946171204460618) (lf 7449960527) (lf 7449960527)) (node (lf 3293509) (lf 114362497499206) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 14764900444) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 9150539907251877609496) (lf 10805813401) (lf 10805813401)) (node (lf 131405666967695) (lf 8855392031758801862734) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242088) (lf 129755190820972) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 3375485) (lf 8707854098070271393852) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 9150548916650155622428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 1004400582834143244) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 8707745983091911983112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 702640713149677584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780440) (lf 9150422825756193669166) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725718556701) (lf 1004410480452206634) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 107762072190996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 8043483061248158040088) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 963872581281824826) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 945857083193573432) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227943) (lf 891806192492920874) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 8117504239017405317170) (lf 2617319431)) (node (lf 100617059360903) (lf 10469310492) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 9150566961834990714964) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 8117233999950018412552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301723143) (lf 107212585041944) (lf 1062957271984472132) (lf 5301723143)) (node (lf 1515699) (lf 1080963973643681832) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951430) (lf 122604942688268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 6567707499954620760076) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345173) (lf 7084387473004291375120) (lf 10537345173) (lf 10537345173)) (node (lf 1423205656064114716) (lf 954858784957300782) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778331) (lf 14966882372) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 7231970434992514236436) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 1134990677302902808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503777927) (lf 7896134310629814681664) (lf 15503777927) (lf 15503777927)) (node (lf 8255266891) (lf 909834883244310596) (lf 8255266891) (lf 8255266891)) (node (lf 3309875) (lf 129754318340146) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3228003) (lf 882806689819557944) (lf 1122313)) (node (lf 1333122668064743432) (lf 7822239228152575868956) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120410819158163) (lf 1135039055815114848) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 103363220307976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389073414974177288) (lf 1116999922857476160) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957911) (lf 1116998268757737512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054145634328) (lf 1004413777510744084) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672658419772) (lf 129751768203276) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 9664462864) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 113261912113206) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 15839256684) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 103365233573926) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 9150404799263056248856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127556637982856) (lf 9298239982621621616704) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639378441600868458) (lf 945864779774967878) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3350935) (lf 115461338054716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3441009) (lf 8707746011679214305340) (lf 1812045835)) (node (lf 12684976269) (lf 113260167282716) (lf 12684976269) (lf 12684976269)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 8117369107938839773192) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155217544) (lf 136352529055840) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953443865) (lf 1117009263874179112) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 882796792805621798) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8707854071681992327180) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 9150548910053085855760) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869299194305118368) (lf 7600923351756606799930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 945853784658690098) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 114360618450986) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 113259898847256) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 14362083414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1004418179583852624) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 129755660517446) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 7674674294856513683506) (lf 1204363)) (node (lf 12953329817) (lf 981868288093667352) (lf 12953329817) (lf 12953329817)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991568) (lf 6567671468958578475016) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1206980094371930122) (lf 3383707) (lf 1062952873937961020) (lf 1206980094371930122)) (node (lf 11289668611578869858322) (lf 1134992876326617116) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 120960574963860) (lf 882810539720867852) (lf 120960574963860) (lf 120960574963860)) (node (lf 136905708339384) (lf 7748542312855034740744) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10182728842672787832836) (lf 819734300642836496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 9150449847353957941294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 1004423674591936554) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 115458653700116) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 9297861658262689251352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1080966172667281466) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 1062972119954849848) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506473) (lf 8707854088174666743850) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 8560280139982768406578) (lf 4764917767)) (node (lf 100067236438150) (lf 981870486713860124) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 981902372954128470) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 6567788562548890320904) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 327715) (lf 990906275016179792) (lf 11745239183)) (node (lf 1548473) (lf 12482723880) (lf 1548473) (lf 1548473)) (node (lf 9076798001593970114710) (lf 12819005460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 8559955859918876213260) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848893111279762) (lf 837748701971038224) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107357) (lf 1080959575597514798) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 14966931530) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 7895990173451506008088) (lf 88521223348365) (lf 88521223348365)) (node (lf 15637995717) (lf 954868680561950784) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 108863999754296) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 8560226100085774745656) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 7822257242551085383708) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 122608834625599) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 114358336749576) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79724190736521) (lf 16644595832) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 14362001448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 8560090967907697573900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 7822347307946563190800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 136351656640566) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 950367) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 127554489745446) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 7896044216647034552344) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 119860592590926) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1044943972181205062) (lf 16175177963) (lf 16175177963)) (node (lf 3473729) (lf 12617416764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033517067) (lf 3539313) (lf 7748524327043827548220) (lf 5033517067)) (node (lf 1941645) (lf 10469769244) (lf 1941645) (lf 1941645)) (node (lf 6241820741) (lf 909801897895477256) (lf 6241820741) (lf 6241820741)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 6715299469142098378768) (lf 3422724115) (lf 3422724115)) (node (lf 11511308769138242404376) (lf 1135024762163740712) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9224371956933029609626) (lf 1004417077253636134) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 6567806583544469602324) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 9150666003643397701648) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 122607492825138) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 11409457194) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 10201333784) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 14630518874) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 1062972121565462608) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 13556940874) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 13959594064) (lf 90117)) (node (lf 6509830173) (lf 7896134288639582126104) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 16643981408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 1062964968028889170) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3309941) (lf 7748569363040101335100) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 9150512887853136592924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433429) (lf 1062924286098661384) (lf 7852433429) (lf 7852433429)) (node (lf 8121131113) (lf 7231970428395444469768) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013707411) (lf 684626314640162832) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 138546787385384) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555816989) (lf 122606687518758) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 7748398204264028389396) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 6715317487938654404632) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 12483035194) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 891817741928415288) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 7231970447087142141994) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 8560136024794692288562) (lf 1409359877)) (node (lf 417827) (lf 1134990677303361560) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 9298239990318203011150) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 8707493781512778776584) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537279629) (lf 878307490654584856) (lf 8707800059272789360708) (lf 10537279629)) (node (lf 16308953267) (lf 11677319208) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 1004417075508805644) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 8707854069482969071624) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187332) (lf 79171279978512) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150619963546) (lf 119858445107246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510666338460) (lf 12819300408) (lf 121510666338460) (lf 121510666338460)) (node (lf 8657969249) (lf 7231925398996240449556) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477269) (lf 10200875032) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504384708614) (lf 116561118134336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355549880550) (lf 936852082962071612) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326251) (lf 103366038880306) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 7674692312553558081592) (lf 13355786375)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 9150666042126304673878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 7305676339897124077576) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 136352529055784) (lf 1062977063193772136) (lf 13892706439)) (node (lf 1499191) (lf 1135009369000722472) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 1004403881905946644) (lf 6510272537) (lf 6510272537)) (node (lf 68727732084845) (lf 103363488743436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 864770299735310352) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 105565330604086) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 14093639762) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 882786898610257940) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 6863008534118911098904) (lf 121508719730837) (lf 121508719730837)) (node (lf 15638077637) (lf 8855401031261475225664) (lf 15638077637) (lf 15638077637)) (node (lf 16846250155) (lf 1062957271447494724) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 127555697705016) (lf 3506491) (lf 3506491)))) (node (node (node (lf 84122371432583) (lf 3195245) (lf 990893080876646456) (lf 84122371432583)) (node (lf 12550758539) (lf 105563585773596) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 1004384089891045384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 9127755784) (lf 8121147479) (lf 8121147479))) (node (node (lf 114909770817677) (lf 1080980471888609364) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 16912449576) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1062972117538930708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 7748479264659274694668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3825410057) (lf 8043735258429244735504) (lf 3825410057) (lf 3825410057)) (node (lf 1564847) (lf 8855401025763917086774) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 882803389875388466) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8707745999584586399782) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 7600923333064909127704) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 945866978798223434) (lf 7584211051) (lf 7584211051)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 14093811794) (lf 155655)) (node (lf 4362346513) (lf 8043735262827291246616) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300559) (lf 138555109113976) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084186193) (lf 1062972122370768988) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13624500363) (lf 3539321) (lf 936852084371357756) (lf 13624500363)) (node (lf 855780147877691534) (lf 9298113862040845713436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 7453367386077380771848) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 85771570872336) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 7084387489496965791790) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 860288695306485802) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 97866467393556) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 7600761203478323494936) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 936849883938816056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 8560136020396645777450) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8707746006181656166450) (lf 4630683653)) (node (lf 56628540153895) (lf 819740897712603164) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271053890756686) (lf 9150548947436481200212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 6936642379230459625480) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154255887) (lf 954846689523687448) (lf 990899677946413124) (lf 3154255887)) (node (lf 133602945163411) (lf 927841584031383592) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426780905495) (lf 1044912086343999500) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 1062924286635638792) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 100065222246416) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297895580) (lf 14966816828) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050865) (lf 7748461254658811691028) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 83569326489624) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 122608163913788) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 115460666966066) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 846777892800528440) (lf 13355901063)) (node (lf 1333096278779019272) (lf 9150368772665060474908) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605092925651) (lf 1135026961187078234) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 765686711228645384) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 13087801408) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 963875879145439272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868889) (lf 891794096455729172) (lf 8120868889) (lf 8120868889)) (node (lf 68727329366077) (lf 115458116829196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472861) (lf 8855301946572114755638) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 14967079004) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1062930883705405460) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 7896026202248525037592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127557309087940) (lf 1116998268757999680) (lf 127557309087940) (lf 127557309087940)) (node (lf 68727060930661) (lf 909835982755938374) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 108864268189756) (lf 3277117) (lf 3277117)))) (node (node (node (lf 83572548509830) (lf 3342701) (lf 7674728343549600366652) (lf 83572548509830)) (node (lf 1548459) (lf 8855301932278463594524) (lf 1548459) (lf 1548459)) (node (lf 5704933445) (lf 1004400582565707784) (lf 5704933445) (lf 5704933445)) (node (lf 16712130803) (lf 7305712368694143107080) (lf 16712130803) (lf 16712130803))) (node (node (lf 936828446616682632) (lf 1117010368419266646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 963886874261880872) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 14966636582) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8707745985290935238668) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349909) (lf 9298113855443775946768) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806492703664705601568) (lf 9150666024534118629430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1004413779524010034) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 101166478721066) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 8855301930079440338968) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 136353669906516) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 115462009143366) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 129757942218856) (lf 1138823)) (node (lf 10805813393) (lf 963853889584152600) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 9150539936938691559502) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 129757338304620) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559941) (lf 3391869) (lf 990895279899902012) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 9298140883638609985564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 1004403881369075724) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477928) (lf 882780301540491272) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1220629) (lf 8855139796094808195088) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 105564793733166) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 1004411579963850794) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 108861583835156) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 702645111196188696) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 9150548933142830039098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 1004418177973239864) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 8117504234619358806058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8560226096787239862322) (lf 4764803079)) (node (lf 127005875364007) (lf 927827290380107804) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 1080980466318442580) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597586640) (lf 8707529810309797806088) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301985295) (lf 1116999920173121560) (lf 8117504252211544850506) (lf 5301985295)) (node (lf 12416606357) (lf 1116992771199516712) (lf 12416606357) (lf 12416606357)) (node (lf 999917328870719638) (lf 1004393986301149204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 7231790286609372577804) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525703317) (lf 102264245534736) (lf 117108525703317) (lf 117108525703317)) (node (lf 1423205656265465884) (lf 9150539919346505515054) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 7674692292762348781588) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 6715398552731947221016) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 9150512907644345892928) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 11946328114) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666164743) (lf 3260771) (lf 7674755362948341383224) (lf 22541666164743)) (node (lf 1400875) (lf 819740900531290140) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 1135043453861691488) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867109) (lf 107761266884616) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512728588) (lf 14228676692) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 1135012667535654952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248285167640) (lf 936830092729516052) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852675792889672658288700) (lf 9396191244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 131951059927056) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 116560447045686) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 15838576735) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 107763280150566) (lf 3260681) (lf 3260681))) (node (node (lf 270351) (lf 9297978751853001097240) (lf 270351) (lf 270351)) (node (lf 127557309087880) (lf 9298276011418640646208) (lf 127557309087880) (lf 127557309087880)) (node (lf 1639378441399517284) (lf 1004418178912763974) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375425) (lf 120958896275516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 882808888842813500) (lf 2885787659)) (node (lf 15906201741) (lf 116558702215196) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158341) (lf 1004410478170505224) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 8560090965708674318344) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 1135043453861691459) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 1135023662652096552) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1004410480183771174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 91269397528596) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720660063086346376) (lf 9298122862643030704144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231151800) (lf 7822284280641524072506) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1004418177570586674) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 120957688315946) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 116558433779736) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 131955757547606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 990906273606893648) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 13288505414) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3293523) (lf 7231970451485188653106) (lf 1597579)) (node (lf 12953329809) (lf 9150566928849641881624) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 981897974907617358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 6936606350433440595976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 7453376426261984362564) (lf 1206980094170578948)) (node (lf 11289920813158002606098) (lf 9150666010240467468316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112082825364) (lf 882782499154460684) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153058410315186360) (lf 909801899304763400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980732527781374738436) (lf 864770297587630096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 9298023799943902789678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 1062972119015325738) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067521) (lf 120956211920916) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 783709901133512728) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 1135009369001033786) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 105015709433912) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 990885384295252010) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3293533) (lf 8707854092572713254962) (lf 4765048839)) (node (lf 126456052433063) (lf 85768349745180) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033618231379) (lf 9150566962934502342742) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 747672312719130632) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 548904) (lf 1044949470544724048) (lf 13892722831)) (node (lf 12685090965) (lf 954865381221548072) (lf 12685090965) (lf 12685090965)) (node (lf 6510272597) (lf 14966489108) (lf 6510272597) (lf 6510272597)) (node (lf 16846250171) (lf 8707529812508821061644) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 9150422809263519252496) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 1116988373153349678) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 13960208464) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 7748515297854340235284) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 783709904489005080) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277897) (lf 8855392024062220468288) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 990899676537126980) (lf 15906726059) (lf 15906726059)) (node (lf 3309881) (lf 111063023042616) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 936849885348102200) (lf 9740061023700435124228)) (node (lf 10994736881380117200906) (lf 837755299040804892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 122609640030271) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681428) (lf 115457848393736) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697059469) (lf 954876383787122766) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 14630469672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 990873288258060308) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224653533) (lf 8707664920497642422284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 7896134284241535614992) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 138550679928886) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1826932) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 11141021734) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 8855274908481676066840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 13825212494) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 1062958370959122502) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 111063828348996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 3178869) (lf 8117459208518689669180) (lf 9597722763)) (node (lf 15906349197) (lf 131951865233436) (lf 15906349197) (lf 15906349197)) (node (lf 7852499029) (lf 945830694914506760) (lf 7852499029) (lf 7852499029)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 7084234350616960499728) (lf 5570207763) (lf 5570207763)) (node (lf 11511308769138242289688) (lf 119853210615848) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9224371956382669815962) (lf 1004418176765280294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 7231889370199221420052) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635262088) (lf 9298239956233342550032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 860290895269298232) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8560090984400371990570) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 131956025983066) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 122609506091088) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 115462680232016) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 120960372670546) (lf 155653)) (node (lf 2214797329) (lf 927825092565123096) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644899552838074382) (lf 16912449632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 1062972121699680338) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 3342709) (lf 8117504244514963456060) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 954848889352650780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 122604674252808) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 7748479262460251439112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 9150269686876188377104) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1117024657037197352) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 12819185706) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 8117333085738890510356) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 6862891440528599253016) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 891813887665029176) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 7305757423382114566186) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 8707709977384637136946) (lf 4630585349)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 8043744303011894837332) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347153) (lf 630578722407284744) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85771571798154) (lf 10200834072) (lf 8117513256112264724548) (lf 85771571798154)) (node (lf 12550824083) (lf 1116988373152940072) (lf 12550824083) (lf 12550824083)) (node (lf 5839151127) (lf 945832893937762316) (lf 5839151127) (lf 5839151127)) (node (lf 8255332443) (lf 990866692597579784) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657363) (lf 1116971880478474256) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 11677728814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 14966784056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 8707664924895688933396) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537319477261) (lf 927825091356852248) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768159698950) (lf 117660629778496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1004418178241675324) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 107764085456946) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 8117414170323392626744) (lf 11208351879)) (node (lf 57728185999399) (lf 95667980976156) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 9298239994716249522262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 7748398197666958622728) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 963877534855512118) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 12885426216) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 1004406080929234964) (lf 8120885273) (lf 8120885273)) (node (lf 68727732019293) (lf 107761535320076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838921751) (lf 9150449830861283524624) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 7822284278442500816950) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 14966997074) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 7084369463003828371480) (lf 121508719730829) (lf 121508719730829)) (node (lf 14027366537) (lf 9150548936441364922432) (lf 14027366537) (lf 14027366537)) (node (lf 15772246187) (lf 1062972120760156228) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 129754720993336) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 8707908139066776682552) (lf 9731907719)) (node (lf 15772115115) (lf 7600923335263932383260) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 6789203534629336137736) (lf 8121147447) (lf 8121147447))) (node (node (lf 114909770817673) (lf 1117009268907638868) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558569) (lf 954876376337989672) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 122605479559188) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 8117414146134136815628) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 954842292282884112) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1004410480989077554) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 882796794214907942) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 7822284261949826400280) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 119860995244116) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1004418179181199434) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 129755526299716) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286727) (lf 3211601) (lf 127558113624156) (lf 286727)) (node (lf 6509830161) (lf 954846690329395224) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 7896161339924160348238) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084153425) (lf 122610311397468) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 8560235109484052758588) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 963856088607408156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 12818939916) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 7748515291257270468616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 7822122127965194256400) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 102266258800686) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 1004406082405629994) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 101165002326036) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 7822122132363240767512) (lf 14698127515) (lf 14698127515)) (node (lf 1459221260487139394) (lf 9150539925943575281722) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129454227497) (lf 1004417078461595704) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522847) (lf 8707746001783609655338) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7748524321546269409330) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 837755296490520604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513262256791076880) (lf 9298122900026426048596) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1085498367919587536) (lf 7231790284410349322248) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5301739535) (lf 954870333587488792) (lf 8707908145663846449220) (lf 5301739535)) (node (lf 1089973376620322962) (lf 954863182198259752) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164807) (lf 1062926485121916940) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 6272559594774731063308) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 7822239221555506102288) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 9150512897748741242926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 13154902084) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 8117396136133673811988) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 1080947480969150488) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503909063) (lf 136352327729216) (lf 15503909063) (lf 15503909063)) (node (lf 7315742763) (lf 891820484734795844) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 120958225186866) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 7748515317645549535288) (lf 13356032135)) (node (lf 1333122668064743462) (lf 7084369465202851627036) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 118211795902611) (lf 9150666044325327929434) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 97865662087176) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 1080969471201902627) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 105559559241768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 1004411578487455764) (lf 8120967193) (lf 8120967193)) (node (lf 68727329235005) (lf 120955675049996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429659287) (lf 117657408552976) (lf 14429659287) (lf 14429659287)) (node (lf 1548445) (lf 9150449851752004452406) (lf 1548445) (lf 1548445)) (node (lf 942115) (lf 15570821224) (lf 942115) (lf 942115)) (node (lf 3178761) (lf 97867675353126) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 819738701508034584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114362498449544) (lf 1135012667535917120) (lf 114362498449544) (lf 114362498449544)) (node (lf 13429788193594314408036) (lf 1004413780866187334) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309885) (lf 111063291478076) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1138699) (lf 3285391) (lf 8117450201319434911804) (lf 1138699)) (node (lf 1400973) (lf 9150449837458353291292) (lf 1400973) (lf 1400973)) (node (lf 7852433491) (lf 860288693024784392) (lf 7852433491) (lf 7852433491)) (node (lf 16712130791) (lf 7674647250169005228040) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233932) (lf 1117012567442522202) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136297) (lf 116554675683368) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 1004400584578973734) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056879) (lf 8707754992490189996044) (lf 1056879) (lf 1056879))) (node (node (lf 101715094446217) (lf 963849491537641488) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 9298276005921082507318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 1004417078058942514) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 103365502009386) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 9150449835259330035736) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 138552693194836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 122609103437898) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 120959567364166) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 15570206824) (lf 1204359)) (node (lf 12953329821) (lf 8855401009271242670104) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 963883576398102606) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 5460866824533992112136) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 8707908141265799938108) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1080949679992864796) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 846753702135431180) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153058410315186360) (lf 8707754990291166740488) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944596496403) (lf 9150287701274697891856) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064487979) (lf 7896071250339426730030) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726983196) (lf 1004417077522071594) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067577) (lf 111060607123476) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 8855139800492854706200) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 9150566947541339553850) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 1044940129259290680) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375401) (lf 8707809052178392956970) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 8560235103986494619698) (lf 2617368583)) (node (lf 127005338427527) (lf 954848888546983964) (lf 127005338427527) (lf 127005338427527)) (node (lf 16174948497) (lf 1117009263874277460) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 666607519426314248) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 8117513262709334491216) (lf 9731956875)) (node (lf 1548467) (lf 1135007169977434152) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 860280997248581652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 7305577262904345001996) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295441557) (lf 7822257235954015617040) (lf 14295441557) (lf 14295441557)) (node (lf 12953559227) (lf 963865984212058158) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 14966898758) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 8707709960891962720276) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506572230805) (lf 7084333434206809341976) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9298086860234290741312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 936856481008582724) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 103366441533496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666164741) (lf 3309923) (lf 8117477220718175928376) (lf 22541666164741)) (node (lf 32438747488267) (lf 9150404801462079504412) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 9298276037806919712880) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728584) (lf 14362894422) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669479) (lf 13825065000) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956256280) (lf 1004417076045676564) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 114852675792889672121417788) (lf 7748434228663000907788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 136349106503696) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 12214599734) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 15839518828) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 7084387477402337886232) (lf 778273) (lf 778273)) (node (lf 127557309071496) (lf 116562057658446) (lf 127557309071496) (lf 127557309071496)) (node (lf 1639378441600868452) (lf 990900776048754758) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3408193) (lf 127555966140476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 7453376421863937851452) (lf 5033271307)) (node (lf 1548429) (lf 117658213859356) (lf 1548429) (lf 1548429)) (node (lf 46734814781461) (lf 891787499385962504) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 8707664918298619166728) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 117654187327528) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 1004411579695415334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 8707610881700160389140) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 1116971880478933008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9445602264933595545760) (lf 864793389479493690) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 1004423675128807474) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 127554758180906) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 117657945423896) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 136353804124246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1004423677142073424) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 114362765934666) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3342675) (lf 7674692309255023198258) (lf 1597587)) (node (lf 864779649611399312) (lf 9298140881439586730008) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8781650092566125265038) (lf 1117005965339394126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 7231754255613330292744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 8707755023276515573828) (lf 1206980094371930116)) (node (lf 11289920815357025861650) (lf 9298239962830412316700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 1004410478438940684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200363192) (lf 936823497069035528) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10182981046451145187346) (lf 9664004112) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 122606955954218) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 127553281785876) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 819738698689347608) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 9298239979323086733370) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 122607895478328) (lf 16175145191) (lf 16175145191)) (node (lf 3244331) (lf 1044928579823796266) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8707908135768241799218) (lf 9597689991)) (node (lf 126455515504774) (lf 1080949679992406044) (lf 126455515504774) (lf 126455515504774)) (node (lf 63228026216531) (lf 1080981565830070358) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 93467615510536) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 113254932480035) (lf 990907374527807570) (lf 11745222795)) (node (lf 1515669) (lf 102261024309288) (lf 1515669) (lf 1515669)) (node (lf 8120885333) (lf 1004400583371014164) (lf 8120885333) (lf 8120885333)) (node (lf 16846119099) (lf 666609718449569804) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 9297996761853464100880) (lf 1677910035) (lf 1677910035)) (node (lf 16980091067) (lf 7084387493895012302902) (lf 16980091067) (lf 16980091067)) (node (lf 6510321745) (lf 13959422032) (lf 6510321745) (lf 6510321745)) (node (lf 3219847) (lf 8117450179329202356244) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 8855220865286147522584) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638077639) (lf 9150539929242110165056) (lf 15638077639) (lf 15638077639)) (node (lf 16040943819) (lf 1004423676336767044) (lf 16040943819) (lf 16040943819)) (node (lf 3326265) (lf 114361557975096) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 8117513249515194957880) (lf 9740061028098481635332)) (node (lf 12550791339) (lf 8855274910680699322396) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056162730178) (lf 14966227007) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 120955406614536) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114908697059465) (lf 963883583041880142) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 786472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 1004423673115541524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 7231970430594467725324) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31337759285257) (lf 9150512881256066826256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 9150512902146787754038) (lf 1581247) (lf 1581247)) (node (lf 133056612319426) (lf 860288695843356722) (lf 133056612319426) (lf 133056612319426)) (node (lf 3244301) (lf 7231970444888118886438) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 9150422813661565763608) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 131955220676686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 1062972120894373958) (lf 16980517101) (lf 16980517101)) (node (lf 3522881) (lf 114362363281476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 3195253) (lf 8560181066288524214332) (lf 10403029131)) (node (lf 129754989936780) (lf 136349911810076) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820693) (lf 990866691188293640) (lf 6241820693) (lf 6241820693)) (node (lf 9150697582724241866934) (lf 7453313342881852227592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 83572547584016) (lf 5570453523) (lf 5570453523)) (node (lf 12953526455) (lf 1135026961187029032) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 7305676346494193844244) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 9298275985030361579536) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 113262180548666) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8707664936990316838954) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 136349643374616) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 136354072559706) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 990907373118521426) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 120960238452816) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 127557442535506) (lf 286725)) (node (lf 4362346521) (lf 9150512885654113337368) (lf 4362346521) (lf 4362346521)) (node (lf 114912858300615) (lf 136355548954736) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926084186217) (lf 122609640308818) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3252619) (lf 8560226102284798001212) (lf 11476885643)) (node (lf 96218744414351) (lf 8855392004271011168284) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131065) (lf 8117414143935113560072) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 6862891436130552741904) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 1135043453861691432) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398294557) (lf 14966669354) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8560054943508725055508) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 7084252369413516525592) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1004411580903374904) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7748479281151949111338) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 7674728338052042227762) (lf 1409392645)) (node (lf 30239724216359) (lf 9298239960631389061144) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434513) (lf 963886874932985940) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 81372987424776) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 10201096216) (lf 945863681672626244) (lf 1171471)) (node (lf 16308986035) (lf 864791188308672552) (lf 16308986035) (lf 16308986035)) (node (lf 7986667591) (lf 1004418175020449804) (lf 7986667591) (lf 7986667591)) (node (lf 8255332411) (lf 8707908112678497615880) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876947) (lf 95667175669776) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 12616982588) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 6936804515414115024916) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 954846689523728408) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430101703) (lf 119859653066816) (lf 14430101703) (lf 14430101703)) (node (lf 7449976939) (lf 1004423675799896124) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 111062620389426) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8560136028093227171896) (lf 13355835527)) (node (lf 57727112241161) (lf 7600842270470639566876) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 9298276023513268551766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 8117333079141820743688) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 927847081589604392) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 882786897200971796) (lf 8120967253) (lf 8120967253)) (node (lf 70926889558125) (lf 111060070252556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893331) (lf 9298023783451228373008) (lf 10268893331) (lf 10268893331)) (node (lf 12953559197) (lf 7896071254737473241142) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 14765514844) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 100065759117336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15637979273) (lf 981890278326222912) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 107764958265412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178813) (lf 12348981304) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10268778631) (lf 3260781) (lf 1062950674914705464) (lf 10268778631)) (node (lf 15771984011) (lf 7822284264148849655836) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 12818907144) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 6936777487219280986120) (lf 7986896951) (lf 7986896951))) (node (node (lf 720655664502898824) (lf 117660831187030) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 963883575726948392) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 1004396186532397094) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548160517701820) (lf 8560136003903971360780) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 101715094462601) (lf 8855391997673941401616) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568160) (lf 1080963973644025910) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 891810589130145842) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 7674737338654227218470) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 7896071238244798824472) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 14227865684) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 13154287684) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 129757136912476) (lf 155659)) (node (lf 6510092321) (lf 8855392002071987912728) (lf 6510092321) (lf 6510092321)) (node (lf 114912858267791) (lf 954876377143345230) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 1062977062656868447) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155085) (lf 3219847) (lf 8560280145480326545468) (lf 1155085)) (node (lf 1071961176664260750) (lf 8855401011470265925660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 14966423564) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 8117450172732132589576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 7895909104260166680592) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184537) (lf 7600896323561772761134) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057693) (lf 882798991828877354) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 103364025614356) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 7895909108658213191704) (lf 12550627475) (lf 12550627475)) (node (lf 1459212463387459588) (lf 9298113878533520130106) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 945860937456959544) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8707755008982864412714) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 7748569357542543196210) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 864776894657396764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271052884099088) (lf 981901273442500692) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837136) (lf 7748299118475156291592) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301723147) (lf 963877532842246168) (lf 1044942873474957380) (lf 5301723147)) (node (lf 12685090995) (lf 100062001020968) (lf 12685090995) (lf 12685090995)) (node (lf 118211661586583) (lf 105012756643852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 81373255860236) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 9150404794865009737744) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311901) (lf 9298086850338686091310) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 13154115652) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 828743703081713684) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 1116976278524985368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430036103) (lf 138551351017536) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 1004411581708681284) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 127555295051826) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 8117450199120411656248) (lf 7305658333200028598407)) (node (lf 10920940896786378440712) (lf 100066027552796) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361361107) (lf 1117024657037197408) (lf 133605361361107) (lf 133605361361107)) (node (lf 1126035163082014898) (lf 101164197019656) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 82209907356971112272592904) (lf 1080969471201927232) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 1080969471201902632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956272724) (lf 909808494965243924) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68726792364093) (lf 127552744914956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 119856431841296) (lf 12282159251) (lf 12282159251)) (node (lf 2072765) (lf 9298023804341949300790) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 15571083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 8855256894083166552088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044949476048404616) (lf 9150666030031676768320) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1639371844329750628) (lf 1004417079401119814) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326269) (lf 114361826410556) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 8560172059089269456956) (lf 1006739467)) (node (lf 1941675) (lf 9298023790048298139676) (lf 1941675) (lf 1941675)) (node (lf 5704933397) (lf 828737104602660872) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 7748434226463977652232) (lf 16712130775) (lf 16712130775))) (node (node (lf 936836693155233928) (lf 131954482479200) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136281) (lf 1080980466318344232) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 1004403883113906214) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 8707809035685718540300) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349897) (lf 8855401004873196158992) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197695649) (lf 105565599039546) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274567) (lf 945853783786119218) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 107763548586026) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 9298023787849274884120) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 119861129461846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 945870277333106768) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 127556637229126) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 15838642284) (lf 1597575)) (node (lf 10805780625) (lf 9150548914451132366872) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297862) (lf 8855401038958056620110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 76974940848136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1206973497100812292) (lf 3359103) (lf 1044938475428446268) (lf 1206973497100812292)) (node (lf 63225878437907) (lf 1116978477548699676) (lf 63225878437907) (lf 63225878437907)) (node (lf 990909030104334484) (lf 1004406080392364044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477880) (lf 891787500795248648) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 46731190542357) (lf 9297861653864642740240) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 864786792409727022) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839492374438441811996) (lf 1004418177033715754) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067569) (lf 114359142055956) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 9150287705672744402968) (lf 14698373275) (lf 14698373275)) (node (lf 14228693186) (lf 9298140900131284402234) (lf 14228693186) (lf 14228693186)) (node (lf 13282196226605860044840) (lf 1062950674377728056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424553) (lf 945849388021465130) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 8707809056576439468082) (lf 4764852231)) (node (lf 127005875298439) (lf 963856087935942684) (lf 127005875298439) (lf 127005875298439)) (node (lf 131955422773392) (lf 9298276022413756923988) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986913395) (lf 91268592222216) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 107215269134376) (lf 8560280156475442823248) (lf 9731956871)) (node (lf 1466517) (lf 864793387331960872) (lf 1466517) (lf 1466517)) (node (lf 1108007568553853078) (lf 1004396185324437524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 7453151215494289850380) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295474325) (lf 7896044212248988041232) (lf 14295474325) (lf 14295474325)) (node (lf 1548475) (lf 9150548926545760272430) (lf 1548475) (lf 1548475)) (node (lf 1827035) (lf 13557555274) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 846758101591228436) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 95667712540696) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027382981) (lf 7896161332227578953792) (lf 14027382981) (lf 14027382981)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 107764488110136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 7748569360841078079544) (lf 22541666230281)) (node (lf 10994736881380318601250) (lf 102265050841116) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 122606687084582) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 111059801817096) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035389081661512712200) (lf 1597536) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 14227767336) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8117369110137863028748) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429905047) (lf 138548129792016) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 131953610063926) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1564788) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 114360350015526) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 102264782405656) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1004423676470984774) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 129754989428796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885804043) (lf 3506545) (lf 7674737350748855124028) (lf 2885804043)) (node (lf 1941693) (lf 119857237147676) (lf 1941693) (lf 1941693)) (node (lf 64327135158293) (lf 1004411577682149384) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 801715508247674888) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 684626310882066448) (lf 1812111379) (lf 1812111379)) (node (lf 66524279021593) (lf 1117010363385823272) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 1004413778718703654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 93468420816916) (lf 2105591) (lf 2105591))) (node (node (lf 828746454143238280) (lf 1134986279256850448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151776) (lf 8855301948771138011194) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 1062972119552196658) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 129753781469226) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 119856968712216) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 138552827412566) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1062963868517261392) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 127556905664586) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 106662426919046) (lf 3178841) (lf 7748479285549995622450) (lf 106662426919046)) (node (lf 319523) (lf 1080947480969609240) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 1135020364117311566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731940491) (lf 954870333050617872) (lf 891820486144081988) (lf 9731940491)) (node (lf 12550856883) (lf 9298275991627431346204) (lf 12550856883) (lf 12550856883)) (node (lf 120960574849172) (lf 891789698409218060) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056315) (lf 8707809033486695284744) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 954842291477217296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 116559910174766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 12819251250) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 129752305074196) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 837753097467265048) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 9298276008120105762874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 882808887433527356) (lf 16712016103) (lf 16712016103)) (node (lf 3260715) (lf 1062942978333311018) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1062947376379822130) (lf 10134560903)) (node (lf 126456052375686) (lf 1116978477548240924) (lf 126456052375686) (lf 126456052375686)) (node (lf 50033618214931) (lf 1117010363385905238) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 6789167505832317108232) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 117660831105064) (lf 8707908158857985982556) (lf 13892706443)) (node (lf 1548437) (lf 1080966172666970152) (lf 1548437) (lf 1548437)) (node (lf 5839167513) (lf 860288693830090772) (lf 5839167513) (lf 5839167513)) (node (lf 9298289549712696230074) (lf 93467883945996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 105562780467216) (lf 1677910023) (lf 1677910023)) (node (lf 139100906021021) (lf 102266795671606) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 14966980688) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 8560172037099036901396) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 9150368770466037219352) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027382921) (lf 9298113881832055013440) (lf 14027382921) (lf 14027382921)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 115461069619256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061028098951421958) (lf 3309929) (lf 945857084602859576) (lf 9740061028098951421958)) (node (lf 11745452171) (lf 9150422815860589019164) (lf 11745452171) (lf 11745452171)) (node (lf 8043744303020015894674) (lf 630578720997998600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 127552476479496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520417976457) (lf 963886881576763476) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 16107044904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 1044916484390510612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606910172) (lf 7305757406889440149516) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1677893641) (lf 9298086833846011674640) (lf 1677893641) (lf 1677893641)) (node (lf 1564859) (lf 8855392018564662329398) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1004403883919212594) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 7305757421183091310630) (lf 3260685) (lf 3260685))) (node (node (lf 1319063) (lf 9297996766251510611992) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 136353267253326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554573168874) (lf 122608835002438) (lf 138554573168874) (lf 138554573168874)) (node (lf 3547567) (lf 115461874925636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476770955) (lf 3228021) (lf 891816088097570876) (lf 11476770955)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 1004423672310235144) (lf 7852433477) (lf 7852433477)) (node (lf 2039929) (lf 7748461248061741924360) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 7822104113566684741648) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 131948912312360) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817045) (lf 1044926379995160614) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 7453250299084138692628) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 702645107438092312) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 116560715481146) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 882806688410271800) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 6936804527508742930474) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 138548666662936) (lf 2214830097) (lf 2214830097)) (node (lf 100948774286038799349235726) (lf 138553095848026) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855513644349823500462) (lf 1004423677276291154) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 127557308317776) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p36758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a474352158dee1bfc36f51f786f600ac08f8791072511863268460a3eb47dc8fa521387120e0c24d5211831202840e3520f8e561774370520d8a7219dc1d684b6a41714e433391ed0cee12da904cfe71e4211d48054461821e1182903caf11422015c4b448d186522772461c8c311a20bc44595205870e17142ae520394422c0402b8974a403155400b823e86430d7c19051ff83ba079c0b851fd808201aa8fdc46308ba054425b51f98b5a01cc2a7825910ae1e8e3e887a2a3ef47dc17882e7156547de56882eb169947d64e889af05ca27b28f9c10508c547c68f491eca3df005403551ed808208fa8f5c5370a7211728f4c5830afe1c428f3c25d063d0a6e111829a971b2a245c68329177947961c4810508c12e1e5d68a7d06522e1a8f1c5ad044244ca8f0c72d06e9477e1c48460a3bb176c2ae51db8ade00cc2ca805d23b3217c3aac83d0ea9475e2bd823aa3ab0d7410c834506e9440e05583590bce1c8c21491630c2e1e9688187a4a3a702ac142432386be0c8a8e8c35f0d660c8a8e7c213014603b2148c363052147361ae821506e1472e2b18594a3930a348e3c5fb0bee1572269c4a309a50e3e1bd838ea38b0884039825aa3870f541e8840d076947062b18392a37f393c0668ec0a37b3c340af8e4ea3771bfc37a869aa3732fec6048501180146de38b86d2a36b053425a474786fe16cc3a391aea36700a41ca51b183ba079c0b951af844201e412d43958ace0e528d6c5670b5a0dec11080730052096c3cd83948fd320f43f451ab83ba079c0bc4777907a1dda86ec2f70cb91e761bd81a9223e451c3c8c7eb0ef31f443bc47698aa2154c35f46678b0a43720bec429041a1c8c29785e706b602ac189883f108a226443a87850f4a225c3b4887323520a1406980d50c2a185c1298571006201cc01085ad0abe096c3d0879d107a221c3a288510f2200442a7822f0286199c0ed86f302fa1a7c19151a98bce0d6c0558282a34f02e407651a58696468e396837686d31c6c1b451a18a5e1c8c214853ea33f086c1bb46e9814602843748045003d46761bd85670721466e76282751f9146662b286cb0ba5465e31e848301f2047c14d919581e21dba8c9c6ad0e521c428c8c3850a7614e41da518f8d1e1a44388518d82be120c08f518b80f209623d5c63d090603e432f910d053903c644687aa81d703c40f080ea82f702ec074417782ee077c0bd5189826a127a8c3c10f08c90b2e1ac82caa30b00941c8805923071d3c3f151818976130c4f9515186aa45428bfc025072145f61c28047018a0ed28bdc01f21ca0aac16e517981020fba8bbc18d03120fba8bac429084625228b9c3550e46454c8b187d322e322643d2516f90821df644a877ca2db05340bc516b8e4614bc2f284030c2e1abe88188048d5b1abc356855ca2d302041f851678b820fb435a855c86f30d741bc51658bce185a8b1c5e7044e0a1220dc53b018a106a8b0c08107e5457e35a844f09ed457628e915b86a61b9a8acc0b901d5455e297820f22a214fc8aac7db108f2124423515386b20b948a8c20f06d907661ac82270bce0a140ec82cca29f0d7c35d85ed0e21453629b835f0d7a1c428a5c59f0d25452605c81d18436039a0e7c1cf03ba0742899c54f2266174a8a3c48b01f204828a2c2f105d62d0a8a1c57300760e8a8a0c21702f11d3e447874ea27f17cc317513d81c2029289dc43909291a7635987108d331a7437b8698a2731b242e951378042033404b51358e721f82899c861111a2132898c6c90912197a897c5ad0b9d1dd610881748e871f9c3a18775024144b61c8912b8ba644a63f28865910e2192891c6cb0cbd1e6e891879aa24f1d0c440865ea24b19ec0ab82dc8ff31fe4891c88d0fc144860b4816503f1447e2b4802b09160e5288ec47701f6048288dc67b02ae12d288cc86d0ee9445e0d4809ca22b17c431751118be60a42319c6b109ed17561c3911085a70b4c2e8c049047d150e2ea85430ba118b631686f90c65444e2d585d2a223171404583f0a21f3cdc15c8f2ea2131aec18f4007800e001488440ff820203fc0fc510d8f56223443d441b8bfa106a885c363051d432e29d85fd083d1ba60d981b9014207e407f90ca8dcf1b9c37a86e8a197029400f81b30372432a884c63d0535441e29d841a8feb20f43fa51058de6185c44b9103913221ba3f6c88d0ff11ce639c87eca1f3001c00290f8a2031fb44468858a1ff22343cd50fd8fde1fea87ac5ad21e91ef60a681f88e971d2c3de48198e86206287dc56f0741216e2ca873d8e7a216a87cc3150c7a0a723f7c73d0fdd43de3418594a1eb21842e9474787be1d1c3d050f38ba61fe4446886090033b0c13b8ed085170d8c14547478e8e20023c7c88d0f1d1ebe3d790f1910e1e72877c5710b2943b606b90eb908a43a643a8768a1cf05440aa801ea1cb054c0a7801ea1c714dc05d80b7003e114427b84f50b820fc2870c149028e007a1bbc35d06ed437e05580d4a1bb013411f48918f7e2264448436b86aa0daa86dc4c9098e12ec50b50d992d225942608960a1af077c0f381cca1ab27f460184c317e9434e0c4818d07e543460f081e90399433e37e86f504c60c8a866cfd70c123f52865c04903f1432686484c7097a30e2864cc49097630ea7a3c46b08f23d1a863c37b09020e3a862c20f06d1) (ReplayFast.packedGroup 6 0x4a5e1d3841d0c331c1c25b46138c321bb4309529584024a4e392836aa5231dac3ed528f8172442a946c72706d54a2e05c9270a5131c9c1b59155a2aa14fa943c14b02e94a160568400a50721cc30b52818d6213e293fc7dd10f149f639b87e0a4f711fc7db52798bca185a93bc53f24eb211c43b5273900a1d92938c5f3221549be2fe910aa4db17ac142526b8ef21e3290dc8050805482690d9208a4d3394c23f8e62a4cf03548e486168eff43a43bf526590321f9a931c6a109c149860f78178a4bf1b544368840a4bb468487580d4a4b71fa43c552598f461e3292bcfc51ed63edc8d68ec0a4ab08541bc51fb807a00fc0fc51f98af2168a8fac21906f143b621490ed2341479e0ed8854a3a7034c30a91c98eda21e28e0c01300d5465e2b49234a31b17c4314518b874e12da8c2c0ad01a945fe0159234a2f710d4316516b8be60a328b3c7c5109505f61af817ca1c702d48715157844247e28a9c38923f5452e1b0917aa25b0dec896514786c647223d5c2230f5544e61119196a2630dec8c251178046463287dc027222d437e2b29130a18f159489c50c586aa455a710c42322d5230e29b8e20887714c421d48a1804a47023a3c0790e8d227645088c291370d6c8e9489986c6479a44bc8a323e90da61aa8368872b0dec1ca489586f645fa3cec02b0f39224e2d9918a911f1ccc317488d86fa43ea443c72722a522061c3916690eb00ac8a348498cda452a14cc22305310db61aa836c85070d6c14142578442095a12dc22104b50966110825887c70dfc1f1483d8416437a29fc52f0a7d0e761be839c87470df41d142cd86b20b32117c21f045d08b610f822c850b0d6c14243df86fe0f7a164c35905910a061ad8280853b088c14e483186aa43121b3c35506cd0e461bd83908fbf00ac863438d86f60e32222c38108890e7e1be839e87430df41d043a586fa0e92220c3810881110e1c0844289bf14c426f44e38a62138a200c5350801137629884dc8f0b1f7c3c247dd8fbe1f723e2c7df0f891ea63ef87a88edb1f7c3b641db9092076a3c0c8490f01202642488088fa32124418476b90921daa008c7d100211f3e3e887ce8ec71f443b147578fa21d5a3d9c7d10f651d1641e8744907720f441d4827907a209a408c83d10211d8641e8760903720f440d487390ea21ca403c875100d21b644a8892905b225441647c1912a1f02429c89910a51d2644c8748905722644154805913220123dfc8990f7d1ed644c87b490af21b4440483990da20e2412c86d10491f2e43687ca906f221c41b480f910e203a3fec8870ff91f2644387c88ebb221c3ae4821911e2082406c88f10192136446884c8e6f223439b4813911a204a379c89d0de5215644d86f290a7225c379454f90a6153a428c8510a9d213e427854e909b21342a7478d90ae153a3c5c8550a9d076e3c581da8f131e240ed47858f1a076a3a4c78503b500463a480108e8b1d1400847418e82004239fc73f00211cee39d80108e6f1cdc00852538926494218cc35706310c6e1ab831a89c314c427043ff8a6a0ffa202c5350809100e29a840287bb0dfc1ee43e186fe0f821edc37f07b5111e1c084469e8f12047a352278a6e489a553c35f154d18ce29b8632a3c30d748f051b58a7246d28f9c38923e5475618491d4a34308348d051518e4e45428d7c5b3235d469e10d91a6a2ef0e1c8bb5179870e45e28c3c64d230d45861c39160a23f0dec88f5169870e45a28a1c37d2285457e29b915ea2230d8c888510986be4422146c36305190a4e1b18292883f14ec20f4397870e0e5a279c53709e549461c1839687eb0e1c1fa43ef870e0fba1f6c38707d9106629d8418882f14ec20b441d8a76107216dc36105b50b7e1b082de85c30d84170445d87121172192c35f06490c7e1af831e863b0d7c18e44658712119222fc38908bd12e629c84b8896f14e425b44b58a7212d216cc36105b10b761b082dc876b0e141da43f1870e0fc21f9c38707e5118e1c48462896314e425844b38a7212ca1b9c35d06e50dd61ae837486e30d741b844fb8a6e13ea27bc53709ed13d629b84f489f314dc27c50d3870e434a911c3852445487e183921ea3d70e248f551a5842a469288dc539223544961b09124a49f03e414d91950241493643d865c851f08e411f857f051d492e333823f0af60f42924c28b018202e403547878f0e076a923c02b0725491609092438f220e4a444c7d704961e5e44487968f6f22243db5241a21a0a6a91fcfc50d963f1a91ec32f1f6948ee2f9862aa473085c077523780ae394291ac65d24670e4c918c7e9110548be07c91f6a45b08641bb522b8eee220a914c045244208f22ebc5d70ab9489e0ca8632a44b010402683d0a44701342c283b4a443030405e801e87270dec1c9521f86c219c40a582dca43b3c6c7e981a71d99433e0c990cea43711b4241847f1e7511861c48460a4330d8c05c9110a42f05349064e8784020ca4718c17f035d38860ca80b503f11e0e3ef878288770614355843b09c12a9e359831e938b131c25e8af4933b132c26384bd142517b62f785ed0ab922de1b0814b05b1228e45188b713420ba44ce48b785ea0bbc55348a385ee0bb417989c49143228c45082f5116d228e17b82f31145386e70d8e21035606b470a4e219c62069c7104e2b8af6168a70dce2b1c36)) (q (ReplayFast.packedGroup 6 0x31b46cd8d8f27fa190c12a4d9b892232fc6cd93bb81f24fb44ecd22b222d09561be846707461fdc3f9881904aa32fc24893bb1b1d0956110835f06c6008c07c815f0022276412a89b8a817133461c53ed8ac24fb2a04c3a3088a501e40c87f2a80b130c624540383e2078c09a8172a8034fac1b0836323ae0f4a9ffc32925114ff66c184a31b1d4fee26284cd12d94fe64b88905098625d29fbc36106c6475a9f8c6fd06c21c2c1ae93f0a7eb128c50b53f3a232047a9f8c69306214fbe0af811ea7db18f49ea53eb86c20d8c120c585009a09029f4c5a10d254f9e2339250a7cb004c05253e382c601729f0c4070ba94f7e2b7839ca7bb13948b053db80f216cc1f053d98eee4f5e0b0811ea7ab1a0c241865ca7a70d7c1b093d1821e193415653cf8b72177a9e6c003000a096c3d7829ca7971b042ef53c9979e0bbc5a553c7a456047a86ec63d01f24f1c14d87b101e21ddc43d90dd023d4f1e17582ed278b047c915865ca78701cc04d53c1862a47162d691c4a77f15bc01983a2a77b190c9ddc0fd08894ee637e870b0d2d4ede31e865ca76b1bf43858692a7670c3409a8174a7630d841b193af808208e29d6c5e70c294eae1ab86a310a54ea63da87d2a74f1c9495ac20b2569192e22c84b88c8f192c32353a58d461b5299dc01f24424cea9d1c6f7096d4bee05992faa74320642a7539f829a05ca9cec43707a94e6e37b87070c554e6610c8370a72f460c1c75395832e1af427b53938e521a5a9c8c0b5016e007a9c7c063003d4a46948836c863305fc3518318a71b0cf48e8538b8cf20b829c4c7190a0214fa1a3c34706ed4b86106842525c14db63348145059917ee10d80b90bf64db488545fb84da17ea9c3c21b22914e16185873106f14cfe0bf832d267e4b62986c34126194de6872801f05420b729b6c6f926d94dbe1528320a403439c25b51a785de050433282cc8bf7086c2fd914986820dc2832d14920ca1a1c86151498d061a2c83345fba6f2469c8a4936f0e6202e437c829100821bec37b821b0bf60bf41e292010cce0c241ae825f003e0af408484b10936300c9c1899d14194e0e26284cb184d49e62c79278a703055c25c537f8a0226629bcd1a722924dbc39880b90df20a4402086fb0dee086c2fd936906ba0d0412f837106120bf41e292010cce0af400f810909624de49bec187038d4de69bc90db13e64dee26690d48213043408481f8a6f3126c24f937788a2149a4c7c4c1131d4dd622484b0a6e727fc2878988a6e304bc00f536f84364db61a08376a6d7300c4fc84cb17cd17ee885828b0df217ec1bc82fd23d94da61a291a28673062c19c81c6a62f030c2f89316a6cf062c19153658d6e1aec2ae4969982610944b45363826605ca9b0c42317bd25764ae8c4f12f21094610495d92ba10a42138c1c92bb25d4211895ca60b17f4062841c8f831f043ea433f867e4c12946c20f251906163558184a6bf25546018429180d4d7610591a90e4a45c43e9836ca67f4cfc0d851d3a1d6034a3dcc723041a474a165c1450cd2076c3dc82caa6b703041188290a6b304a400f47898f12034a9abc44909694d56018822ea69317f49a45353a67e06ba9a8cc030a1e29f2403c80710894d3e2618bc4a69b055c25b525f8e32497a9a5d22105214d260628290a68f1e144055345828a19a48f35343832207e2939d27301a94d060f49106972b1a8c3508b948eff03543bf81aea67f1e043e1533d8ac60e4299dc25f22154ce60a6918aa66f07a427c47a18eee1e8299ac4492235060e0c18318a5b70cd496d533384ba49be062926ea663025c997c7630fd54cb63a287a0a6571cf43f15329a1a20734074806526154c9e35d826506454c968fd801ea64747ec035532183d203ba98fc42101d54c763e881810d42076c25284e0a6371df40d85289841e4a2298cc0b501d94c5e1d5841c905b20b44205315a5224542989c05701a94c461b581b10f021f6a970c0ad01a5474e2f280ad23a54b6e970825d06ee07740f092daa61f1c04958530d8e66467a96bc17f25ad4c2e0c38189003d4c260a684b6a5af0cb496b51a38436468a3c4d0e90f114c1e11282dea60b062c8e85303842204cc8d881c6a6030e6420146e58dee1bfc37252ff8ec621aa97ec6730e214bee2f584008c8f191c38852f9842a4bde3998376a5eb1be414852f38052026a978c6bb06454bbe1088178a5db112427b86ff09694bae2e4827ca5d302ac2f391d2a5cf097495881e923a14b96197871b06d54b8e28787190a7d4b8612e86f50df20c8c0f492b0a5bf211443990e9107e45c405585e722ca226c12380d4a5bb094c8d452dba5621c0419152d982fe4b5e351831a8f7b14e43de52d38e364b4a96ac7330c614b4e1b586d510da1f52968c7d109c14b3e092801ea59b026c2ca873d0eb54b2e8b88764a593439416f52c788a218ca962c0b308054b0e35e84faa583027c00f52bf89f613e4224852aa57b085c07352bb88524a2295cc14b05b94a162f29284a56f02ac95ac36b2522034a957c5e7255d4ace05c92b184ba442a957d29524fe1852956c0bb01dd06160c284e2a55702e48e752a983c207bc0b952a782960b7a952c0410479497e92f853ea54715ec11e52a1831a13e294fc1e901d14a760c0850925371a8427148298ef220a294cc1970d7a13e208bc117035d) (q (ReplayFast.packedGroup 6 0x307460c850309862a0c0998a049baf14dc24a8e0709b230c26bac5390a6e522a63fc5390a6e152c31a941f2916381a4b0c0290ac614dc24283930fce215c4b08495186230d4280866092c312142b1843f8a7214dc08284650c6a19721cdcd4f0a7214dc6f38e0d00ea15841cd846712c210fc6de8c7f1bfe0e248c38d750c7a1a0c91a4c7f9bce01d41cd8d4f1c1a258489d843f9a9e38342b086fb0e1252b46ff86930d061d0c1bf85390a6e14eca0484a31bae488c1dd8cfd18fe087c01882470b2a216442f87370eaa10fca02805ca81314e45fa496188ce1d0c0008005005200846de8c7f295a0eec6ff8dd70c76128ca04439b9c1a379c6a794891bfe0e6c01480211b7a31fc1e2896087373834a448dff0c76353c2b08de700ea52e49288dbd08e614e429b853b17c62f945ea8393087e0f641cd87e092c311b44b054b984460adc6ba47438a7214ec2b8856f19fa488c6eb439b8fda0dfc1ef8737109a00b41cd87429beb039c21b49638a6e141ca6249619bea01d41bf85390a7652ec4b094b91bad25866fa808f03ee14e40f285370a76488c1dd8cfd01d231fc10f8031048e258401080cd00b6258c3a6843f0e6d52ee6fa808f03ee14e40f28c270946375c1dd80e9297631faa62c50d17f1530e39e85908e8715ac8c88dd6871f1d0c1c754c18a6e14ec8bc54bfa97e14e461584c3186952fe29c9383899a4e0aa5ec4c9181952ee0668964a973128c1fc8c0ca5b300ec2b983a0a34f18eca48911c8f8b133460c473f88be47ac00a85532321190639f87fd286d00d631e87790ad20dec43a80f90cbe19740fe81810c820a7414d850909c20cb40a0882f10661edc3e28785234e00d496c540b8a7214dc262940aa96f1fe41ca54b580864642893d1270fcd52ce29e83f917b552c62b491f6a95f047c88c87e7071d52b62489488a95714e429b853b07de0fb400c94a98aae1192a53c5370a760fd604585c507e9281629d8a04a94b108c4fd40b188061bb429f40af815e02c439b54a390ae195a502ca050982281aa50c5390a6e520aa4fc2b90dc5524e08f9491a456197aa47c1e503da14dc50d850309fe265c5088351144704dc0e54a1d8a0227fa4c8c991144628642878a1c9447140c2848a22982f14e429d94912926305ca47842512dd49d693a853ea93b1344a4dc8210fc5258629c853b181a10944b054998a72253429c853b293210945eb54998a722fc2a47c1f703ca1084a4754978e4a1794105842725074a0c1b654958e4610a48d09275a4ea185aa49c1f70a72079429d84230852523c4ad549183ee14e40f2853b182a30f4213896d291f01a40745283a5061f62a46c46708d65224653548b820a1192a44c5390a6e521e082845ea90b329c64894838712461aa40c1c30a4951fe161829aa8fb32849118c8aa8f714dc29d94798b720fb236bc7190dad51de35e8197064551d6197832d13a9001e2b4887b110603c43f48007072551ce2d5942b8ace50aa320c6410d460a72a38c219061e0de29bfc431083926464c8937f132551be397869a8d3b1cac34e546d81f218f408f9195a32a0a72a35d32b0b2551a62b193fb8d1609142ca529f83ba4a7a9fcd3fb27f1519e2b093d4a8cb00ec11653cb8c024f2aa0fc075283d518e0909461a2321d7aa2fc8130edd517640d87b0a8b71cbc34994598e0e18a2a2bc44528ab002c1d15453a80e1102a28c683099d513e0d3911ca89b16e41f8544b93e613345f354498d061642a23c551047951162e283f2a88701bc0ed5441819a0272a1fc075012d50f6290818d0a5550ee0c684faa87316ac30485cea86f01d42d583dea86b15bc01983a0a86350c43d85433a84a069c4418777223950c63bb9116a85f0b3c11f53558ae24d529ecc56f0b294e0633d9380a6230ed402183d4a1e701d42d590f307bd384613181930639371e27291f29b8308049884d8f81fa190c2234b97801e0a72445c7dd111529865cb8b9b0a0629823c6c29d0f661e326bec0f10f8d35ee390836c80ef101c04084e507dd00d610f8077006a004265fca4f16860ca459f4caf8e6e1dba449d32d1125326665782b719324f4c15a82b11aae37046be8cbf1b1e35ec015848b246650926e0cd57056a32bc15b8c9927a634b465c8d411a5203ec245802b284a4f644414caf9aa209e46464c99995e15a42b28c9904f23702657cdc70ace32bc13c8e10a7af11bc9eb542d80320292a15c3932252173aa14c32d1679509e2d685d3065a46baa12c477224718ec89154238d0a1972a10c5ad218d507e26c83e0a83b15bc3048592a7d71a2c2ca53cd80ea0f7a8c1c315279945ce434876127f943f687e83de99d302cc8b9425599d20d841b191d704a91fd68c1839284ab09549f58ce88f171fd43c5541b857a05caa0cd1270fe549662d99259235d4fae9d893eb07a1505e2a885dea82b155c2ef5413a75a1e9444d541185ca2d82a07c5b922d1503642b865ca807139422e522f891648baa00c03300b902563ac8094a7fb01cc04b537b86be0d8c6cdc5c5011609a26cac5ad1099360e6368bf126f627d26aecc6d13ea13345f84d0b8b660f7a636c4a121aa130426289f884ab33a49f581f106be1bf41b0870b06c60d7492893b128020f0c25b9403047208ec9f8802d002600542a885530ad61a6c13482ad112e342c6ae8d831b2a) (ReplayFast.packedGroup 6 0x164a2c5c4670a7214dc664849b06f646cc8c387e116ca32f22b6d4a7196e157c9288cc9005223cc23f8392835f353c530855f00b6529c29b853b1a3621445fe8d19035e344421f8db9044216b41c0884f22ae1fbc13f83ef07da004c2a891911b5e128c8a1823d19e506be6a7805b14c2346c4288d1917fa529c0d7856d08d6345a2b6d4a71a3a157c01483910fce215ca5385370d06195c36586c11a1a070c29341af9a9e29842af802900b6346c42883910fca21943f587630fc243fc1bd8d1909fa1bec29687090a6e088403985ad0b16471404b912d2786173c426869306ae0c4c5ca817f065a07fc30186070ada06bc3c186f29a332ff42a58d191b0218ec32182b71af136062af8029294e345c0398d75a25a1b0489d4d1997fa36846dc48f38b5a01cc0148d8090a3346c6a794a71b8a214468880291a32157c23c83910fce215c4798d1d183b1b2432b48f38c6a35d468b863b1ab5214668d8d4f10a218d46ba8da91ab521466e28d1b1a9e157c38186fb0e121b7c34988f310a230743a1485186f616b41108851109a38343f0847f236523ce2d682210abe10fc6de8dc90d9223cc899485180520dec2d6822110a22134899875d0fc24f0c28891b29b5316b4110855f1bea0dec6d487431bfe11cc31d925b236537d62d682210abe36e421f8dbd07021b2431d91329b8b353c3418d5a9b530dec2429421225246ca2c5c5ad0442157c1bd83910fc21f9442688650b16173a68dc08f1a9e346c38486fb0d261c3431581f703ca14ec6d483c51be936a60fb81e50a7603b44ae8d3e9a370af44b04c2f8042476a530c05b011e353c6718c2f0ac629846e24c2f9a9e016c67194ab1c0a529c68d8c2f011e14dc29d83ed0b4a29846e280291b521f841c984731c2536a6110932e94c3529c9298e0b1a361c0c37d81e503da14dc70986df057e0adc1918da9039a35dc18a86cd14c130be29c853b0ae215bc617532f8702213431d8e12a4b31fac8f1c76327f9032e31d84730cbd016e02d8cbb0196494c0148d309b4318ec6e440cb80b632ec5fe8d4f0196356c6d08e050c7611b48f192531b89478e3418561246936ce15f8da89b43016c65d92531a9e356c2b08bfd23c636cc6dc843f06fe18ec15f8da104de34441109259062a0adc6b251e397fa353c2b091e2a49b03f414e521b87f24b628f1cd391a8a01d423983930fc21fac3f380f10ec6215c04d82bf1a5618ec15b8d210cbe03f4196829ca27714dc290852708ce066c6f3c3931baf4cbc04d4dcd857e36aa065cd5b00b632ec0658d391a9e157c29b85ab1b9a1d8c43585d323321b04a408d2a9b9b01d429b809b0336148a6c0c5370fd61f943b18d808197032c2d58d388eff530c3f140cb9a72016c65d849308ce353c2af8bfd09fa01d4698839128e61dfc3f087eb0fca182430180510fda1d8c4328d45286e0f84a1f809b2332136c05680cb07a206bc1cc921b0ef51dfe03a855f072251cc3f087eb0fca18243f6876310ca3514a1b83e1287e026c8cc84db015a07fc3bf4d8190ca026c2e98c7f83361b042924c5d8c761b2c8f14c3b857e1b82617cddd244634025fec48f29112fbe997839096cb088c426863d19c9281621b80c7012d0e6e0e3852680b7023c0f281ed00b633740e4839a8eaf14e429d85710ade32cc9118ccc873733946a786fb0e121a4c3418b6514fa140c601405b8736016c3ab8a05295a1bec38485370d262fbc5fe84d908d230c25fece0708f62faa5f7c53916ca435460181330a0629f25b2c53717f928161cd805b0eae52b46a786830a6e381c26c8bf90a7214dc2608bee92c31a0c3458d9c8eaf353c6f689610d061d5a4b0c6fb0e121a4a3abd4ad1bca1d5c29c83b71b9a23b62518bf48eaf378429e8c028b631b245f64401a68e10022d7c54b0a8e515a21fc5390a7615c42b7822d99e6488c6d7405b8736353c37d87090d26016c6d98dc908f61a0c116843f19e616bc67981f30a721c2429b8c311876312447684950986461c50d8d6505c205b45b282c51b0116be2b8821f0d0611ec2b0837f09b236e4a448d75140a18d42c9443f9b921a0c23d856106fe14e429b853b244636bc2b7843f09b236e41c49187291235d46b28a050c6a088c2c9c84d249910fe0f985390e1214dc6188c3b189223b424a84c3230e35d450d855302da0b748f6422d9a9e372423d87090df61a4c29c853b18e600841168cf324460f42116cdc90d0615842b882470062165442f885d0eaa215c02e94bf087e125202dc7090df61a4c1cd8d4f00b61a0c60e896080b7353c02d85710ade2a0a02dcd4f0052158c23c83930fc21fb46f68c7f0fc61cf43f587570e720dec38486fb0d261c3429c853712c21a24340868b1b3a30bc0828d750aa6016c1c49187073235e4111884d045a340c91283d126764a92116c3990a6e450c96c84c1098a0f6450c816d07a1016e62e878f1a9e14e4296853b1506377c10f884d0b6616bc2d886f30f524c448c883bf005a3214123859300b646a41164c2f8a7214dc24a8e0709b230bc2608c24983b00a42b185370a9215c42b78a83183a121424a8393186230d43f3850129453076014948908ce48d2541c5390a76340c9118dde92c300a42b1837b0a7214dc4b08ded08f20e4c3f087ed18fe375c1c49187291235e4111884d17fa281629c853b07b2)))) (q (q (ReplayFast.packedGroup 6 0x436c51090db097e30fa3c1c5f50ab91d0e055842923a6468239fc72721891bce05684270bca100a352c7290d251a5629b93428d131cc4a38463f8bca52522d7c421182d136e1fc8bdc894b37b4a538d1c880318f414d43fb902611121f0c4a327790e8e181817483932bac2608aec80733044619842512cd003629c85370b121a5467985630802119c0068389230e33b41f083930fce215c379400d8802119c34a8cf30ac602bc21f8cfb0946003440a88190fde1f9c1d18001072500360578cfb094610042338589039233dc0068c8b00b603ec22284430c7e1a9426d80af039233dc21f869519e6158c2c4805b004e0e443f08739073a0fec1d1803700721f8c39e87eb0ec601d41cc83cb18ae14ec502853917e210fc2968601086a16444a68689041a479a1f0c02b09b1003605783990b121a541e583d101c2128c200846719e6158c0e48cf718ae0df421f85390a5a14ec1c687e10fc61ce43f6873d07460e742d7800d001200e401b83fb109a0f8431f86a509b610dc4a68bf10c0208342c881db0d122152200c401094a322a379c73f09b1100634a8cf30ac602bc2c485390a6e016c013839108021f9c42b86f319f60e248c38ced0e7f4fb468146f389462f8a252c69519e6158c05783990b120f441e5843f0a76038421b860109b2100401583930fc61cf425285908d2b02bc37d87090b121a5467e8693094a1bcc9284695839233dc05786fb0e12162434a873f295a33ec34984a50946502239fc1f303ca05cc37d85390e12162434984a521a91bce24686f328110726057837d087e1624a538ce704425304645805b08020724a3d8d010abe16b439f9251091a340c67d80fb094618ec9d084448e7f529c673947b1a0216b4a608c8b00e6016c0138d7519e507262c494c11916016c67e94a719ce10040e48cf30ac600ac1c994c10fd6322c3b181a9278507260898cfd03e607940f694c1191607240d4873f19f20f14632817302be262239fc53d14f11bce2518cfa8d2b14ec1e294b319f117a607c863d24824fb2252c6831a0510f612e938c88034f9c1ecc48109063722116c2dd06ea225a057c0af0ac22a0a057c22d07062a0c3a180af08ce162426c88f30de61e0c011815f10a108b611680af08ce1bcc3c1858909b223cc08dc15f23ed02be92880af0b121bcc1e840af8b12136463b873f109e0e043798783087e494411688a10fc21fac3bc838111e61e0c01181130d2a07cc29c81e50a5a14dc29d817302be28245068a01141622ac08d843d094a02bc42683d50302080c1ec85e90842100239fc5390a6e1cfa116c5390a7608b2479c0fb01f2286c427864d11e531de2418a82943714e429b80f301f6119442746f38de6155429c853b0b122a0c2b08d3524460eec6798683143530ee08984d894372a0c23f874322fe13623a1c5390a6e18ec31e884f230e23ca379c589296a33d4020874311e6528450d884f0de613648f692a504fe2a0c342863b05420a8c61d856108ee19746d7887b070643fc00f855d00da097c2d282591a2530ee31d8563005611d491a4b6580fe44f2530c0fb27ad1d0ea5a8cf5008207cc38482950e860b7411f4743a96a33d48f68cc31506158467a863d0e8603c443d93d4943752d466c48f38a7214ec530474385860b3c6b480f905351a5629c853b18b2488c62b443f8ade15c42c48b6515061a5421f8c3b09b11a562c484d918ee15bc2b88a830d061c242c486fb0d262d94479856b02261a5464b8743091a28423a1c537143628843a1948f1439325e0f981e502e60bfc1dd91ed19e91a5664b838318ee15bc2b88a830d062d942a085490cba220c3bb856b0e1a1c0c384884f0c9e03ec08f80270d2a157413682792982171a64bc2b111e531de38485890df61a4c5b288f30ade15c42b594bf192e330c089815f18ee126c3c183bb19b333d4020942e9987162426c4c978a7214dc2c48389230e136463bc56f0ae22a0c3418b650a82152432e887b01e215ac0af8783187610fc1dd8cf51ad247b407c947e98771a0c2a0854922fd2e560e0852296cb15bc2b88a830b12120c26c48f38b1223cc26c4a619ad2488c67648f383e6079408981750ade15c437981610e12162437d869b0d1614e46368a1690a34f1c9ea484f8a7214ec67d92231ba51e0e29c853b18ee488c63246f38a7214ec6c3922319dd1a5629c853b28f9164e39c945489b313642c9869504f2338a34ac5c909b2339434a8d4f0df61c24349868305721bca3abccd9290632f234acd4f09b2164c37d87090d2a3394661868504f209d4379cce319ca1c0c37d8cc50dc21b2c60544d98b2609e426c859303821c0c37d85371876149a32bc6e10a4d164e02d8c8e8b170834876456d8442157c6ca44d9997615b426c858b1c2638343678dcc8b17162c36486cd1b65162e70586cb057e369a26cc56d00b6353c29b853b191e35546a5827504da157c6958d0709b245e469c44d98b5a444c03c886121fe1fb48d783e1062a136469094a11a8915b602d856d04f232222b6c2bf1a9e1c0c37d81e503da1c2415b82bd06420dd434a8279192e07346588c930d0a2e1a0d7c0fd0c861e3202dc05b28f606bc530805b1a9e1c0c37d870919ca1a4c341856d19ba1b7c3648c0a8adb339434194a7196e16b411087570abe0e1c2b684670b16123466c83810c76) (ReplayFast.packedGroup 6 0x232308c7250c2155a60af8f26aacf1c94308927f252555960ef81ef01d1558e1c2838307a12a66a8c82070402264a52dca9906560cbc52d4a9997360ca454c5561821e126a19dc18b06760c8aaafc34f04ba0a9c553555d820a193aaadc7010df21b828b3cd1322ce4b5aaacd3570a4d546e0c8951aaaaf14fc9b0d361180d2a7e54f832b065e297a54fca9f06522e7aaaac44f0a55531ea3594c6928f24244a3555383ce07bc04690e0aa2f16f420483ec84d31c3c38685bf04d2545c04181f8aaa3146436f505b807608ba498c137039d045e28881169213416c484832d1261224644892d6aa9f15f42ff505b86560cbc4835059a0b21a0c82d554d8b6a177aaa5c33706455526a7e80a4aa8f1c0437c827904ea1b82067c0cf0a7d5516380950eaa870e9c63b5541821e118aa9fc7010e0e0cdca7bc29f29ee0c82a9ec42917554d5601d9354aa771c6454154cb8e0e532c3c14b3789862cda59ac4cd16694fe60ad93f8aa73041424a524d8c7a4932a9bc7010df21b7aa9ac34d0256071aa99c337053e3842a98c2630119545e0439516aa470e14a914bcd94d22dd41968bccaa5f140c5d3552d8656295a5c5c329171554ae9a88c0aaa53041409c55278e021be428c86e2859305041644c43988654a4a938a1eaa5313342628c3caa4f130450a55258afa0ed2a8dd51b09f5548e1c394d32a4302ec20c551f862a1d1aa8ec71f0e422f22a8dc4f908a214aaa04c0b7009d4f26a0493c8aa33083c1018209130d545e2df8268aa2b084c05180e6a3e3077c8f85513816e054c027551197a229ac1968b76aa1f0d3c9075201a9724802a6ec1df29b954364f481fd14d1542e13c80eaa387470c2be83d0aa1309f41908268aa0f2eac5d48423174154165e0936d1691540e2848bf8aa031c04383855b0c9e114c00f54d38aaa534aa7fc5bd07e153f6387870d29f701f403d81f899e733cc48e54e5a1c2539400f54f9a47207bc8a0532183ba4c82a7bc1e705b953d6a56849aa5c70e2497154f3803204e2a78c4cd29e1536e0ef94da912322449d24b35898a2cd2a78c4cb1771282628d8a08959713045655381a9e24e041c291c6a9e30e248e354efa6220f2aa76c2a329bd53ae113936ca9d31be438393e8a9cf0ed41e654e5824e05c2a44c2ff2911538e22a864ea9c3154c2ab85fe9afb35f419854df85ba0b6c0a9823ca9bb07bc07754db83de03b2a6cc44b0969535e0988176a9ab079c31954d38ab217fa0d7c223035d53461d384b0a99f15d42d141b58e1e1c340da939103f1533618c832d02fe4d4aa65c3a728d11e0e2fc8782a9930a9c19054c7a9721572504c44f1411531638087072987112c32754bb826a05daa5cc389070a12c2a59c15705c2446ca56c3890c9a1572a51c2ff2571523e15182dca9170c3434b548985464ae2a40c6f90e0e0c0434b547f876a0f42a3ec4550a4551c614a864ea8d7112c8da5469889612c2a32c55d28af112c88d545584062422a27c43500d203aa9ebc4b727ae12c2a20cb03099a2c1aa1cc4cd15c150ce28e92a0a85f2c942128b1ca8470a7c892542182ae0b8297cc34325f1507e18491f4a83b08241028922a827130c57b46d790da1b5aa04c2f505ce2daaa02c51f0dc54f5e0a884628e771d3c39d5155899a2682418c72722aa20c29eac7b7059930a62618c28a78f03fc0ac53a1821607e29bfc6cf0d96418a9b1c6c310a54d562b983a4a69b11fc1ca5347832e063c231534382ae0b7a067d0eb019d4cbe2b9946486d30cbc1b4517da44645f41454c43989e28942618c42a65301a444b531785ee27aa972c9ad159e0b9c55852e3889a007a95dcc0709822fca95bc9ed179613245de52af809a08f292dc6f90e0e1a6a923c3bf096d4906020803f05c148d6912823ea3e307bc07351eb84360de204ec6f90e0e1a4a04cc09d000602628f3d25b223d476e05c828a8c1f2114439860ea3ab07740f480e6a367084c0e351a78056122c8c8c63d232d461e078829ca2ff18f407c829ca2c751ac1c851578242003c04d51538426039a8a5c0f9080144f60c38110a1c707a487141af870206ba89dc477234d0b2e29982caa25b47ac8a950ed8ab6452a86dc5672259330e3398cc2a1ab1584a114c1d8aca3072862c02907213d9e2b294329c1b0084a204e0b8bce504a3dcc4270f7137fe39292ae9beb082c95b4dcda76247c26e2c47f19b926762ba8a00909f26744274743841a1d0a6dec563248d1a761af869c9b6715c4a344daf804e513a6d4c0290725369e2af941c9b43159c8894d818abe50e26bac20d257535761ad91629a6b1ccc1bc4d1d848e4d5268dc5f126fd192e339864a86330cb418c4d1984024b92689c20325c534461bd91b291430dec4504d0d85da19940ec48318e4e20c2681c431262d340639691d499fb07740f480ec99eb15bc2b88f6699e72b542128adc99df01cc12cc5ad04b133762b4839299b313941f94cc38ab6439c00f83af096d325e109932898ef19ec9a64c658aea15dc3884347842a0d1a50dc51b1435315e19d8c1784ba51da608c07f00f6442a541c53f100e100a50dc4491411282e00c80e3037a0292504c18d09ed28161089362940316d42ae4047808e07e21ffc0ad084a0ffa4b3c301047522be457855c91e70804105820711e922ae33f8d5c90a32cec0558974909f)) (q (ReplayFast.packedGroup 6 0x227416d81e7056e46cc54c959f2b5e56b2919c05504f2563c2ee83c50c225504a6786c124654c4638384b1096e56cc90052339f8e3f0c7db8ec10ac21a0c23f80292465373602a86f90e021c349888dccab67079c04684e52a2d4c46ac784330e021be41a786e30bba1844aa094cf0b6a4c42ac7c6f904de09e4380834f0dc6177402a86112a82533c03495930d82031ca6d889d2b664944929848d1f8e3f0c7da8ec11e1a3efc2b080272b1d56ce2ee94cf24b33f1c7e18f6b1f6e3b042b0802924b20e42ad7d277188556b65e58b0105e22882ad1cc01099a27eaacfc6870d164052acec2f113f95606070862c8c2318442ee95a28c231844ad1555fab0211fc2408f20aa433c7c8098fb10bd2405aa8cc24f293f1e5c3eb52d1a5a228c2a3ecbab170a0ca453d52d195720ca45624bc78b7a0fb25bac683263d2bfe18a946c952b557c8e34a0182ce07e2308d3690c211e665808af5098a26aa308c2b90e020ac402a826f063e527c27e827900d2172417180510e0e51f42fe80bb0bf210cca8c959529b603b48e78a0105c2462c0fd864f062210e435285890782548427285e115fe18441288a95178e1e6453492d116e92bfeac68afea8fb015413780690b6a1c0438686f90e0e51f46e6831123b61a942ba85fea8fb527c2da8301299e4c4638386a500aa01a4988938198ee360a988c3bb077e15f41c28065262217fc15192ab28f94c462be83bf26224e042ff4c29985230caacbd1f30a3a54a2acac0412b0d553e0f384f6aa0b144ca75c8370fc9506e04484f103314ea60c9954aa63f15a4015848b246748cc33052b78052464256acad515bd2e665cc8f21090a3c425ccc489090e3f9a5b3c63d2b290156aa28054969310d40754b3985e62882556c2e915592c5e15882e080ab0d3c38086f900aa1b8205ad59d05ca0bcc5b44055aa8e015405a954700aa0c34a6785b5042e2afcaa7949f042e551c929959e957f02e407348ef86522e0a02ac34f0e021be402a86e090e315fc11d41b589862fca02ac7010df20d3c95b86e309fa16d42e48abf26d2551c2f087072a821a9417183010b1215d498f8055036a10cc1de85ff0172039c8f881fb096e23bc5d441b58bc21c1cab29159036a17fc54c918b11de2f245a48b170c26089c43887b72a0923be30794ea80ab4c7c38392b70d4a15d4aa082e30e021be41a786e309fa19fc2da85c9157e551c2f0873f2b2e10cc1e183bd0bfe02e4073951523e207ec25b957b11de30f450f91c7097e18d4aaf941b1ca23f647e48055232d2a5693f8b6716722e6461e8a95044e0ca49b693a906cd49fe93f95728c2318444de54eb93d62f0e2618bc2937b27842618ba48c2317848a887d70fb21edc439861117e6130c4e794eb137930a66148a0f142b12ec50a4c29899230a2ab8cb4905d627a2a02cb4b05d627aa95bcabf26d2551ca6780eb23e21084a02889d2ac656bca6785c9069e1c0437c87071c9e3f0c1238f4f0cce12dc62186e309fa4adaa02d54723aa03ac21991f10b6a0d3c9b482bd293e46ccad652b78bc24adca028a992af649dcab7d571179549de39192770c29506eabd956e957f2afc10b954723e2506c05a4abf869e1c0437c86e1157e551c8f880eb2a8216d438395b3081a56c2ad9cabf2a8e47c4aa094cf2ac656bc137870723b6199cad8c4b71b0556be38395ae913b1c1c44b889d2b5f523c16f857f23b92afe1a793692a8e178438382e32b460ac415e949f0b9216d41378aa709fa03ac8ea91f1084210cc8d98a992b5a1a942c48add0c1e2b3c55f8830ab5b0ac43808707299e0c44ab182e10afe17fc2ae82310c9e51f41e89599891a4942a09d413135e13044d45413899a504a05ac21701ce02d405b80b92a325392abdd5992ae54c7eaa3931eaacf0b7c1564aff959a2bfcabd9566ab5712fc57a460f8e46183c29f55a99c9e3f0c1238f4eab4f268c56282e7155156965708ac505d22aa2ad1c7010df20ae437054d3958a1cfc56e4ad595ba108c56a41b58426559494f80e902f646cc0e680b929a606d2206c57d081a17faad0c2172b3f47c40b9527fa4fe1842949d599252556765e582ed16914e0e5668aaf05d22c0295bd2b7109e1cfc9c1559b8d064642accd27f2ad9342e03c8d0a995f32bc88b5227a44e5132acbd54701d556562429196ab27086c1a291e0ab232fa45f3842317a9563e0d3913aab1b2b6426189a2ab17268c57082f515893cae7948f2f08e63caaac4c0fb08ea47daaa7c3d507a210ccaa7547d8e021c1c2fe91c72a4a193ca62947cab0f15fc11e5585804a465a71ace35091611d482f4e35a0a211dc8264e2f8c7618f47374e2dab0a38b471784731c695616ac2848b08ea3a82ac2ce9308ee3a32ac1c00b00b156067f384831e2155fe2479528aafb18ec32f4abf957e0ca451e4dc186523702abdcacd14760ca455e55798e4649d2abbc5f522c254829c1d3831869550637c87070d2d548e015848b232d3d5601980311ea95436326954095332a64a865519a9a610cca9154f18a062f926e0c17f1b8106d609581b4a56f4adc4f2d4f113c95436a8c950caaeb042422f52d183021aac968549f8e021be4a4f55738e4a0db2ab8cbc1098a27a29c1d383141955be54a8329173127964f289e8aadb1c9430a540586a21c0437c940493cb131c4f2556b83ce) (q (ReplayFast.packedGroup 6 0x10741f38c1a885714cc2978421293610acb0993e71ab233fc22183b91acf49945f84443870614cc29783d31902380422183a707560ea466f8c270d72124c6b384f707ce576a67fc5350a660eec1e393051bb2380422088150fde0e748a1856b254a33fab1cc48319bd4cde22a9336ac6f11fc23d846d1b7613946db5635861a05daa45c729291558a60ca95db8322007aa4dc5350a5e2f6a9a0c44928d24dd425986ff0cee079c873855d07d613ea99bc783082e10741f281ef2bfe1572961c1e9082a13ea932c4b3096207bc383841c82f7084c0bd4dfd8a6614bc5f84de3882e106438093369acf13cc27a87012681354e0cb92c29a93558c6f146b98d6a1ae42ae4d438be2441a61cc0bb0839217e2b49264902302241f9480d8aee19cc2ae442d81020292215cd59085a18242b085350a5e1a0c215880d1022218c42f85910a8e173a40bc2b11afd203e23d8dba885b30e46a9842d24a23564233880f091a514440f8813088209e4652480f9ab2119c40b83bb070614d4298842128a2207c41087392c7621f49ef8491193e332c9f68d67021e19346a19635101d350e3c18417083a020460dc0c3003d205e23383831ab2514440f88130882205c24c8ca52c76306ca4d8d4307560ea42ae86b522be13cc0808089003d350e407916909e613d437f81e70969205e6ac846728a2207c39c93df0b12108424888172c6e327a40bc38307a6306c228844f0892203c1d587832c3e007a407c5350a6614bc60a442d9872354c6ac925108ce51446a18421102e16241e9925108ce356421684912bb63522216c81f10261104411880f0a6a14bc2168c7a9a8749442338d59091a514440f88130882350a40bcd5924a20eec23388171bfa58e424696292c771ce440993df08823742b1cd6211ba937f6298852f09fa12645fc85330a5e11245f84817a4a2119c1dd8d5924a612446fe96132936205c2208dd12c434f7cb109450a93716dc2dc84f29bfb526c6fe5623ac461102aedcd590a6a14cc21084fd2c6e11ec5f195db17a958de299852f09322fc429a8531074e58d62248bd8885b03342164c39987234baa4dc441102a2084a2843dd80520f743fc8390987335642b0949a87c714d429880790b660f8a60dc5350a6214cc2978c39074e306ab19cd63056635fab0cc3db2c3211bab18c80d0ff558be39795e4ac5b005409c562b9c06558c67054518a6614bca2856298a6614bc40f9450ac4f0e9c1e6549b8a6614bc23f8683071a526c26743dd8a6a14c41ee56258fce2094b0e4dc7891e371a237c5310a5e11ba932c47307264994220c5310a6618ec22045138102007a237c6c90a25110e299852f02be11bc26884432c47204c40f5621904a1fcab0fc07b0102441a1edc5350a6216ac1ed561d82be13429efc5350a664f7ab0dc82509a10f7603a83dc888714c429980fb088558663f68834ac2f12449285615820a007ab09c5310a5e2fe29e5c033073d205e29a85310a5e205440b880d106e10ac9e58512ac23190c14d560f8e5a0dcab06c063228149d62f2850d084649d2b05c50f065e35d2b04c7230a7d581e36585650b99048e05981229063083c418560586c219c438856038bb21572a22c08b288958062cd855cabff19dc25b535382fe4d4c96b55fd818208faafdc013017a08fc88855f98baa57cc1f855f78c92191438855f58ce61c4432484b8abe702f4885545d8af608fa4b9c63d01fa1004a2e8444926f25cc1958936a4db02cc93655f18bd6089c44d55ef8cda19ac2ae55ed8e620c2c92a55eb8bca109c30a529184164a42af4c20b015a1c942f2842724cd579e18392a6abcb19bc34955e38cde57861d3918b03de1072aefc5a128dd5776105805725234a4406a55db874e0f4aaecc59f0d59575e2ee923aabab0f9c20f55d38e521b7aae8c3a72609573e2c7871d015645943d28d5cab9b19bc25b406188b613ea02fc0610002017aae5c56910ea18f4a4855c9a02211e47f355c78b021c42ae2cfc11f8a1b247e355c3803e48840208290ab83082c94952fb84160daa091c5eb25f6048c14255bfa522034a5cccb991fc240442458f1aa74f109c9d350059fc2401423a8f1aab7b07840f480a32a6a4e42addc51f0dcd56e638086f50c5556de2ce86acab6b1bd437f8692ab670d3c37355af8e021bd4317412390121e9a08ec123000a0472ad6c5510b6e463c2d152758e46080c93a55a5865628b29b7c1a9035a3c3a919c38524652f360458d9b26de007a5b8c2f105ca2732532ca6516e20cb45da4ab7945e2b4c1968ab6953b0cac54e4a5b94b62f32ad1c7230e322f42acecb030a1228eaabfc567218950962b294249ecf009c7b353a984c64ea2ab1c1c12afd536633994d8aa3b1c74a8e548f8cea523aa34c67328d14b162f592c49b8b00946e254898cea5222504c6b5141150ce3589432a8d719cca3553438cf64d0a957c585255d192e0a8864aa63b14c498e478d84461e328e1d5632385563ead2959d2b1e2eb2acec2e505e62d62ac7c2ed1685562e015947294230bc41798a10a623182462140558df20154380834f0dc148ce2be855c9b9b568c603489dab162274ace8bac913b0bcc17b89e08c2344a41c640558e021be41a786e309fa177402a86112a82533c2e480692b261784383827904de563c21080dd077e37349889233112e) (ReplayFast.packedGroup 6 0x46ba3fcc3f9218a1fe4a1b573d826a126ab9dc18b06395ce609a8496ae6f1cc48cf417d82fa10a496f573580aa4a3ab99c73106e559e614f82db05b21bfcb3c5731a26a0e4a44ac5670b9e44a444a572f8dfe1bd434b505b8ae6416ab96c6ff0dc15cae106842924ed5b2e02a96caae53081498952678e3a02b421385e50b1e499a1a1c3430612473216ac2d5047d5c9e1069276a3c31c1c14650eba1d646821a5c21506964782b92c6f506ed5c8e2129166ae43097413e53a5865a4e92465c01d002e006c465571f83ce077c0e5571d82da1a62a5cc66f29715c6e1c283892e33053425957178be2105ab8ac4cd09865c54472866f11bd5c5626194b911bd432e06290caae27084409881caae230a7cb2955db8ad2576ab87c5530b365932b86c1870256072ab17c5a12c5d5c2e10a834303955c263339348ae0f144453c54238602508a277c71109de5c02b82c6db0db21c42aacd5590a555c0e399941eae0357dc2315531832654c292fc50f0406497a36bc4e70d7d1276277849c86d3143c1b4832f0dae1f52b38c731068259c2b7fc5b50b6e1c4256cc4c115b15bf62858ae2a9670eb433d94b2adf71bdc1bc56f9a38e15742dd910aadef0d340e75511898e5442b7ac6d9093d5bce36d849eade319c49c956ef8e521a6ab76c5b50b764a3ab74c9ab1602132c5765511934e13345784b9d8836595a54ed511153a29741978b9c953b0ca454e4bc9a69253fcb744bc393d62f0c5e456eb83c21be488556e98baa0a3261ec4c918795a9e22681512d4d2f366cd833717995b9e0938174860b1cc418256e583c205d279bd6e51e6211fc79b56e58902120c83956e3857209f2a09ca3b147e13344bf4799a8261e6257bc4c709762bdab70cadd2872268ab6fc15109694136826846d20a15b767a1847b1e795b6e240847f1e955b662c0866f07695b5e26b8d8eadab1b2c98f56d389ca149ab61c3092d855b46a748630ad9f14ac29396cd89ca126a9bbd3770a55546ea8d8526a45f15a4917569b8aae5a6ab65c26f251d51961c283ad28c95b261c283ad28d61572b63cba9098e2e8ab62cba909822e92b61c34127315b0633396bf85424492b5ec02b07215aee1a191ccad7351e40464459870a0eb40a884b508b21572b5bc0a129e55ad61a0966ead67246c1748918ad6309fc957419f833e03dc09056af8dee1c1c3184b97862a2e5c12d56ada55e199c937912524455aae801847f1fb95aa605c8290ad4f19bc25a56a58406140c29f44e19056075c27040b1884a02b405856a38e5648eab50c14b0ba108be31e822ea487490c08e54218cf65082b4fc3a72d3b10cc61c432584ca1aec192569b84c2451ab4cc57127f54f8e01893e2acaf595c9115453a8a64efab4bc2bf04f94f8e12193e2a88f0fccb499446ad2b170427583f2ad27511493783eeac37586c3f95691810a102c1f7568f847e475c022910aabcf19c4af3568d8a1a1cfab45c29f243d5a26173957a836305fc19681b098831cc46204da9890a36a297ec53925f95a1e32382acad0b109c9495683893e336424d53c58c7603ec9e241d38322114427a40d79ed63e8418a8fb481a303440e980d6ad030d640a08784acff11f423d8f20acfb27e4a52d4a513e159ee0f181f102e559e60f38320a74f02b49d35677841649ce05692730de520b633a82a305c1138e29f882d09c559d61a08372ace71cc4b38c30b06e509363cb8225049959be3998372a9931adca64560f8692583ab36c21b270959ae39991eaacd30bcc8a84f2b844e02ac2f3889b25960352182c3050ce21a6a71ace351e55232e465801e915322a400f5337869a4cdab08c0fd2c21599e383959505bd59962dc83f2a78f4f1c0fc50c38ace158c2b490c2acc7596c2ef531785e64c5ab30ca2505e22f3ab2fd44504f9597642789f317c613145f5565b8aa2168ab2cc34d04f9595e88d8666acab31dc9579342a7430d840a793a12ca719c416e565185420b62b27d30b038d59362f6862aac97089c5a15649804e069c04d5647865a2dbab22c2070416240ab21c2ff254d59068ee86e0ac7f0b94b1ec2271e9d4dbe2d685d290b34dbc75781ab1d8516565398bed0a1e2f9a117c571058a09142ca88590f1e03c4117800b053558ee11080730e6d584e29d80e1086d4cc69988894abc3128c9df55db88e636a4918957c888f03ec23b863b088d526e399862aa8e3077c1bc53718cde12c299bc213014607328e7d5bd239d4b0e33787310d3537f60a68de3842205ca6b3c21b06e1354e35c855d07ca13e267fc1970d7a0c82620c30f04320dd25c8c66f2315222e92883ca8d1b222c34644f1874e4992221c3a7083910ae37c86f72bc10756299852f2936110c210949b1ab2584c21581d52c6e105c20c870703de462c6fe41d58856526cb0985330a5e10842788cff070a0e9c1d583a9184e1ae424a849b258613f428c851b0226310454681d507ce4dc20eac5330a5e07546a9910717221c1c3c19471299933fe2788421293614bc2998d6689e310aca4d96130a5a14cc29784210712306c1e69337184e11442278783082e10741f384f103c207d49924c1ba93614cc2978443874e2fc2215d49b2c2614cc297842107064f9c2158443074e0eac6138451089e007c3c183e7017e441a221c3830a6614bc99b8c2708a2113c24687831bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2aba5c20d01a54f6e3918616a59b112425950f5a7b61fb487a46818b96179c10680ab0e4614bc1ad87db0fa6211c3b591710a7e035406991a9050a1b14010824700e615c4429868125995d262f388d6ae8f43840b9404b88a204b424b40478096011aba1c59f0ab95cfe0cb86bd272a118419051ff842247fc0e3573d8186007a943c2ff250d5ce6108813102e504ce28d818d02655c9605090e6a9ab11249ab851929a9138e0c0820309c54976214820d24b90006000800b023d1e2e3c583a0ae3b15ec2bc971b809e007a625cc4b0d720662ae3c6b10dc12f3692d862a8b33123c8f2459786a6073a2a0c5990a82165a2bec57d2b8d005e00b8bccadf3005cb7c570f802e5c3a9a5c01726955a6e00b969aac2b005cb0a4513802e144ab20c0172c81354e00b8d528d73005c35c5341802e4d02406c0171019593600b964cac53005cb14564f802e593aae1c0172b854c2e00b930aab7b005cade55d9802e5762af7c0172bdd4b2600b92c8ab6f005cadb5603802e580aaa9c0172aa5532e00b94caa9cb005ca724783802e1e0a64bc017192d267600b899ca71f005c9c7533b802e4cea9c8c01727214de600b9378a59f005c9675359802e4d628e3c017238d4d9600b9364a64b005c99252c1802e4b02914c0172451175e00b85d68bdb005c2f65147802e451a8eec01723b91ba600b86e8a327005c8c946ad802e1ab2872c01721c9438600b90e0a1c7005c87150e7802e439a00fc017003d157600b855c978f1754b498bc72be55c5667e808cae2319242738464a4fb152c86347a58f4a459293ac72f24e943161bd90c5005249f2b7dc0f90c7a1e32b46c5a10cde51bab42c7010c614ba60f597428e371c6c974521d85e64872474c47b11d122a62f388a88ff3159c3fc52e7867a4b9ab3bc4272ced55463589550aca30c04b884da98ad236a2b22c733227d58360a4960cac03083cb2255dd841655ca0c8c14f2ca101860c88060ab4719ac3524cd38e4e568a0eac1d519a534f60ea8d3c9b6b07546da4df383aa37ca6c5c1d51b1537de0ea8df69bdf07546f75221802e488201ac5310069033e10680cea9eb154ca7a5597891e565aabbd5771871045e0fe811685970d6416550ed8cea43b2a9ac1872a6945f6937917caadb008ca3654cd8902490a8e9c0bb220d235639188d49b4707546d144aba3a614fa099c2110266072a202c535100a4eac3a484ab080952e623384628403080496954718dee077c1ba5419829a57329f4c0ad25214f662879288a6c3083c2119276a6330bcc2c788d69197082c46552e986564bea965c2f12bb94a0e2f284232ad949d62d0918ca4ab0b6c16c86f728e148e618e81dd2e4a0c7a05bc7212521018e00b8217016e018c9c792c1263102de00b80eb247202dc960521d8b1e3d1a909c7272521479e0fe850f02c2533254ac0171529473e00b91cea20317f4a7f4923a6c2300a490c9251242130449150a58af647b282fc63d000e1972826c02b0ad243727efc0170dfe57643524f47841e108c2f288d6938b070421641c9938a0722718d67f1e3538be33685869897005c35b86bb2c0131067178e770c863a82478c5ad11d7009486d48e988fe11b485248e788f611e423490a691cb141c288850d1895238e42c921c91c3080c10081ff1285237e27d84f50d6214aa46ec01703de02fc061961502e9236e215918c91af1c9494148d5841a10a497448d38e5e48ea462c72f27d122fe3989674916b20f4965889a91631c0437146538ce20b7a328c6530ca2479a457c6ff0dc520ce02a862e8e771cec02e443b840e55ca1b5c721087620cc3ee836a911b44049ec455b902621ecabe45598ac2506444644cbadf64a9a1fdc73324a90e261968e30870f158489d438387f621ea00bc3830712005c1c3971b0996156c24a85588ab7132c1c3971b2972156a265c389070e005cb8d94b9070622c447884cb092a23821c3c8d7002e0e241c18495070e22bc00b8383071222d4b9c88de916b239c45f88b5002e0e0c1c4850d118a429423f90bc918b22fc45a850d002e0e0c235846d215522fe45788bf0262231446948cb8bca5a12462c3830712482245fc01707060e24099849691673d1c79e84691e7522beba488d4915b413423f846b20bd227e321973e8aab08441c2c1c7003b079c0ba4017803a5cf4ba4801711a9007646b801d0aaa0e14b8d85590ab713244594559ae2a22b22aac4bb098223921c2c8df098e23aa00ec8d7297200742ad85590aaa5d1c46f84c9115d00767ef8c411196235c186889f02620adc00e921f0b1216841c283878976234a1c2d4b9070a0e1c46f88bf116a231447482e524ea5a3446e84212a82105a44fd4b907060e2444f920911bd227eb1a806900a20c347ef8c411196235c27e84bb113e236c1e4869891b70e0c1c28387079616242d088e32bd2525446d85e1082d3f7e1c18389057e484c90488d291b311fc7ef48a98e4a185a00dc7230846179400d401d87060e14b8e83d08037215442396a4802f5c6c00e8017003622a4a5c88d891c35c5447048d991ae133446c48b3898e22caba4c01d002e006c46b84c311515d1eba388e1098622b2ba3c4bb097e22c2ba2c0571e555cf61c183892e794c761aa931d0fb634623e0c7c106315d0e0f68710ae8319c416d573f81fa1ebe18a829d0f5e) (ReplayFast.packedGroup 6 0x1e6e6a780af09b6158c0148d3107261f8c39e8db31b0e1f9c42b805b1bbe4fb41588d688b27046c1e08dcf0792046a1fec4db0236256c1fe859311da0f246f08bb1294e51eca608ae71a2a37e4651827f19de1e6cabf48ed89b614e41c586fb0e12353c47694c11a6252ac6138693093630fc089868300b632c2476cd4f0df614e438486931bda1a0c61f45938a7223b46c188ed09b6256c1fe811b02b6164c67c83c91bc23354a3d8d650ace37e267cccf9023605b41e48d8d0d0e37ea67ccd311855164e0ad8d4f0b261362615c539026a30aa2c9c4db0ac610fc1c583d91b7a47dc2c987e091db1bec38488ed0d2d2ec626d895b07fa378467c947b2982450c6fc8ca30e721f84abf4ae780824a8a091c227024523b617184eb0a720c2c4768d310e7e2eda4adc4eb0df614e4384853b182a256c34b82e306161cfc5d8495b8a7214ec60a811b09d607cc0f28c191b92131c38f8069181a256c5738135041a05d429f830910962ec43ee966887fb14e41fe910d1b06136c08d84eb1a9607cc29c81e50a6e526461f806912da2bd4bb8817517fa04d40988c270a4a11ac6808d9317830bcc5e057718236014429c82e306122f0439093e8a933046c02881f30a7207945fa84c700d22f8c4a6813502ea0b8c184921317494ece1978830a21b14e44768be31a63136c1c58c9c91db119c08d86fb0e121a5c3498301214a0f2426d8dfb19f215a48a19135071916be2758d4b03e6079438485372766522c29044db823613ac6a586fb0a721c2469883bb221a49441e3848d1a9e1a4c26d8dfb11da373a26dcd310b5e44340fb81e509b603b26e4c5390a76372460a45af8df61c24698811b078e1a4c6a7853b293216bc34191f997be25542128c028b5f13ac6a58d310236494424683bb23f2377a26dc2791a62443408d83bb0df614e438483c71a9e1a4c26d8dfb1b9e16bc476cdf10c531a0c47645af9a6213acacc8d4a89b734c408d83c70df61c24349870d221a18a46a7853b09b6182470986831245136e698811b078e1bec38486930e1a44343148d4f077614e429d8c43180e1a0c6ef84db1bda5304a5585af23f3128c703510d878a046a86ac79704a1372629c853b0f8936e62b9884c9acb56246f894a11bf648bc6b64d61806a502a690d1f9079925ce25189729993057c91747578a7214dc3ab4cbd9b4a52846b04c9d89d6352c1ec8c851b9233942358bfd1c0d32161ec84eb1a9611fc2368cc917fa36e2631c5390a6e356cbb8863d0c76348208dc70902361bec34b853918c6360a116c1f30df6079438482b7057e08b2639c85b10f931ae31e82c52296443486a4c63823607cc0f2817897ff0bcc54f411b82360af40f981e502e61bec384869317fd240ea41849a8237046c15e81f303ca05cc5ff411b85721c0c0f682b10642162415e82e303ca0c34185890318c631ac0e38d2b2abe046a635c4eb1a961c0c37d853704f21b8463584670a4131ae386826d04f21c0c29b853b22f2171c33f97430c6a5dc2481c4eb1a961c343818709120609e41369251298212342e3898b8c9e5d0a481c4eb1a961c0c0f281ed0e1214dc0e3890324a21234293864f0bb65d0a481c4eb1a961c0c37d85370cad046e631867f1316151463983930fce215c6358d791206321407c811a98d7151431e8661197a31ac0af947498e7372431e8d649317318c33f87090a7631ccbba8cc9193a057c0d389871326262c4628f4713295dd68cb8d79120632c4bb9c0f9034e0e3a639cc73232e3212bb8cd31232e356a684d4a11a115cc6015973092075dc46724901920624042608904aee30af46ce50f387f243ca57bcaf716015dbe88f87e101e203e431e914b0ad2447ca5887e705de5032631d76f00560094631576f9992008c639505f8ad20b1482f576b8a7214ecbb554af805652babb6c16123ed5dae2bc83b4a80f128cbb0940727795da6a418dd2a89310fca24576784da442abb2c551254928e62808a38aec700ac921438f80560e3abb0c4a322854cc60669330a26716b48994d6b8a7214dc6b594831bc935de29c85371aee520c7024d458cbe152c8cc4d219a8a3482a08c01908c936ae07c8d789ae736ac9db8d6098670bcca084be59866303a511cd6b1ada0fe46b445059ae6128c6b444eb89d60d3c1a6976089d713ac27e81e503da141451197608a0b1c0c37d86e289d713ac5f285049a8b520c6a2552faa5e298a4a7c9570a02253a50ecae30a022b6a282c537143a2fe4602850517cd46068c089f509922f8a5ffc5391b052f9627e87030df60d443714a1d943a142c27f8bfe943b2fb42808be493ef28744fb57618a6e5d7ebae8c0517f2142453c575da9e229fc2808a76a9e3140c2878bfe89d714dc275896392c61434a78496394ee13fc53944eb94f2258c5f3449d89d61272a3ad475130a0cac4c3575ba38e4d2aa5ec4c3084652f2500c013010e01ac0b78a00986710942138c32aeb304d4b1a56e98e561774aa2862eaa235ba4a888af1099226ba5aec35d0e6657da596d2af18ed280e5968bb315d258fc5ae47c58f8a281c2608a028f8b130c3e257578c7a159436585ad0cbe21ecbaad0ff01e22e5aba9c0bf01864d62446d3bf04922232ba8c15d278911d607d847508895d3e42b847f0cbd1a063ec88730e2e179c214960b275a1a0430b574d8ae6)) (q (ReplayFast.packedGroup 6 0x7940f683750a76280c69286871ab507b601a82bf04ee338a0d0c03509b606840f6948d191107b60f68229806a32ea0f6c4eb1a9614dc2338b948343068426d81ed0ace15a413c8e1283db00d426c81ed02362b9c38681f72ecd07b608d83c1006a0b1c11481ed19990b1e01a81ed196508a601a857304f209b413a822903da33946718cb7198a5d5c3ab422984ea09b413c803509b60dec0f68ce3196e339462e8cc483db13ac6a581c10e061bec29b827904ea195a0d0c035023613ac6a581f30e1232245fe8ca718760af41e08c93056e328465882dd1922429464582c512e500d66ad8475006a136c2b4802b09160e4c3f087ed0e7214ec08d843f0782044c0068537034208a46bb8d6928f235ac163921b094a33b42dd857b0aba18d4a91867f03d906863f687390a76046c21f83c1001a14e429b8295290635dc6e994791ad60b1c90d84a519f616ec852857b0546157201ac4db0ad200ac24583930fc21fb408d843f078214e429b81a108ea00d411482c729825212163c00d084214e429b8d6b1a16288c1fc97688453136c2b4802b09160e4c3f388570fc203c43f5863d245e03e4200952306b2358201ac1a109b615a4015848b07261f9c42b87eb0ef21f8407884eb006a18f491780f910ea0a7432f81fd267d00d623a84db0ad200ac24583930fce215c3f087ed0e72046c21f83c1001a1294a538d6b0b560b1c32f8549006a0fe41ef8009074106860d083fd04521494163c475058d149626d83d98ad200ac24583930fce215c32f854b21b50b1e2758d4b0a6e1b043658cbd069a149a114c21f09b615a4015848b07261f9c42b87eb0ef21f8407883d90a5a18f491780f9080221d4163829d0cbe07f41ac8229033a4b5c86294430f8511d626d85690056122c1c987e1102618ecac4863908e90ff60d084db0ad200ac24583930fce215c3f587790fc203c408d843f078200341fe80350ff2230485282c3229635aca5384a59a12345a0d0c4db0ad200ac24583930fca21943f587630fc203c439c90ff0a76046c21f83c10b12044c006838b09d6352c29c852d0a6e16b403991ad225e33bc86d83570d461814305809b012e09fc05586c1033606840ce9495084e2b9c2928c15268a00d424d914b25b25284676443f8a9a51ec1eb800d09b600ac6a7933d0fca21942b1843f1c261294328c609225d10fe6a7879b0d061534a3d800d09b600ac6a7933d0fc61cf42b1843f0b22548c304863d1aed153600684db0056353c99e87e30e7a158c21f854d0ca237ac30485910d0637b2328c54d001a136c0158d4f267a1f944328d811aa9153626d802b1a9e4cf43f587631a7209e4647827700ea592469543d987b21f7c26d43d98fd61de42a686510cfe136c0158113071607cc29c81e507b21e640ad8175023e0ac46d546518fc61cf426d86511a9e10fc8e5465195c2168429d8ad5001915363f1873d0fce215c3f587790fc21ce400684db0a7615a4476803512b60ff42a686510b422b52328c11b001a1c340fb85370a761944a3c826f22162b9c69c921b19d507b638185a32a1e07b2328c4db0a7235dc3cc839b82b648ba0f6c4eb1a9607940f6853704f209dc1cd454d92b6136c2b487e510ca15342a3856b0a92173ca9186010cfe168a2a6c4db091600ac1c5837b0f1e152c2a690db0ca2318a3c7c5c909b615a43f587790fce215c4ad83fd0fc61cf4476803509161f843c7873909d614b429b95230cbe19fc38a86c3117a16ac2d385ad12c22304997905b22860d6c33288550fa213742608afa92c30034210870d0df618bc71548c199ee529c67348bd8fca21943f0800d09b60dec29d85cf109a22f421188c092b71f8c39e88ed006a00346a78da70fc21fb46aa800d0a6e14eca3c8d3907f2342c1378d0691db136c2b4811b296a010cbb5856b21ee353a01acc5909b6122c2b487e710ae1fac3bc87e101e200ac1fe8dd3294235a431e922f006a502ca91479b89b611cc2b18dbd0fd61f9c3bc885707fb136c245802b02260e2c2758d4b0a6e10e488e957d093631fa057c029232d003608d800d079202bc1fe84a31be202bc1fe84db09d6352c5fe94a11bf635b466a863d245e18e626295228b271774315401b89365972006cd4f015e0ff425384a309b60e2c26c83d91b7a1fac3f387e30ef2215c39e800d0b26136c1c584d907b200ac61d8d4f0ac61bec38486930036381ca508d7901f2047cbb68121098a1e6c6ce401b89b60e2c1ec802b0ac614b429b853b0d06548c9f694490c7218d4476849b18b652fc6098c351862006c92148ed89b60e2c1ec802b0a7214dca50846501e65db40908d5f0f37069c15c8d728b27329ca508cb127da3242006c4db071613641ec8d4f015e36f43f1873d1876158c21f8399023607cc0f2879b02ea164c1e593fb01c247f4006459389b60e2c1ec80af1b7a1f8c39e83fd1b1a164c3608961263e36723cdc4db071613641ec8d4f015e36f43f1873d07fa0e6438186fb04f20ae437083cb0b27136c1c583d90056158c21f811b09d6352c29b96130a4e18040cd8591098a490a057c4db0236164c6a78563015e1e6c6e78d311942584c26c860100560e4c3f1873d2892377a3cdc11b077e34fa057c5931a9e02bc26d8563023600a402d8d3107261f9c3f188570e7a36cc3cd83bf1b1a0ac46fd93ed1ad9) (q (ReplayFast.packedGroup 6 0x5392862d475133141d639586e090671cac41950638ac6416e2af8fe4a0a32f9c39f8ba29fd705840b18e2692330bdc17789189e53349416e4e139a4a4ae2703c1ef2dc9381624f93410a4d2d6e69282e096a32d545a88b5b167e293cb91892a9bf7122ca584df98b8e15726f8c44d0965192e66184590c9537b6aaa85269bd71aec35b97429bcb26ec59a8b3a957b2af43518b029bc304d40d044b9897259726efc49b241227ca6eec081083d374e275849a9ab715e4aff41f386be07b40f98d5a9b9f171c4064dc9825e007a6d5c6ff1b5536ceaf786929b57171c6924da7abde23126d2c0470769367627591de979b1cbc5e640e783c607d407341c98dea5a120d0c1c90341366636a82389b2b038c06d81e49b2734940f64d8d808a08fa658c013196136268c08be69b0f4d2421b4d7980565332157c2df055e0b826bbc66707a135cea8d801e9adb0d8c0f682911a4a160c11f4d6b9462459c55c4d698cce0f2a6b2c2e715693586a2089b0925b121c45948ff928223fc173892c9abf16dc6adc6b70ab9355697e86770ab9353e4f98bb709862ee26a5c3ad0b0d34fe2128ba09a730f441ea84312445259610488fa911b1a14446495992b2108c4b24bbb8d72538a5afc10923bd283e5dd8a0f05ce2d7a61bcc371a62121c24490509a63413c2459062986f443c79484851e5930d661a8c370a1e2a22695c481090611f48554d258cf219d42ae4901a7f2240268bc6b92c5213e24e5c665139534261ea8d0907a134562dd855c9a1704449104d09874e10da0b8c1e103de1e440b84d078d5a32ca67dc2a9058133e60f181f501dd3396672868b0d0e425a67bc211038d33b637e870f0c5533aea48812099cf0dc41b981e125e933968258683208d08be342822e99c747548d94cd599661bfcb774cd18d0600d2666c37d06fe41d2662c72b2b6e1b8216ac58305a932f6395955b0c5532eeab48e7885af089412a83fd05ae18e42ae4cb791be148a659c7290dc132c600a95c2994f07840e54ca3846a007a565cacb15a132860de81b703c910fe21f914d0a4132763a991190239324e93784368cab25544a5865512ad3246399922c991f05640f24c8584221ef22b7c56f190915066e286830a821f8a645d5ef03ed322620f8436990b158c8b14c7f82de059c0f24c73843603b2120c2cf048131969b283228c631cbc92d863098c757bca374c5d854a007a62dd30b03c93166081801e98971b243678fd88dbf1ab436f4775a1c21dd261dcbfd05bd30c6af78c2b80aa07da60ac1e303ea03b2609c08d003d13ce35c84f297fb1bdc383862e9763009c3bb876122ad25860b08960972b4e546cd4b5da1ce12ca57bc825099d2bae1be83811fd5288e04480850949280e15882b92a111d669fe963b0eb102660d3802728c602622cdc0150026166c6254a01826a0b024d4d51906d91e3e17282270f1d25ce03a81a9004e026ca30811c92c30b1489c495b8d7213e2476c6b1033123060768cfd02224e420d7c5ad035d22f60c98891831e007a2a0c73d0a811c560b281690a0a1c5405281b3058d21d60a7811090ab146c87147c386c2052c0f2479ba8ee54323c8c12724411e3e127949f22a11d5e40692008e2b141496780a48e2305340ba470da4420a4a36ac049008a07922fac1e922ee434c2fa841c833b123ca4340378ad200a431e837d01f2122c88f922f0d3a1f843f381fd232e0674078885722960a7432f81410d461c5436a889110da58ec01b87868e13009499847038ac243ba117c561045d1bee9c5814f08c91ba616185e88d3b122c43a879119b9197604381e4801b00345ae4047801a011a32bc00d264515f6006857c8c8f00345004639801a5bfa277c00d09dd16be00697008a9b0034b82453b801a4f1a29cc00d2d0d14de00693a08a5b0034aba4525801a57d2282c00d29f513ae00695f689b70034ad644d9801a5812252c00d224111d60068c64887f003434e43fd801a191a084c00d02110e860069324858f00348fd422d801a47a2114c00d0dd107e6006918e83ef00348c941f3801a453a07fc00d01fd07b6006871083cb00340fc41a195ee2bc208dc11b03422bb42618aea83431324ad5411b934e26a425d89aa80b757bc34b4005801e001404b40358ac231cc32e400d823600d40d0805b0782136c014838b09d6352c0068ccd17fa0af415b8dd31b0e32746ef8d690c8607ca006c4db0716079464e800c83cb079426d81a1005207b48ce87e10e72046c01a805b078213ac6a582292ec2450c3ab8bfd056e1412006c1e509b6068401481ed001a46743f0881321fe1fe42758d4b07c207dc5fe82bf1bca3694a5393c11a2d07de11184db034200a40f6800d233a1f843fc8567006a0dec6688cb319ca529c2b9863d1b2a32da0f2c11b006a068402d81ed0b92023c006842103ee079402089610b5e03b40354229806a32cc15b8cec83db046c01a81a100b60f0426d84eb1a961bec384822917fa07b47028ddd08d6128c15e8d990d2e384c1168687185507b629d853709d6352ca3c822917fa046c01a81a100b60f0426d8029001a10841c582bd056e07b451183a107f2374c6ef8d870c860b1a1d0c4db034200a41c58ded1b1218f4163cc8503e71a1c8cb41ed823600d40d0805b0e1a08a413781f722162b9c0f982bd0e120adc16e86fb0d2e) (ReplayFast.packedGroup 6 0x2cb46c1410b803e4e44b8a40e3969210d4a2780e32afa1764a6d806304f64aac08540e3aafa1764a6d806304f6038c085cae716b5038eabe86210c360f042ec85dd29b60f1c13d836126b6486405c82331ada157432486b90a4a149c24a965c81b7114cb2e4063925a434c167806304f60d8433880a301b6027c87280e303ca042c960914d0e5e187c2cd81ec925b018c39782cf04f6526431748c39b2a038417f91aa80c710d413d88c30542018a238c471125a429a461c43521a609ec15092c1005a0b3c15888c3053e59ac05196e9056e09b413a889d2ad20b3c063860120923c9c8258e791efe008c2b2912f10d21d5465d80589877126492848c3813e43941b080e1118630ea9c7c2f5145d0fb61f683ef0aa24c86009823ca1a710d415882cf04f6536c0758bfd0c5a0b7c57380412516097c9bc49a795e22b2417a89a6859f0b3c13d85d91a4a0a8415192c12c0617b411b859d0762161a631c61b0c4215ec8ab48c381be0364020932103c90b3e13d82cf042e052c2ec8d250bba0d84a4482ff05420a7cb0185ed254e018c11b862503da1afc461938f21a50b3e13d85d9059e5a146319630ad0b176469283610c36188431183fd29b6580c2bd82deac6310d413d82a32c060b3c2ec8d2529b60b7c2c2938104f5584e17982f1137d281e17982f1140d453e8a782f105ee2f2ab02cacd16020bd44d542d18b3a580a167c27b059e0b442ec95f59a4a2c5aadec52b0a4e13a424d532f975229e45c1932f1805562638f8bd2a9f313ec2cc895aa643042c96052e389f612344ad51ad89d612d2556caf1155a2b228a0c34f1965319613a8d0690674ee4645427b84f61774419475984da4a2a13dd58904f646b4b3591410c3e4b8c3ac827b2282186c13a861f235a53e46325141a28210d48d6966b2b124b8ea7c8896a2ef1e64a889201096a0ebc9715141886a56f431786fd0eb2027c8d69321042e5834870914101b245da990d5bd2bea319613d859d17fa1d641369589014646b4b358fb52c0a4c846329568ac0b027c1e095f7a402360aafac2750eb153e603494f8ab8f4e840f255bd84f21d62a3ac10b03c943161789475218956b612a824318cd1d663ac8b489ad735ac57155ab93f2275c4ff916713111d6613d95890eb210d4abed44f2af91d662ec827b0c46305430d94db0c4246b402d83c1264a513c6c140fd81fa1d62ad2c9e105ca271aac4c5a104f5272617882e5139156065f18beb09822f9aabec3c117fa536cad855558c422b0e2ec805a84f745ecabe8ac32b1209ec13984350392555213dd58101c209ec13981c9063e0c8c085959580ca4b02ac4cac322f609bc21a81c919fa552aabec337158551662ec8c6295872b0c8bd4a4d94da0bb45264ac384f245ec5618b4895a73d441228fd4958709dc5698ac2a6530534a2c930895872b0c8d6966b2652513cb3595759f6a55a652d8b87099a5332a2cc70b26492ade55b956895a710d48e749ef95a627ba862c2f1218a277a6b2cd6513612b0e8d69458956f2adc1978329158555a652095a5145d55569908322aa330a9418e42a7854e0c7aa84c6e72b8e148a419c435106553ee15e9746a9cb149c24790ef8d72193a276c4ed0a4d170e2ab85c321de07b2a71d0e709695336a3a89fea90b52148da54c1889213d26fcc5ed1bf14c3610489e083a713f4bae81d3297d2d3658c8227169946b69868217086a01a4a6e91ad00c5512e08492c0a1ef43dc24f530da8964c3418844e78a56139c24d54bfa97e1652862c329218952fe285850d14fd52d6ade9514a957027431546938e5e0274349862b0cd619b4b0154a78ce2577aa50d419029a0f040bc52fd8cde5bba2ebc72b0bae1ab497e5499854617b26aacd5503d95246397970ea91b053496654858dfe3552a3dd5ef0d49518e04483eea8c30f1c24f5459886a18c62d08630a8971cbc21a85a12da1512695783cea8870ea46a95173a2e644ba6e7c6ff1b9d5086093801ea31f04d492846118ace18442e744ef844a08ec116c255045912760f684ef09d612748c74b2d965a5082a20cf6d1f9e3d447e590fd1f99073698581cca81758a427a41938aa6064c276801f031e1da29fdc1e7011a439229dd30b0a75064e0ca81930d7d4fe61b090e5003e079408582e0a78f007ca268060a74358a44084ad395a60bac5a753659de63d4ca918f5aa67f26ac56682e7155d26ee4dd82271399323e1638c8ea67b089c9364963853e528a283c96317f22f9c2838a78a663143456b532f8e423702992c5252bfe1572991c5630efe0e3297ac6770b0d37c60a88df09a9719dc6a552d78be656523cecec91fba400c78b8fa90f3a3ff2549ca3f14560ba451744ff89fe2a4a921c6f728b12c5e58b82dea45b03fc084849aa437512c5f551fba1ca438418840378f3a00da8f4c0232ea1472e17b82f114d946b60938172a3270ebc00f50fd8b6601e41fc90fd2435463e2e086bea2ef438400f80ff02e93e7e7848f7d1f1a48bc7cf4f5f806600c47af5163806201628abc3610aba34941fe94de885f0fe4a1b9631085d453e59c89e8a29b0c045e6469b8ce20c0434d41578cf6055c16f82b12841426684c90711e6a48bc8125121893613948c4511d9faa39441238f50a21f0ad415c82dca21b3f8c7d7922f1e3943deb88849aa1df15dc33e50d3842e)))) (q (q (ReplayFast.packedGroup 6 0x29f29b0c76904594d4e8fe9248a5573f747d490030d3a3c5a92ccbeb15ae163c5f451e9898a2f8a2ccd1330b320f248f485a329b6356c6c151e9a26616642d1857b0af20f24b2d94cf23d24704137806b007a107444e83f108b5166695588970b3249641e28cfd077647a4899826f04ee4d148e78f4f1f863ed47b58fb91f7a47d487e938d279e3eea92cc599018e47a413792ab112e49629a2d3b100824ebc05c828ea55716648f492ab1b06446cb2a96ed043d4c76119855c8b3347a489991c10b320eec1e2806b008200f413782772556225c7dc8f4f1f7a3dac87e8fbb279e5134b32888b2a4e1072955d3431b050b6687282d88b3347a4899889d1d823edc7e1856300520e443f087eb0e721d8c13791fd00d63dac13b8f4f008601cc9e18fb51f7259240cd91f5035a450cbb08f0d054e3f0425085991f7d4a2e2dd85dea4f33fbc7ac92791ffd4a16a3e858f170d49e67ba90fd1fed49ae4a9858f12a949062c78a5ea3eb2e1ca3e858f25a147a618883611b0631dc33d83bb23d247d402a854d057a4866aaf849f243547d6188867b140547a61888d830cf644cc1b091838e6a18e42ef517ba55e16148be514f87764e028a6d381062144ce00683c922661cbca5591330e5e00341e485d91b651dfe2b1877f072544ce8998063001a0f248e0806b002a45349cd8063001a47041df95f6a29b18746c18d4b1986580a899c06323f944b61a083108f1743dcb2e45b38b661e2a890c1df038d434e23b91e889c7140c27148dd83c223727a5c2071e951a76015869c8097146c025504d89164132858c48b2b95427e2ab94f48d6f56b469142a78d6e0a9a84cc4272509018635a8060845b089411650718b0607b281fc53326893e7e284931c84030cbc1004f7f8b725a0a7b2c47727893d2e2f396889e5b17949b04ddf8e3a49e246dc43111b50da610183689adb52cc63b40b1841a02c22dac32d26a5136e2da84da9a6334c42128bdf099a27c2698c8fd099a255268bc93f1a7e2ea2658c1bd036e195a00bd6030bda161a006c0170bb2369c0064c379626592c562479d8ac20c54b7d400d8f3a005c2ec8063238201ac15e804318660034b5795f6801b1ccc1ae861b0b3a0f1cb018dd3001a48246ef8be7099a2faa619c3111a4a280a575c3cb008601aa501c311238247f48fd8b168f3b005c2ec806323821e741dd83c70c6201acb578d0300820fc4964827704de59bc44b845a8f3b5ad40318631002e17648e0826f23fa01ac9248d0300860fc41e5845b0c42186c2ce84a5a2ae225a22dcfb91f7a3eec7a790fd1ed509a617b8944843f449411994ac810f077cad84017add218b42ce8bfd2b5e005c15b82bf1efe019c0b48165024e528c00f95fb275235b413e8083010e09a461984a4802f18b42ce95af1efe019c575801704da09d410f82b102de059c22d8d6d003e5c340318d6d0149116e29580a12616007c290811109ca116c6fc421f802e2bac5fe862d19622b9c7bf96432d860f0498485a104ea09b4ac7821e802f2bac5fe862d19622b9c7bf96432d860f041e385a100c6005c13e8327056a0ae41a68e071a3614ac3ce958f186d1e763ce845f97ce2f54212894a802f2bac5fe862d19622b9c7bf96432d860f049848067078e1674ad7826b1a6205bcb27852b1e8a482400b8d1708be44b400c810d0aae280a00bc5c52742005a695cd2b2db934c6316859d0b42381c68d8ef50a5617547a28d172b1e141c6988f2c9e8b238c5394ef5842248443ba4aeb97fa18b46588ae71efe590c1e0930900ce0f1c2ce95af15d609d413690a70562126c8c48ef51bf2114c6f68f438142007a77ac49b2312119c0ad86010a26020489093dd2d9e03cc1f785a503360fdc01dcf430c220dec84c8f9f04423d9477a8f251e963d1431e856900765d327b2d1f7023a15142b4876f2eaa40fa7a1d07121623d9408e8f231e865d5c77d4f658ede1dcc39c88652c0e3d9496c909ea1633e0c7ae8f3120d2406c8398221023a0df42b9863d0aca49aa838d0711e8242c47c6902b0c7a460c57f4aeb97fa18b46588ae71efe590c03383c70b3a462424d8aeb04fa36540b7964f26ee007c1338ded0ab92bae31683c709363dfc8c4859d2b5e09ac1a68aeb1bda37e2575d6cf2311087e160846115d63d3c7dc8fc71f8a3efc7b58fb5043e15cc2b286cb0c7644ca853c49b05824f44a3b94828ff33b047de8fb71f723f143fc8fba9eff18b4031806b17fa0f0400992010b42360a6cac26b05824f4413294ac996318b41e383c10b3a16845fe80630be632c4b22933b00d600640a393091b2a4294b4d916b22221574136826b04ba07a40f082a926fa044422995811e6e3c9e5c384c714b5365617f93789adb53f42828c338dfa18ba5a2cc33168a0bb45de4d6b8e6647d265dd6c51759191e041864696b74294461d1110eb31e44703469b8936127c28d84648a4b35ac56e42cfa28a569213dd24127f1018e167827b00c61cbc34d42cf8b42018a071c3012ca5018e071827b06c20b3c0a588c304f60b3c03187590bb214923acc2cf04f6018c5fe94a2859f09ec03182cf0eb2038a5a4cbaf0a1e298a496d0e505b9166e8a79604886b13ec27c848d0a55038e21a80e30bb209ec03185259a4a528a071c43504f6038c031939b294510d6071806304f645ec137928b059f) (q (ReplayFast.packedGroup 6 0x27413e830b22660f147188bb10c1a031c8e78cfd18720c8421790cd0c12296c3ce88c10a7a1234806442f953a3b0c7e5842f0baa3f32306c0db0cfe00dc15882b9057a218c2e783c517620eec04e830b06020b8c8998051238247bc03591fd2b8600f420e860c97633f3c7648fff1e2e400c7d481a71d7d183613e8abb0cfe218c702860d1d9e3c7480a8faf034e2ec42b28d689d7f157c75f48639da23f5c78f81a710c53afe5d88d689c0b3f547e690cd0b561662431d0131da2405c78f8fb1176215846b445cfaabe38bca938c3320c638122ccc55f0b9e219c43188570e7a16642b885909c6319bcae6920129b647026b4c883276d330e8528d6895772aec6cd4c73a88a33fc6cd4b5996522c9426689b681b70ae406d8ac705fa00dc13e83c507760f1c6c18c73238247bc8738cc3241a48145ac90151faa3ffc8098fef1d9e3fdc2b286cb21e531cea6d93a3233d2d666c183c5077644cc02892512dc23734a348df10b1e2d6460189fd041231cc8fe806b24d64d7c01e8f2b29ea2ca2639d39118e52b1e8a783109183405478e8fd520263b3c7b3900681b70ae415882bd01b600dcaaf88c10792549c8318ac718661a0c702ccf5110619849db86cb1f6133d63f4838d1d8a3c44674c1a7176130ce7698f211f665dcc7f34ac79fb21a0c71748c1a266486456391a329b6086c63991cf11824ddc9c84ac7a38201ac02183cb2cb6280e3ab8d828467069c34e40db862200dc15c80db077e4e0206dc31105860af413e82b122665814501806529b6036c59682332cb62b9cafa4233aa4e4c44a9040dba9b633f4130825f1a4a007c58b88750466157432580da94070c44501806b18661c1c33c867b008600f4b2d841d29dd2aee67f83f49557182478b90030906581a554c5530b4526964d28aab05ce2b1a4cfc99f065626c2419cfc71e1a122c7db410b95462b1456f89a31e962aa2076cabb15920cac57940dd859e569a01bc0ed006e22fc06e83c70d31037606e80ed006e44cc34c972f2a820f041e4859f187233f4a6d827704de473c191928f15ce194c08585571066177a647cec11f8e3edc50780ae821709bc13b91dd0aba16e4a20845b02164b424e4cba313922b5a60ad0cb086d23fe5f3894b08522fa206ec0ed006e550434c913307820f242c4805101ba2b9c60a806b007e00f432995cd083a23fcb559351141d2b9667a95c8941f49ec7e348ff823623fc5078d4f139257a45724c1581da00dc34c867f079244cc1e0954101ba2b9c233827704de01ac01f803d0ca6573420e90a7056e03949a88fdd20063ea482f8f5682174d448a294cd1f9d03967608fc71f6e4adc7d040dd84de4d4a04cc0552a9900de0768301006e09bc9a2924905620af413b8065061644cc04c83bb078e0f1404e8cfd29b6473c61c8a67279e042c0889251091a238c53d8a3114c6293c5388a4519d229e204cc0ed006e09bc15e80652266557c04c83c107921a3c3488c1529b612dc31c97431b12305424d8dd308a601549e7810a81330af4aaf80ed060200dc1379345249209dc032830b0b9244cc04c8421077e039406e964f2ad64fc424f849b14ce0424ade8e05191d026604e827705620af4a93867f1c5e557c137830b19fa473cb02831d14ce2a7455b8a5b0b1a108c9e78ebf018e474c0858a6501e638c476380991d893b1e1c6838f0fc2069c19490ff235e3b1a718cf152a3e3c2a717cfc91fb23c3c8d38fa28f3b296ca5e89f284a3043c9e88263003d00de01b83c9077e03b4899809d23fa01ac717803d04a2155cad185de84a315742dc8c88806f470407683010cfe1724899879d07820f1c2cf90a50d1e1a4413b806b057a0ac41378037249200f4aaf82510bb657648ee86e30c9e18d466c84190bfe13ac6468d57015e34b2128d55f1d7e5814a0a8e308237046c6a78c2904a25804a4f95729c635d0c9e784db04aa34cc87e8d3699eb11fc23d8fe08f3b03b43ce8a678bb651ea3ced133282e1e7252cca5915160cac533479da2664a2c076830123da0c2c171913300a209dc03582bd0562492402193cf013a105c3ce9278929359fc718848320211e762ef85a50c1a3dc47f490031f523c5c67a8fcf06fa1e72306d50712921c9c3068c00ac0f3d5c7f48fa9280e3fea4a4cad52a0e58041b687d70f2e092c4a4942f044e2d5c8ba8b54929324ac4a98949124e33a44a855fb83c6071aab5cb1f17d22e8c5a98f4b13e54d4656a91452cf916667798f5b27da3d32076c59926a24e1c2cc827726a2467c37b936904de03b406e9133077e4f3c6c184b72ad64802076c59904ee4d449b482b1057a086ca6d91cf01da2304afd9390ac0b52647e75527aa4e3f52afdd37711c629f4ae5c9892b5b133453c55a5a7a20b02abed59f1f861a0c7e355279d9e3c740d38fe31f5e405434e8f1c9d7f3afc77b8f692ee63dbaa7ec783083953d68e38290a9673b140138f10a6a309bc9a854ab95be24742148adc806f34f44008d271f963c3c7ec8fa3006e3f22a4ccec91e2e069c9555351a3de47042cc913323fa01ac021803f007a4d446c1920d198647729a8d6632a9a4f3c20f8437079649e46c18dcd2dc24804259858f0dee56644918c0b068e4d447fe544f8bca29929fcca7b14e2108c53c53c5adda4a3c02a85dea7870bd458253b1a6b64cea9beca7b0b1e) (ReplayFast.packedGroup 6 0x25e5ce92ae803700dc61480df012e452401b8c2900360eec0838d69013e364a083c2fd012f00dc61480d901be019400d83bb158e40146d58e05112e3ee47a792512582119c0848107012e3efa702c191258136ae5639005006e30a46d58dbd84da4d126d5c0371852037c06c80652582041c04f90ed125a1c1c33c92a50b9e4a3a614c03700d64f9400d8c2923820eec1a38d938dee57da614c01b078a2b1c006806b007a01048e083bb1852225c7024c29a5921c1c20e8d931c09308e3838daa958f2b1c00d4a15ad7602922b6c97b18a21094611401b8ada019400d8c29142a4e1c44b803701b2037c691882c9853006c01b856d01b2037c0328a1506220d744164a15803600dc2b680d901be01941b0882d81fe4b0213dc02b2489006e2b6827b270e00dc2b6806504f60bf46b4835d01be036496081090dee027ca71801a8ca3404c50a8fae820f041ca3a44af895e0f2a13dc0370ada036406f806501c209ec80292c1021220b444b8f0d1f863edc7de8e350056158c1c987e504f209b44328fc50ca23daa416d2c1013e4de40c887070cf24a94136928e84f715b401b809f0146036406f806501c2018c1888361057247ec96081e50d2a0424150818f223644b41368dbd288e4e8413d938b105a170437b9641185259726decdbd23ea3ebc7fb8f75113e401a896c279006d36f67e790cd188515b601b806b0ada0d745758dbca14f0bac5b64dbd8ada00dc0358dbd2d764f926dec56d1b7a0d7401b806b007e470405292f9068e32c421b86f7093e462cb2e4dbd806e15b4158806b27ca0034035803d0086066c1a392ab0df21074119456d8ada00dc0358dbd15d640161b088971a4536f62b6803700d60c441b08aeba7ca2aae0d981b90cad15b6555803700d6010402191ef15d6225c4198f4f1e1a3f0c7dc8fb70ae20df46de87e10e725d848a18fbf094209e47e2827504da3dac2b68635214e477a575caab006e01ac020803f23de470416f93430e0e09e4136955f2afa36ac8998bea95572bac01b806b00860c4463b803f008220b401e91ef05722c5c13c86f70dfe1c1c9cd86e1155522ce7878fc91fb21a747d14471a00a22cc244847098530d8400c8109225a125a217c42f185144ce24d849f2d061394a54512d86c2439434a81e5030e149a886c4e908c943ee293849ea1e75a0c24d855707ca1192858c5bd0b8207e4b2d505fad9a127a542ca87121a10a4542423397ba08ca155c2ab05c14136a59900d805600a47574bdda2ea254c2128bdc8673084c19c4fe19642130c5924f4d820655827a5cded09353b1eac68adc9d8b173c9574ebf91fa27ec21489f89c6310a44a684c311f9186630c9324917f0bf445f4e059f7a3736abe935e9b27225c4d281571ffe3d5c12287989ae7069c8584d69862244b48cf4d658e521b8a67ec3611b2533d617882e513a5335600c91de991f1ca402d4c6dabde5bba61ecc070a4d2f265e48c7298674f5cb2e4c07ac5213e40468d7297635c249824acf8bb6349455dc0550a992aaeb2e8437093e1a6cb67841e943f127cb2e4903920614a250ad0151faa5d5c7ba451d8a3a073a45fd2c924aa1bdc15a837290c735944f747f99972347c245976e8b9f098498e4379869e335206dc67126f1021e55c8ac506562b8a01bc08701b60f1c34c8037010e0eec06d8d8306820dcc6b386f723824802072c0e5135a4f0c56740e5a62e598201bd133006e036c04383c5078e55f42e74087810e0f2406d869901b61fe443187070df247ac1bc8373238247f40ef82bf056a45dcaaf957d01ca222644488be90c7036c3fc9387010e0efc06d87f9226601ac01f803d10c522261228888917f3c7480a8161221922267a68f531de641347ad4863ac1e10dc6c1841f23161bdc1a38373057e5b3c90c47f9810e036c01b913300a20f241df8699113a5b847e28ec11f6e3f0c7dc80291b9a31b42b383910b1e1f846018bad0e7245448a18888812f501c7d04087810e1be406d9675010e025c06d913307e35504a674097810e036c92d803710c5021e04b83f101b644cc1e08341117e168c1b88577010d0fc606d83cb00864e1c035409781b600dc89983f1018e025c1e08c390ff226948008ec91fba00a4abf87eb0ec650fc9fe8ff50baa3dc23fccfc51d823edc3fc80290ace0e442ea87eb23c63daa04bc09701b61a624d2d67d2a0e0bc456a409787e2536c06380db006e44cc431965b0b460f04715857718725aa458b88971f8a3b047db8fb90ff23d3c0148567072223043f087eb1e1a1ce43b190fb2ec2025c7e08fbf00da3362431c89d2afa3f147db8fbd1f86283c64786090a924c8a2e7c89d180e3f147de86091f850fc606d8037226601441f885cf00d647f4021803f007a0f2c329841d0b12218a460c2bf056e2aec13e4863859e24749728ac52bd22692306d3050ba9173e33f8fc51d823edc0148567233a1f9c42b8a0f1f8e039433082b50d963ed21f8c89d2382036c01b913300d6010c01e83cb0ff21074b2d83f0885f10bc50a8a1e885f12fc61e423392a22f6c2138c0081b700dc15c82bd0562036c33f842f078e557c7178c33046615943658cf511061982119ced11fca3c7c1198fb0885f00dc15e842f01b619fc15882b927ce173a2cccaab0b3110be01b80db0cfe0ac415c82bd10c6173c1dd95b52282))) (q (ReplayFast.packedGroup 6 0x26ec33042df85be2edeb5a889c953f0bc417b934e85bf0b7c92882df141e486a16fc2df2dc12a5e54f8c77173a18461308f2e85bf0b7c313861f077a0f0c7e28fb71b061adc233859d0c022a7c2d286109523439c8bb42df85be2ff4548859d0772360c330cc770cc12a465fe83cd255e26ee333804d0be64de449cc01926750b7e16f8bfd0b3a0afc7da8939077212442588d8292730adc7e295af17fa24e47db49698be64d2a49cc56708ce1804308838d0b4a1f942ae88650c9e150c247937e85bf0b7cb70436b8896126a16fcbfd0b3a0b7c2f985ed29da0b7c2f6859d06d60ee427fd4691b050b7e2ce82df22d64d2cb4d826b19f6157216fd6b52dd22ff42ce84ff2592537c16f9533056a077c7c98fb52422533227fc62f00c6360c2158f4f1f7a3e4c69889ba86d73f14ad78bfd08ce3edc6c4856707261f94432856708ce1804308912f0b4a157484f864f1b2a3daa01ec03d12d22edc54b8bcb10a231247cf8c52807b0dac54884ff007a130461a436b8a7a24e41b54bb785e612f45dc4a919522130425d8b8d25122ef2548cbb715222f149ff8b92976f0bcc2638bb692d32f0461f4939884a25a426384bb18310dae86c90c912e2244449c894312ea25b4194836a92e3131c25d897095b32b7456c8ae092d325a421284c11819413e8a08177024e04d42d7850720c2413c740905520ba00942359472a28b148c6ce88de99eb584c4da4a9f8aba203427584b093df569424d424b953e092a0ccc0150331218e4f78cf510c5450e0a68c772bfe08fa8a0c1e303e205e2896c6ff0cd637e2890c3bd191144360f09260a16b5acc49250b389fa1cfa83ac41d01864a8a818d1bf1f79401e19193d09fd7349416f42938bfa0314149491b91ee249417a891a9f273fac8de4f3d856a3ed2797c57b2d1d38be02b89509c5312c4a3884b28f171e2c91291c303d9066600981990da9381669282da9b7b3f9c788946d1f4936aea6f91d68003000402c4d93804a01625b3c02916cd3626012802b1c5135a623f84811e5d353e95783d299633c347db8fc7245e3e8204bc09707a5319665986ff272530b695783cc95ef1f9c3418af698531464a4146618ba212da32dc6610a8a196a357d5eb0d5e1bca612c5012712497441f81d71056498a60fc4332ba12f7e3c1843323a52f5e36a92a2977f446c33384b10966160c2e84b9dacaa08e4957823b02aa57fa5c7c783082d2e2e54b891508522a6a575cab7153a2bac2c7824a91cb55cc1b6951d189d13fe472850b09fd2e166f5831e8497092c5bc832d17a52dcea998891063929665c48baf065229fa4f3c9e714b22efc1968b7295d72adc54e858f153d2aae5c28bab065630224f3ca59065e0ca45c749a5ab6e0d3c83a497792ee0cac49c496b97522e0c1958c0492bf24fc2138ba0905b50bc493479d94b62a7421489088f2f299421289468adb15b43cb8977084e307a3cbc4230852257a32bd62928c519465ef8bd7098a27c22ccc32f1715137e2f385e5148d12fe85a8f932166227c818436786ce362206fc82b01bd10be47e8951098625321b3d18117e212fc4fc424b953e29b208dc1ad034e3cf2083c9e7098227b206fc18109bd00f66168501184900de0f391208037127c886849a801b006c1e483c1001a00f40fa870f083a00dc1ae8d3b134a036615e8d22806f006c01e870b078207c425b8037079207d4387841d011e0f1c64c8d2d06be07ac1ae800d04f209d406c80a32b2a04446c1859f18ca4ddc24f842f1a7632e469484810f3903660fa870f083a00fe1198d3a807b00dc01e80df00d60d9c01b803d01be01ac020801b0782041c0ef95cd079200341e3858900a2557c125967100ca046a01ec01b078e00dc01e803f2b2a03fc0849209020e0f049b8922d1b1100fe01b806b15d6036400d83c1020e01ac01f83c72abe57346c440d9803600dc03583c701b10d9e0dc93e4820f041c01b801b07920034b2d836707821d5cb2e4367813e4702083c037020e037c0358aeb006e037c035801b078e092e24f81bd27c9041e00d8037078e00f4916959500d6195c08381b327c9041e01b801b078e00f4916959500d6036624f8cb127c901961718653139100f60f480d90cad006e01b801b007a037c9c2801b0d3200dc01e80d901be019400d8107276a20b2083c2e312d60eec00d803d006e036406f806501c2018c083867f00a2028c54c809d2b6a5aa461c93b524a209e413a826d05624b0423396a722820c7c08486510932581ca8d8ad52a0e59f48b485a50496454452d836684971f5c3cb824b0b323f84113952092d7006c34c82bd007a006c03280370146036406f80e100c619fc4b5827904ea09b41588e2f2b6a557c8a0831f0ca214ac54e8a5b297e3ff4304900e92d74fc4a25849a807b00dc035803d00361cc41a393e4807b006c34c91c1003600dc052803d276a2aaa01ec0372382029401e83c508420b8c0358043003600fcae6867f011e014415c827904da56d49b3869305624504717955f173a353c21796012ae61f6c3b580d1126b25ac1958934973b4fc4658849e807b003401b806b00860f2c00d803d238202941a6809d083a09b492882790562119c563c2330a6f3f3c8018fa91ee25d5c8004107806e010403580df01b24b0400d81070a6e36f2083c037008201ac6de83010035) (q (ReplayFast.packedGroup 6 0x130c4fd42b38566530a7cfce2b289137fe39f88ed1bfd22c637c88b085670acc84f48af8dee22ba6ffcc01164a37fc53c4f27a7160c42479c8f32af53b0e913947887670ecc97a4e79840a5d1236bca870969192636c86490dad348669083d496db29545b6832d16812b3e1b08ace9bc302348734ddda82e36769e785409b3327b4514832f132d365621b8c138756103c2038c129b1311d42d14c3f841630fa629d415086e2e448f24b3b9676314a6b5cac31a731ab43714cfb8bce2c4a67ad0e505c11c26039870891cf4d8411e451194621444571446b91ce11aa642cc8516762bac23c847b215d32166298aeb218211fc8544b3b88f211ec83948e9829a12d437b8b3a8c33446cb2e44b7844a199c12a84b70dee1862235c8e9215611ac85e4c53a12611fc8364c3f8bce55ea60cc58f0c252eceb4f8a7096d3163c8b24b45831a13d2561c3d515860f4259dc6ff0e0e3552524c8ff14912b0e1d48436921b2a14486410d821a506a544c30d0019136e26d85de83270c7c18e81931abd2a1e37f87070e163552408c5b91021294617f800c8f371e6c9e8440b8b72102cae34a49963e252c5a98beb17d2573c56b490d95122a1c5288a49121a573c51a485196d22cec4288d5c940f24ec194891492c70bcc4cb48ef853e258c37f831e91db2ea44778a788b8317048b442df940e2ecc17b82de81fb089412a823b047236641168013002a23b201ec0fd0e5e2b0c01e45418d7213ea07ec0fd29ae1502556cadd2dfa2b5a549c63b006929365268a928cab2d1455645418a82177401e454181fa35ac2a08c3f0079150601e8c190caa03f46b5860102ee46ac1378277056e150418e8ab69833195407e8d6b2b52306461fc5d9186a563a60ccd6b27364a9cac74a4d949a0bcc1728a54979310c48c64b4fa97e5c1c602491b8d56138a32ac6550c4600f2370c6ad0dc119767618fcf019a394232ac0fd1ad6246c32a8c3f2dd22d3c01e826f04ee1674b0182a70cba52ec60c4655923600f413b85dd206203f40318bc9026a19547e34bc980c62f24310861b07fa0b425a7c34d169d3126870804e8cbb19745154c3fa54e19d42bb960317f930d669292a698331764310861b0b3a580c8a084eb290a06825ffce11063a07a4b8e4b4f826247fa32ec24b17fe0bb45269429169d020e041865c981b1a142b090d2979340c435b891c923709e401e426984d2246a59ec1ad14fd2a7e9bf90670d9a41824e1c9c305e20bac59e49c393aa0b944e1466d8cda44b251ccfd91fae1b247e94a2b9ea2090c72849e380f637724d3c35d200925de4bb894292db022c5e446738b5a50aa252d50f094a237a2f5c1ef27f514e651f82ef14550ff61fe82c0894b1bfc2c3444b8a1e28e207ec03d01fa07ceaaa945881fb00f407e81f307aa0f442108431073225b42ec85eb04ee3494b37889683e7186c310859d0bb209dc137966f22d6129207ec03d01fa0f541e895a90c4a18743cc95110bb217746a593432c0619cc22594d908b207cc24d849503e214e409b94e481fb00f42ce96030c46188430d827904de3edc6918e4f1e9e3ef47608f6b06f613ac1fe8025006246fc7df80fd1f41269690d936b0992131c4fe49a1975a2ea44cfc4cd13c125d69d48c5d063d23ee9d4831f054a0c8c00f81e703d2013a01ec8fb007a0f444b8cd39244a4abc33385f32d7e4cea47dc8fb007a4e6c9538d6b28de563c01e95a911f605dc9cd946f1bc223ec0bb803d273646d408291ab19da443464283d1075e56a46b5946f2b72180409a801f27520afca878bc10a83412c82390410a8239e24b6c79926865ad444b48fb807a0f449cd946f0c5a108421883990bd65b823e2c2ad27a25b7a2f5d46f00c656a4b5a889703220c942f547a9946a2b2457693310e7d17ae2cd889704d259541068a9f0f8a33d405685eb258a202c3d4876d1136090c06a45058a0a029246fc6ad2a1d18464cf89a089b3356c2ae880d23590fae4d38a1113e60bdc5de426987d60bc413443eb91f60bcc48242df940e278a01ec3eb0af600f4308861f09b100f616f8177026a494401e48c197823ed2330d0d912e225b425e8974864b17cc9d8403d85be05dc09a83eb0af65a840bc821103f635ac8a0910d2356018c33082b7057e269460c958f29124ae470991e5187e2ff46068325084210c413e88c104a6237c01e852498330b7c0bb89a5056e0fac2bd91410cc204d4b508179042244348d58601186a522495c85ed23ca30fc37b8bfd181a10c4460852b183130fe2e79270986b0b7c0bb8135024e0fac2bd96a102f208448a0910d23561804333823b079a346c2f992710c4e36742ea91451833237c82743eb8b420faa132c2652a95303638386ff00c634945e5c9bb01490fae16f8177026a49441f54bc19e4e279a1f5c2df07d61c1c95395450e0205dc09881351ad646ac15b82bf0642283eac78a0f1f690fae16f8177056e22dc15f8131026a049c6b589a52b1e35ac8d58fb507d61bd41908a0f941e279a1f5d141221a46ac1f58d9d0a5622b42ca8fc087d7053431783eb077a5c621f5c59d0c5e13ac2d783bd0aba1ae495f83eb2e352ee672982431ea50b7e2d082de8c231cbc5fe869689b31cbcb97869709b257bc308823a952f04ac11449bb8102099c2e34661973a2efc2f986610dee12b454b4661973a) (ReplayFast.packedGroup 6 0x48bc7d7440988da2362021c043061a2a3a021c061143e102c387870700860f2c2108437082217f42048783151e05b40b3816f1a02019c98481e52c524c2caa4840b0e1e1724171852d213e127ca8084fd2a62304a296c5230a5a141c4864a8f801a0182205c061143e010c1e5843707ee00340b6816702de019c547840b04aa34b46998d4d1972158c96c84812e612a3e0308a1f00860f2c21b800d1a0205b41a786c1083e07a413c826f0562557c9c68cf703f647d45c38d732029010e0308a8900852a3623f8d2c808701840218a1f80d20032021c34f04f201840068d0102de05b41df80430d82593c137955f05622a9cb0281fb29564d7c6b992852029264615e95a08333066411e4635892a18d4232480d9e62057c741453b86522c3a22ec80d261110366f2845d081a26fa22ecde5166a2cda1a4c53b15dd03f66f5832080c30d2433f80fd00c2136c6968d5718ce0ac423f95850c7a347a1a4c0fd2cc6018207ec06101fa1174185872d06920ddc0ef85db06ba22c426c8d01057a287a22ec0fd0e5a0d7403086d908ea0c2c2d140fd81fa11741a980a3057a338a22ec27901fa039c030845d0d1e167c615445d81d610cc21091d523e2039c2d194cf155215dc906854d057a127c22e944d19aa3b0a22ed28105c6141c22e890d88e2414231ad539093d17d620e85f5194d03f607e835303360af413c81cf056618d4aaf82b111fe4aaa31ac2bd2abe13f4171842120a116ce2d194cf0aee11d497495fa867b4aec60040fd81fa1acc19e826f05620c7a217d107046507e6624801e81fb176c03082bd01fa0d8417f83011a4a38aca6781570a9a287a07ec2b104de09e403082bd069e176c36085890b92243433f830d2bb25d0c10e8d650c6a13f407e83cd209a16ccaaf9499132208cc0fc83a70bc210bc82088ec81fb359427e86910cfe0b8c2108abf01fa4d946ff8c36932334b48cb8d56921b38ac2d194cf062215dc146955f2cf615348c488e3121903b664e805c80c303b41a0806086df2e2c1b78991151e10a42628a8c951f13145474991932610a44ca490f80ae264229dd14708a613b6910828a89d30854b27440f9eae3ffc1238e5886df243c26288f480c303b4184806082b32a443cc406181da01849b4919f0dea5cdc13c82bd03a2338c9e793912a364862030c0ed06120f5407682fd07a210dc1d58407074e103c030941501da05641ae8347042a1bd429d89b9042a0d745af943b0a424c2cb85415980c2505c21b83d1074e505407696710cfa199c9a483ab081e0d7415e965d093e126c293937709d2139c0ac81e506de13b25efc45d241126e6916869a80c301841ea440d898213344dc4061886e2f7c076872d06ee07748d2806107a203b439685db06ba10341d491dd057a374a030c72d06ba0f4421b85db081a0e9c20383a91ad647748a280610a452f7e07682fd273a35dc9a44af3a85a04e254aca9525cd2b26937944521951bee2a994830df503b613780ec95574abc1e84a978d061962076c27901d924d605089349283089412a8a96926b08449679746923f106420b80c32b0d1e2e7ec8fd51ca23e8c7e5863d006615622d9cfd91e1e4c7c7e44597999a3f647ea8e511eda3e8c7a88fcb1f9a15847af82210c7a15c42d942e19c2233d2159c51f0b2d03b6159827701da475417082bd19c60ac418e955f13ce07ea170c91f01da09dc15e8ce31532119c075842123aa0acc2e482e3093e13f49e785df282a4bc415881fb14b62a745ef906c83f741347ec8fd51f92566c7d140ed83f609dc48f82b3057a0b8433f95b50f16066c9b3955f056222cc4f980ed1556015c49a89409557389c7298e4d0d3a398a3c5c2b1063e4134aaf89e71fb23f248c88fa285c307ec170891f05621e2c18841fb9592066c1708277123e0acc2e482e3057a50542ef85b726ce0ac44598d09093e13f434d953503f62aac4b58e31155625ac93b873f19f52b2615982bd09362b2424f4aef851607a40f78d0a95db07a40f081c685574784155440f87aa103c1e84ac9ab7a2b2248fc2b3057a46c495492bd04ee33dc57691b105620bfc18e83d10cce557c4f3911d123d2bb615e91b104ee33dc95492bd0566462424d8ac987aa0f44823843689db13b41ea4a35851a451c14587070e024884081955c923f2bcc5768aef123e2b24b058a34a193488488550aba7224af2609cdff19750ace2ed947b04ee0acc86482bd062246c467b90ab2b42557c48688e307aa0f445618523086e101c8ee80611825432615e82b30bb651ec188967b2156568486483d49ae71a0c78e8fe31d9e3ebc6b98fd4a1935bcc56183d123ba10346e950aba17a0f52155d147051607bc155922085670c0415882ff05660b843c5cb2d2cb90b869e2926f27390ace15882bd0bb63494b7996f5093e146415990ab07a90ace1b081ed09360bfc93791c7178e0acc229878b05c142f69378abf042e10da855c3611a4a13b627683d0957f2afc64950a9a8ee38441f94b2f97420cbc53844df8bca179c53284df065e2cba839d2af047221c4022841ea0db1cfca279276a0cf199c830d4652445417631c841ea0ab0eac00f4bff863a079c5ff504f9452143c4cb47098ad21c22823d37718250b862f582e08c7302fcb9e44ed8c7210340f6416b940a149c27684e702d60792820d49517e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25fc2f3842905e623ca4c2cf9313092a3e2ed86c103a61534160826f04f2056c0bb8985151e55f49af8abf24a20f142338f1720063b245538fce957f557c5f59189191230a424d4a8f82ee1b042d18e2b078e2aa42bc83c9186a2a3c78b90031f7a3f74343931e930b49bc21b8233130a28d478b90031d923f3c2418aa7834e0474524d22b0cb528d667d9058930b38ac55491468a9b0adc137854d0bbe4424b31827903a617244c28135043a00345248bb1200a55f47d18fd91faa3ed4728918326be480c11788970cf6334c61f4985acc649442958c8515ca567c5f54907ac262c623c8ca35157e38acb5683ce8a9b09bc15b8aa70bb609e40e985c90f2208740068a490a9a55f44838b871f69241e9af88970b360394b2a8d2505b61c8c1128c3e8a9b401455385a31c56533c2bb82db0a9a225c7e08fb51d82035c72781ad145a241c02b8984949328d455f8e2b2d5a0f4a3c8c26f056e2a9c2ed81d3026a384c9288791149255f4ac78fb51f8e3edc23f8b8c9493168ca678aa90aee485c8f28a4908d615346a0846d1aad1e461b18a350f2238ac684d225051d33ee343868b21753216b31852b190a16544f3904499eb471c9d84cd1841a5152649cd5f0645322690b946b23b931261e88d9507a930fe2068c431c16240261dc00d2afa304e7c989fc976355f41254b5fa9764942494c2f305da24a2596d1f51f85087eb2a8157043e446a536c2c124a2118490483ea848335b463b824116591cb60e9830914da1cb41bb81df1a7248346c14a6d80c256640e9872d0612176c1bb81df0dae360a2bfc00d081a1e6462189010bce15fcb9383b714da015c4fc4947aa06301249ec3ad0961245e5af8fce9213251c484893d0652245a57fca27132a0cbc4f5495f92be2eaa0c4c18901192bbe9e88c3a947b14ac290879b28751a4626384bd17e10d265ae8aed149507966498fce83a701840e98aef069e01840f281d315de1a4451e834895df136c1e183b9051a34ea51ec1e503a61a3c03085db0db20ac4acc898a8b770f0c03041d384ee0794533941700c20c0416a85df0b764f3c15e827912ce2a2418682b124a2442423381d3147a5bdc471857f295644743ce8a7e947b4944233809d2b3215fc51e8aed085d28f651e865d1faa39447a88247123928f65778e3d1cb6393444f8e569467546c680823283a7027457f96f703a5165e55b891d147a28bc4658a3283a70edc21b8c9d07ee165c5778a5b03a6397257fc3b724a2119cacc8b3714da2bbc5768c8895df533455b815f1e3a091c7794a6d9caa396c71b94071c99292ea8d8c9c8693167c69c42d58bbe505ca0a969b2bfa5be2155d0870d06422a0f2c27705560af403082d506920f1c1e283bb02ce05bc033925104f209bc158964f03ca177c146910911d10796b2785db154e23a49af8233140e292c52f88d90c721c3c0f24a5f8032044422883f2949733d43418cfa940f07a49d0841891d33ea47ff8f1720063f3c7648f71062a069c3c5c68314bd0d2616a82ab02b60af403082e304f209bc158925108ce4aa48d88cf7063a0d24474878b04662aa41dc94fc91d33ea47b88f1720063f3c72c83152ad91e2e2bf935f29562bbc5878aff1a9e3c840d38ed28aff3ea47ff8f572006396431e8571048e33421a4c349279e55346844349886e0fdc1db83c3084209bc8d8831d04f233dcb3d92510692119c0ad85c90d82176c3c5857f140e238cacc88e91761281e6a78a6d1536281c61f8a4a976313f4609457f99ee4b4216ac0611c563124233822504aa0aac0ad82bd05fe09e413782b11ad60f1402091ed275e0b542a8857f282e2ec42a682332bf23fd47648f1712e63ff26b9d0b90d0642da6b5c667044a09540ad85c9255246c41e9828f19ee0c742108013217a10dc11d907310e20fdc2a892170b06505c1f9854d0d821ac4471878b0dc61c4c6998d4f140e2a6c7058a4a9a9f2bbc57f90151ef23ecc2c7831514b92bfe3418ecf1e3a3dd47d7802115fd34ce51d8a3f098228da685c667219641ca684c3b7255232225b9c2a716e608dc2ae4c939e2e400c7fe8c9309122a2a48fc41b255e247a680c6390f06441a649d0030d9a3ff2155c2bd00c20aac1e383112cb6168c71594cf0772598c16183611a4a0f0c2a68d6d24a2126437d845111b208cc78b90031cb2008c0af82b122723ea2155c2ab06220d848c1867b1b050aae18882ab02ae360a155cc491926003418882ab1a9d324e1888061194e360a155cc930bb609bc155926f20ce0f4a649c26f192533ee7bc8f5b1fe643f47fc4cf59fee3d647ba90fd1fdd33560af80ec999b39740668ecc994f0edc63b4c9d876e417421b4c67aea6441a11ac235267531269288060883b5d4c20e4b8b8946514a5afd10704663ea47fa8ffb113e3dc25aec3b719112cde7e58f511fa2501c7d14b359f66402c7bc889f1ff1281e5038944961f3f543418fd895df398c3418e5e952304145ae428da82a4f3c5c7823280c3010c0308a891552533c715800d0792287c17f816d078209e415c826f05620a34b028a8faabe08cca7e8b8f017e3dfc524490dad860032021c0611512010a46cc6390839010e021806104f209bc13b85df057a00342db96c30562056c0b7806712ea593caaf840b15d607ea296c25f09d91046a79952929c5102e7f18f1d202a) (ReplayFast.packedGroup 6 0xf442be83b103261922146cf2f062200f20e6cfd3039a2422114c94f12a1087668d947883e7189430e843119fa0b5c440867883cb149c6f690ee839b33347fe41bb95ca3d120ccc1250451042e032809681872cd47ec4065839a01942ed87290376016a032c06503ca07cc0e993b90186177c2db859f282a34549e7954d0b9209e408583c707720a340cc81770582087479788fb1f7a3f3c72c8f931eae090c308421d82ee119c14f85eb0542432411e8f171fea3f3c72c8f711f263b2401681a7023a0dfc01194cd0ede24c4b1d848d01f63fea0ccc3b9082e0f1c2cf849109260adc09a8137025e12fc279857f170a0874864975d0cee165c0cc8a5b1455042e0f2827903e6074c2ef85b70b3e505468a93cf00ca042c0068067026a15548c48e071879042e0f2827903e6074c061859f282a34549e7954d00ca17241e6810b093605dc160864d255e0d242f580dc8217167c15b8135025e23d48648d0104660d24167810a83e70d7426d97328187079403283c300c24ee41e1859f282a34549e785df05aa10dc48b81e903c207bc06180bf17ae4bc43298dc913dd07960dd869880cb01940e6c5d91b4d019603281bbace2074a032c065020b176c647406583e60194082827924a21a640e781bb079207920ddd635039e557c7c988e31319041603297330cfe172434c95410b3e09bc13c82b7170a04149288ae506de27240e689e710023f247ec8fd316ce3e8a082c67129be57cc496406583e6505ca0a8521287a14ac0328d151bba09e457696f90b660b02032c52b287a1484a0b94152e66070492881bb279e1a644ce8d151bba22fc4be81052bc60adc11994a1081e1c24b2991d71f7a5aac032497da82a0b540f78c5292b3533402b8908927710945978bf68403251449d897d122a1a8c10049498a3624c24a3c5db1915227e7328e3f1cfe227c73e493d96e255c20e6c21121ae0734033817887530ea4a7e4917877a305247ad5410d324494b29974103de054c8fe9121220e539a2f5c5eb0ca523ce1bb94c68cef53c44a3409980c6026206dc30101b517e633b893c876717e41d946498b6e1922132c6bb04c90ce60518338880b0d5c202417d8e4605f2273c6b109cd22fe35c94f8910b1c1c6e745c38d724b8a2dfc5bf0b850d661ac903e90232b4c7da40b5816a4e0a25fc4bf21091e2605687888f372e3c20c82a90c7116ce23096550f3507964a488e3150a079201cc0390b6625623e7c6f921911f161d588d88f230dccb7583708e5b3f3c76481ad1ff914e629c897e8e13079c0f78de086df3ed47608fc1035a0dba33ccd25068d1936087864d081d19d67608fbf1f8e576c7db45b388522f922bfcf8120a6410c82b889f20310e3e7908fb301f23c841c78fe6825b04b400f43499f6e3b047b58e4f1f8e1c247de4215acf608521a3c5eb05b90cfe5808aaf05de26aa16ac99d22410acea9e893e842b46c41e8939f1b49032e1d390ca812f09e416a809703a6085415e80612a6a071cb7b8aed031a204413782b12b320d1c8d286f50df250541a48d010466245a04bc2d5012e0844a6b813100ce09e4b27409785aa025c09b812b24a20acc13c826f056e003406592210f22442c0dd88b08197032c554855305660b54137833f001a025c15b834b070e225c11d80d72b522ae21c3c5530cea537a065c00d012e0adc137827905aa0acc1a586c1026e49440cd91dd070e032c44b94331d823f1c7db91f32bb63efa207d22107d7471c88540cb801a0e1c44b80d706de3ed47e38fb70662371c2b487cf1f7e221406543878cf20b6c7158ac285670b54b5d9415282e025c16a813702560adcb31800d05664884b7c42b3acba449444b823b031356a4b70409785aa066c16082792dee473404b86c10566147436d86d924a254342d9904d24120fac7868fc71f860e1c7df409785aa00348e6827915da5bdc13782c12cc6177c9e7954d11ea16dc0c480970afe28f4a1e82a11891025e006959916ba55f47c9809726be103c4d7457f801a15fc7cf96e1113a56a22bfc437083e3d3482a454d80ce593a217cfbf1f6a3dac7dd889f1f4108a6112825504511046033801e86ef1bdc543436f9f823dac7608fc71f6e36a403980291bad0b5639685df0b6e4f3c1378279282a1534b61841100c20af417e82b105aa0ddc210823314660a341d388e306dd0dde92894170bbe16dcaa693cf2cc650542e4923911d232745258b5d076e00640f081ef1be20ddc33e871322ee103461f88e3044e29544c184cd14a51046396954d279e15341b881e108221084217441184de1cb49e782790a9a0dc40ee81e1011a505ca0a96f90bbe16dc19183730dee5b0c006954d2cc6104421a8b5d0a4e15fc16083d315de4abc45f457fa4a2119c00693cf2cc6172415b8491146a025ca71952b0afd1046137872d04f215341b881dd282a177c2db832306e61bdcb61966308220b040068c491e9a0a843e2965c88231cb42a6837106e61bdc0ee96c3001a09bc13c9663189204bc208965c8e5b1534396960e8a2314442ca454d84de09e40e9854d11e6598c2ef93cf0b6e30ecaa9957d02ee05d403381e112ea301c5d885272a563f4a47ad41505aa0a8467a48f38d821534137827903a61724547800d130a40147c988f311c61b6c36c8d892afa27f2479c981132a265c47a8993130e)) (q (ReplayFast.packedGroup 6 0xb8401b821e86d70c4415e836b1d8a157458b826723f50e3e00683d104020af424f82b9197a0e149cd88c5062256e4218849b05625b8c18f838f06d60ea62f6855d1bf226ec82f83ee86d7155c1b59067076a054c58b438f801a0f442a88065075a1bec28d821f843e55a488e4385a5f2526c11485ec86ef1e5c52d436f80321134a7143698a0231321a4c20d12c90ceea0883f285af05b400642d5826a04c429542d1802a1f12154c37b06fa426a152c01f00ce5d1a146c50f12ad080613b8016837710dc1e5419394563ed2085c3a71b05025e25f890880cb16742c283d0802f019400b85dd012d02364bb84c1126d005e0c9800d021609bc0dd828d002e0a9c168808c802f064c006827903760724085826f051a32442ec8065002e16741e386210c36455c1008135141d080616094ad040107261088131070902360068067054e23bc4ba96030bda4ebc37f81c9077e161a00bc10b0326003413781bb051a32442ec8065002e0adc0b281351e52494429593af1782339459d881115e1005e0858193001a09bc0dd828d04f2019c64885d900ca0b0400b83611a4a4a1cb21814b2cce4de415081dd03c24abc68d808d054a2ec467291f91f9d0a960068c910c4a0f1424e8200851b1d64938401785824f440068c91275e080492883c507761264b5781c909fa149c00b962909f60aa400f83e7176233944088b0115a247e49444201a412126c2ca89e70a563f4a0ddc27904de064c0068067021605bc0b682b12c9e0874100859d078e580c114849f037508a67a5852a843b0c7470888908403064c006806704f205b40b7964f0562059c528826f021632440ad85d900ca08042f9916b24e249bcafc90c90cce482c0f4811126ee087466181c9111610d4233822905ae0a32120d08f0d06424a114c9090496296cbae84c1127635ca10ec00d19220f14114420183260034033827902da05bcb2782b114a20b8c0858c9102b6176403285c9275e0804b5781c9048249441dd84672612005c2a9864f03ca114c227801f054a021410e42a589e60a34b8b82d6851b3ccc8428ee112e64202120c00d02b60f2caaf81fb0816092c52d89e72d9232ec34184c1071e0da45fb4201801a019cb278c910b921084312861d08620f141df9329040208a624f8bc1173207ea100c4fd0a56119c1008ab703f5080610084bf03f508064848200843f1e64a88946518ed07ce4c9898f132d064e08585d900ca09bc0c9966f03e60adc120821f054e51dc18f973b063a384485496030a4e1bfc0f38101125a483444b8fb508ca227c3cc8901121e3f0210fc10b0bb209bc0c981f304820194114821e84830adc09a9141221a384c9289271007a475c6844229acde227210fc1f3032609e4137821f026a535c928852b06dd087e0f982b70216064cb3785d904f209bc032821f0b3a188c30d9603206208a409b812b24a2432401e8c63051908a6ab4890106ee07945dd82292089087e15b966f1f6a55a409b925107a25ab401e41f38216064c2ec806502ee0b040f9859d0c42186cb0194ad07fa07c435b86d70f3107ce0c982c102ee042cb37827904de01940f9829f054e51dc15288972c0617b420782412906087c19d81cf0dfe1bd40e4843f09360edcabe8f931f7e4fd47dc4241973a352a10fc5270582520c24c965c83e7064c1608177021659bc2ec827900ca07cc1bb821f112e4f445df84b5096200f4ad48037074e0edc55b8cf3208507ce0c982c102ee042cb3785d904f209bc0328241006e2bb493881f314da225c4a48d2505462c5cb0186bf22f608b431283d283e759743cc890112921adcad490310c4a0b540f9823711cd0b5611d88710ed241c2120c10b00ca064cb378177039b2274aba4193821609e413782bd056209040c98349273d064e085826f057a0904954927104f246c467b82b1063a59ec17f8c9105c601940c981cd0c46188430d82d524a214ac0dd42d589d649c42a9823b08ce374c24c83b909fa346c2aa82d50cba296c12584bf098224ea16ac909166d073618e8279039a494429583d51732068433084210862136a0e6c553063a0b54b5781e522be073411484f30cb90b562e484210c4a187421882d51ba5064e085826f057a090495492710bb209e48d88cf705620c74b3d82ff19220b8c03296030b3a0ea42108431032649442958b990342198426dc59509b50ea61d484fe8aab2adc32e892089ff13fc32e8a5b0496130449d88e889ff242447482d7961e47e20c9c59d0b921084312843103260b561db82d5156e34cc470885905ae2b345818abd25a50b5e4188aca85ab0b5c16a84f311c62c3c53e44f394b6092c26088e314e9136e25f8fd285ab119c27e848d0a4e135c25f8fcb1fa23f5472882d51fb112fe52d824b0982083438f853f107e212c8b887dd22a2299458a95f1168d0b5e48482d711c62c3c48a42d7921213f4100cb0f04010906158810b0bb209e4137806505ae0ddc1a492f7062231dc120845906490d262ec837703ba077c0f0920d2316580c5dd96b90c950b5e16b80652cb90b5e15882bd021601941a484bf05ae0daca349457298a0ee496a8310897f0d2415e810b00ca189430e862327e2374c1db84fe8693042c2ec827904de580c2ce82d706ee0eb490683d326ea1c24218947885af01946c142d58c762e2a0c9c49f0936) (q (ReplayFast.packedGroup 6 0x34cba580ce86df48041b7919289d30acc5d44125824a44f2273d60106d9005e00b834b943e52d200bc353002d013e1a9804f0146005c1a544178bea45a21a5c3530d7e013c05186e703820d2c05090e10c064574b2d91612ab61bec3608de307920f0420b82330a1112e637b972c86970d4c8ae95bb0d7e180c55485a30aee15e4619404f809e0d4c28f8930809f1bec35f83530696073c28e8aed09fa013c50f80170c060f0450f85890b462aa41e485770d3653f44a58bd517d218fc5f3404f86a60d2c01b8de306961afc1a9804f0af2168c68383bd097107ae0f595fa8973139c00b404f86a60d2c01b851d0d7e13a4a8682b1009e168c2bb84b8809f0d4c01b8aed039e1604027930b236619d600b8c648b031ca42bd93f71a0e1ab4b2080170cd62aea274c6fb0d7e0d4c2748e2b0af6341c2c082c089d30d4c01b8aed0df61afc02784e9058216043018f270b450d2e1a986bf0df60af415b81310e121da41a586c10c06596c7158aa91c0a565c44b86748ed304c400694b504011c261a9915b21a200348a980168df71c2437d92508e130d4c13c95bb24a11bee28f8353078e1b9c10083c3192e494c27346bf86a656dc90746b78862445234dd3d717bd19f6a7583928cf301d42f546638e6648ea32ece751cce1b2c73b403b80c600ea096d2cf025a5972324c2252691191631e80f919d518a6178836c8c4301a400680ea81df01a400680ee8c3b01a4031967d05e2541a30dd67901b9180eaec8cb28bff16b412d45eb80522fbc97945d98f8234622dfd349136d16de2db8ba9040e27e22dbc20f261916cea6595e28b33287c95642158b3228ec5818af5089208522ccc5990a1e140c57c844915f9166651b8a410892112a2cbc34f1979161e03182008b031774030404b80963d0a1d9c3b30bad15fe24d857f042e07b22bfc49f0c92126a2aad1f12b611496224975e8a2f01a46c145099fba3fd48018f17200213fe2d583a889f701a44d244e78426139a279c59513ce3f4a273d29f038d136e0348063178512fe24f8ca121ce26e225ac06300c112b63668c4b202d127680786cb2021114e7e88fcb1faa18a47ec443f886651fa10bc4ad0b02191433e4179828e5b9a034c069087e583410b8179028e4b04855443f842e01a421f809f29f510fe0348990881f3ef47ff82451ead102e69187f91aad0fd62d683a8879721949b743b5809a007a0fbc5ff03ed0ec68708174845308a473043ada186416c857856521590c868848320875315942e99129223d0e8601293971b250e3e6c980250fe90e167ef8cb286ef15a4893436b916e5d9479443499806377c5ed4321854e1572152d2c123e10a3ea64938d04ca505c2ae42358352145a102c60326c5033eb0080cf040a250a10fcfe71ede3e94bab8fe4842b14242878afa83f73f4c808900f1f5a5d5c7b941e595ce30b20b5cbfd2611033eb00834913d1025e33189ca811b019c128403b811a167415e849b0076025c82f920501160fd42298d03003d025e15e82b9019e00ec13681fb04a60804046816b2b5e2ff417f83090b3a237c2d0849b093e0ac4a8d81e50a4e025c680855d19fe2b641308b512c0a475c4168227042a3d4201dc201011a033c0b58bfd05fe056c15e849b093e0ae4158860108ce5b8c10f905f01024f74147917924025a4c05291330b4a0f341fb93af033603cc01d421f84025b8c04680cf02d656bc2ce88df057a126c24f82b11bf2114c11a821101420a9210ac37714b6092c48484c1084a1664540416b85fe167446f85a1057a126c24f82b90792187c313967b1ba6157410a816b04da16fc0fd8096842b417c10f416bacf64aa424f85c7042a05ac6fe81470d350b864ac8ab6819f0af4067905f05720804006821f079a597c147d05f0936127c0409179014a44541d3841521e606f437e8108843f10c42ea91792dc5033e046859d11be168415e849b093e0ac4100800d019e56bc1e6821f04da37e4229828f25f202840de81b70622007c1b08046851f167411ac2012b5e37e45fe81e4845338f47288e632eae393210fc00d079a2ff415c82bd04fa087c97c8aed1a860daa10fc8df057a126c24f822926ee17b4680888f06d5033e046859d0b420af41de80ce842b08a429384e71bf1033e46f80cf25f24532067c49f0936149c2248d82811b0804046862c812f485c22488df0a4d02362188421057a126c24f82b9056208041718cbd273656e44628385043e0bfc046825304da033c91a81fb045256f49bb855d0642099c00f80670a4a025c88e41fba60608442a64097893e13f424d82292b7a4ddc293975b0642112404b8ab6819f10c4046826d043e0bfc10082bd093e0ae465e838527362314adc842109360ac423382e30aa6485c10a80cf03f5085610895350d35033e2f784fd2b7a4ddc1908ab7012e08d44b4408d843e0bfc10095b919da4e6c15c8cbd08620ac415e96e3011a0ea424d849f08a6079410880a1036e0e8410a408d811e0804adc831f093e0e149cd88c519da108427e85530bde485cb26871305c201441df816f02ce019c2c38505051e066c05388b3197625ac067808d12a90b861009217011e56e418f939b118a108417183d1076224d4997873f1975087e10082bd093e0ae465e83852736231421882b1001a0c441e8838f04da0dac2a880652716) (ReplayFast.packedGroup 6 0x9e4077842d0e5e19b434b40ef801a09d415e82b704da09e4052842d27ca384403d94f308ce03bc01e9253092256cca05975f03f503be938966f254632f40e640d98e2a00fe15f8d5701b200fc54640d9811e00fc64c826d1aae347c6948d052eae09e46a8403f81b201a4098803e81b3036412a822503e207d40f183610e160d7400680ef07864ed418888972b52027c8bb40d98e0a1bf41b0835d1aae00fc0e081bf1a8e34a437186cd10c6036201fc6a70e1e07d421680a516ba587c01f46a78e1e1bf4353862b8b0e18aa353c2bd0e1e1bf42c3862f0786095411283c90079151654f904b208a1b2482442978a92151412493ea83071a9c14b81828bbf154410080630bbd1e5e0148de68dbb02e407746b1823a1a3e91593b688f30c3434741cb890211e478d41878422072c0e791b100fa061c208468f842205d4870834d242115fe50e8adc89b309e40348189143e0d3c45784d90e5203ac8f883bd2b6113660c4834f1162176c69c86e30aa61c143588a1f01d647c41e184d90c6909ce2b4865e831309cc0c4868f0db615fa347c22504aa1b6436d80631b121a3c55d457f80c6176c02d8e2a87fb09bc9e24375943e542a139c4b50dba1b6c0c4822504aa1b641168a1f23ba09e407591f10866536491183d1092601541fe41f782be3d920c4c6d90db607dc2ed805b04e601a49b48a1f04f247c47f58897031109ce50f80631b1209e407341f786ea1b6c28c86d9143e018c03084b50786176c03180eb19f255dc1398d8908ea476c34781f6896b176c9b486db00d236cc567831086eb12d450f87970d320dd436e827900aa1e5c34c86db143e2b3c13780eb01ce47548e883b70afd0dd602a86dd0db60dd436c8069091e176c56788970f3e56a43cc479f8dae07c46aa479780c615e43b4c3f10b464ee44a3437584360dd225aca1f096a0edca85409580e6009c07c81a72c7602521c3c8bd23a10c5e18b82f105ee2de218bc9dd05e6275217fc2a3070d0bd630e8ad4859701a444e41dba61e22620e9cfb5020b1b9417a810506ae05fc19481d313c22e1c034893f03fe1da417182ff25a232fc3328797174214d405687f528fa47d44af871d0bca377c8828877062e1aac40481db05962e9c379813b174a0e6496696c68f2f1fd4372810506520bd44f081d3170e1da496882ff197e51f48fa879f16261e5cae896c48f3f01a449f910317511da617486e5020a0ca417a89e100d224fc0e9876914b20c9c37384fd0fea51f48fa879f1626179ca4a8ba88f3f1e7c37281050652074c3fa91f505ea27849a4926f1c563f0cac794890b9d1e7e37281050652074c3fa91f505ea2784034947d064e0ba43b48a590dce13f449f8ba10c7e2ea23cbc6e5020a0ca40e98797170d0ba6372810506521e7a082c2f50ed2296419389d705d22e1c082830d18c9041617a89d70ed229641748b87061a0412174cb6f05ea275c034876914b20c9c10088010ff232fc17486e7216623b23fcc67f0fea47d43fc48018fea51f417a89d700d224cc21488ec8ff32dbc3fc8b6f05ea275c03489330fea51f4a4b8b7d2a8623b42608b808f83177465e42f585ea056c372876914b20c9c96887c1197e0c4439481d306520e1442485db040257bc615836304aa089c58647c185ea0c045c384cd11d90bd637287c1065220045c3882d10b2220449983270ed2296466285892ab62dbc17a87210dca07f496888310c521f5c12696a891030c9c3b48a59198a51f437384fd16de0bd44404859864e1da452c86e709fa20045c38b6f05ea21644998cbd28fa2206aee87db108e46845c1485990022e1c5b782f500c62cb2418c80125a251f45c38b6f05ea1c8437281fd161a0db43eb87d30f6e45c468684c5197e59545c0482d90022e1c5b782f50dca07f43b48a590b921774a3e882d161a179c8fa927e905b08043b496cb14b120063b48a59020a1da452c832718c91b96372890b00d226244008a75098623b2400c76914b21b94485880114fa23b4394806328fa0154531866f2bca4e4c2c482e31e8e29c421995e290031b9448580692b951b9653187f50dc91fe617992d08feb1da452c85dd064e32f43b48a59064e483c3b495b714b11b96a3e876914b20c9c3fa86e514f11fd6063820107091b965c384cd131201a448584290ed2296419392d105e64874260873f14e229d427e82010dca4ce23e5c7292a111f060e9815b13411e7e100879f03a71da452c83270f8232cc9078d650bb657bc9c9830103a62aec1b18c3704a91f063b48fdf14b11e5e3b48a59064e1e5c2ee872b2a8a3314315479f80d226823cbc76914b20c9c476899f00d2080421b84b926725b123b4c7692a5a298a3b4c32f2c8d1d7e8fc8d1705e633ca3aec06909b627ac63b95cd279119368bd96ad0c9a2efa2a0c5410a4d11f623e81ab02390dae0a5836a8eb703ac1004391872214743f24709811e4baa37dc25f21da173a36ac7590521010e2c380428d5b008c35646bf8d9e29fa356c0cd1c1a1d7c3ad91190e9e560c08c469b89ca51122fac15f1af11606b89800c8a3f287c100451d80e643c43ae8865238a026c196936e8a131b54a2e44878d460cb492f4353a7820c543cf87cb0661034e01580291d79013e1a9851f009e005c0694037ae4a00da1bcc48704f50d4e1a980170dcd034e1bc89a4819f)))) (q (q (ReplayFast.packedGroup 6 0x21ec1bd80f110260b64781924d2c22363c9de84d7030a45e48b0882f080e16943db8efd109a15cc9b642db857a3c8423f82bd0572153c31286a724a234b416d46a7a4a23c842e4866d8dce2e643658bec8c5f0af415886251e42153c365862e8c9711fc790462f84da3be49288f231e4215949b788690fd211fc9288f231e4215941c6462984da1772312c2b104da119c2a782bd1e4217762ee8f0a8bef0df46dc454f857a0ae4787427384460dec2a7878d10ae03cca5c82728a6f38cc73a8eab0d3a3a421e7d2af25460f3a296d1710f6a3432142c5e7050911661808652875f189438385f726120ebc91984590a6e186c296462583c2077c148910b241a098425b94890ab9186e2a99489047d1776bab8ef68b7716ec28f8e268b773c84acc8f190c76494423385bb1e2e0edc1e18f131e3a57843418561281a1fca2ddc5bb04f23aba2ddc08f00a210843ad45af8c5a25721d2c3a50a92437a2c2c0f90c7a524a2b6c0f90c7a1eba2a2c0fb13b2509229cc069000d0ff603183fc8a6f155c3254207840e18a20a3c43124e904960a381248a0f02fcaea44dd831e5462154c37f05510fae11f855307d608e226cc20f153201a4668417d841a05f2256d15111c912762148c24885f0d9486244098d6a4f1a1c8c561152d0cfe350850109b90ca6269882914c104ee41f917110960d6c3c2828502764c1a190c5870c5d027604e85bb2a810c7e5e8850f14d50ba6ae6836681331774100809900c20ba426c925085d302642ee8061040201a49b48a1f0bb609e407583b728f6453204cc5db013231b41009369069e01a400b889d063e3ed4174826f27190c7e1008a1f05df09e48ea40998402005c9b485dd0bb60d3c04c82ef044a15ec7158255128d0bbe034831f020a34a47da82ef11390c7e04c806906be1acc30d82ef1b121b6c7e084d90a0e51dc94c973f2d3e1752177c59f18610b8606a91c927b50b769a4858526090b6e233920905b34f7427285572d22118c505810883eb0f0ca85820083c75a648ec93e283b7159c8b940d381a60e420d7c3c50c5906662dc84e519b2545c00c85af0db618949e7419383ea1c3c20f4045844a09549f280450092328209cc1ef05ba3632077c3151c95035e51c84ad0939030e7e98fad062a3dca01cc1c10dcd001e003827504da0af415b80c30332064c01c80d7001a3ed472781af05c1001e13a826d057a0adc0618199032600e406b800d01de09e40038139035e533455b895905e2393471e831516f506be13a827904da00e415e82b70186003401f95b30972551c92982db05ba24b460896ad03ce077c5eb83d08273064c0d7800d011e5adc09c962d0322036c71581da835f3f647eb85651f4618f47b684670cbe0f2c43f400784ea09b415e82b7018606640c9803901ae0b0c13c86c105b219fc338892d29e6119c0d784670d82078c7d18fd71fb2494c2b293b7000e3f220d7c00d035d0b66360827504da0af415b80c30332064c01c80d7001a03bc10e82d9156e2bac4ac8e5e85b303bc15e82b70186087413a826d0072035c0068279011e076a10ece2b2cb638120f8d38f147d06668848b732cf1064e050894105b1035e0c983710aa2077c79440c3856e0af401c800d01de09b413c8275011e030cb5d96712c1e48e43c880d7033207c410e82f705da260c4e788f9139a0bbc4d9421d843a26fc4828a25132e2884177c50f0e850876175892f16da48da0f8c539067e143c10e81f1160a24943a18aa4843b266c4d6874311ed07c6177891915421d0c5584199833226c455a82ef160d06660cc90a71451066617b82ed13a5035e7da8fc71f8a035c36589df173613345cf4101a04a1b2481040c383320adc15e803901de09b413c8275020256cc92989c52ac6030c10e81f11f69087613c827504da03bc01c82bd056e06640808c65112d07c67b58fc51f423edc7df84732ead040600681f110c63ed47278fc71ed63f147d0975708ce04e4080951905c107c6006808f03e20874190831f002a2ffc8dd8897247e076a0f8c1e3138a558c21788970d320fc4b9785c72bde262a0f1c1e308ce2bca0f1c00d045207ec62582e11fad06be55b89590451066615b82bd007209b413c827503825cec8ad819901ba15120ccc86301ae2e220c9c3730f220adc37b94de80730af415b8275273203bc1368279033204c409a80391c562aa42d188b70ad6485c8f281930caa029413682750102030c8c784088327035c0d74039a31e09d407780d9033204c409a939904da049c0f1921f23ae09e463291ab063a0fc40f883bd0072587c3e29420807300e4b5594ab0ada1e740c94039807214da0f8c0ef01b2066409883f1221a0f34216912083c70fc486441998d3206620d7cfa11f8e3dac7e28fbf0aca06ba0edce511f6a3f547ec82490d0a2c145688925219a1c946fa93a7154a49bc57441cd843a03040ed419981b209b413a918f2afa46ac18e910d273204c409a83d12d5a22dc1458199171a49a40e68ad1169a56a41248f58839b073406b8329149907365888ac12c7e2d020ccc8111f463ed47a882c5156503be15e82b701de09e40e6939b257200fc38a918f007a06649f2924a839b03bc1368131024e07342bd922924e24f9495141cd81de04d415e925101b200f2077c0ef057a003409b894124a200f2077c2bd04da) (q (ReplayFast.packedGroup 6 0x444acc86e711c6035c53f4109823605bc63f8109117a0414229408b80c249442338a1f078a0eec1e3804305720ac415e826d001a18b40b3816f00ce0494045850503262b1a045d211030e022c00f412580ce287c2168513030e022eacc812480c3010c00282b905620af4030808b04e6287c216800d035a06dc0c341ad943e10b4006955f151216040d6812500ce144a0d6c00d143e10b40cd808119b213942ab9179051e0034033803b003e596c07981ad075a09ea147c4e528064ce425c852084e7018404580432dc5022e15c82b1001a51142ea808b18e64dec0b3816f2202031434a95c2844301c42a583a8843f069c01380f90c7a0c548ca812083eb03e401381a727821e8409041f3aeae15b485041d18d061ac20d6c21f1f91018615e955f001a05bc0ad890d0086001415c82b100c206140d683130a9a04120d6d04d1b7a06b47698ff9202e069c03a85670f2d06b6a368fb11f4e1b2c27f41859fb23e8c9178fc882370d7c08d4061801a05bc0b3890d143e010c00282b905620af413680610a0a0d7c0c24061aabe00340ad819b023a44643f380610fbe087a0c2c50502370414694406b943e01aa030c00d1fb23e8c1cd8fc88087010c00282b905620af413c826f0402018c50f8ce323aa01840c282731cbe398c71e8e511c9a39742b083150d9a1eaa061c2790349010e021811a812b0ddc66e40438442094c0d6858900a20ae415882bd04f208040318ce323aa4944147827300860c2c8d181d121c65d7c47180c303e9010e0d6858904f20144100862123aa0ae415e8ce304e601a400288e300860c44653815f03e5010e0d6858904f20144100862123aa0ae415e8ce304e60ff41db8063018e088400282b10086299cada9417086a259cbaf8fed1f5a3f4c7aa8ecd06fa0252110c1ad0b12001402882b905620af413c826f0402338c8ea925104e60b4c16e804314ce56d421a822085bb01a418882c31ed217a47bc42d3a34607448718221aebe3dca0d6c1ad04f209bc0c28f74835b09e40c281ad0562405431e8fae835b06b413c8221000a0ae415881851dce425c811807301f2069401183b720fa0df40198cae835b0ac40d68279030a3eba0d6c005004603e418a829d0f621ddc9f393ee830b0f0c0d240158b0e4f3a002c1ad0572001400a8279061a00340c282bd0236080467191d514ce56d421a82732ebe3c6a0d6c005002a0614021c5b92bde51ec46293ce800b0af40028f1f0402018c030827905620ae402182bd030a3c8478e826f23aa0c7467181ac84e7018c25a9599279e177c2a041f5945a490452e41ad9e1e3c2c77b85bb062a238c3c540438086005413c83c5034b18841004043830a001415e8f2105720ac40218f251e6a3d247a083ad0c7a1a0cb6d93b7232e21ec01480f11d7643e41368f088087010c0c2c0150b0e06141e38060830b07d408dc58700c102be23f80ae802b001415e8f1e800b0af4790854f0d961054002801508fe01c62b2865f2462344200ac2bd002a3aba002c41506f6005415e8f210a9e1b2c15880051d663ac416d8ead00e20edc1e285d524a23ad470a83f70786119c01985591d7101c600282bd002a3acc790854f05623ac416d811b1d5900161bd82bd1e42153c15c82b1000a29440c280711e7e42944b6827280e30af415c85c90a9e3c843658015000a061403882b11e4610541bd839110f643fc40993c11df617140458cd9288a3cec90496d6830b0f1c1e2841506f60af4790854f0d96159492884670cbe21fc432806f0a864dbc78086091e0d001615e80051c4d046e037837a800b0af40c280051e2101c60e786e71a56046c24f8a8a800b105400a82bd1e42153c36585650b920ae416d8005076e4944233865f10f6204c0388efd07c23c0cacc81cf0dce2cf47824071857a3c842b284150a9e1b2c92884670cbe21ec409837b05720ac4045944518e625b426b8d8f1e32113c2288ca3240901be2e282d2800b0af4790854f05b610541bd86cb0aca4944233865f10f6220c43f80f10ec221942e985430b4a169c2d482d31e02033489b8e0d0c12182c002806d00de01c40d281ad1e0e10041f98f0507720d649a0851917ed0b4e92882b905620af404585d5288a31cc4b682dd0bfa0b449829629076a0b4c52f4415857a3c84158863d1e150dee00a82bd1e42153c365856505620dec20a854b0c7a174c7588f2310d200a43f4934c882b0af400a837b1e42153c3658565082a197c441887f0fd221942e985ab1d6e344479c4415857a0dec78882bd0c9509ce79182731df50dee15e8f210a9e1b2c0c2863d06f616ac790856524a2119c32f887f10ca174a1bdc2bd1e290b6e9f39756830b0af41588f0a802b0af4790854f0562061400a82bd1e42153c158826d1e161b2c2b2863d04e63bfc77d8da12e9e219a139c6cb0aca16b49b7886121fe03c431e8b96830b49442338628802b0af4790854f0b920ae431292510cda18940c282db0c5e09b415e8f210a9e1b2c2b2808109ca5a4c9ee855708c60054a0191790b7a15442d28f210c7a494411e8443082a3bdc7888ef31e260c542b9827285b70ac4136862f0c4a494415e8f210a9e0b6c904975685b749447908efb1e0611cc2ee4185857a3c84317863d04460ae4136862524a20f5c2a786cb0aca0b8c35384fd05b65d5c32f8efb196a) (ReplayFast.packedGroup 6 0x1b9c70d81a281a7001400180fb0c7a1b2c04a806f00c2034c0cd81ab04da0404928959908ce5d5c723410182023a3a04ac02b09160252080c26d1c825d5c2b684671d16139429140d380061b2c07d8061000a1a74069826d1c8203be18a83fc81a7018402182b90562494413684670451000e037800501f603e4030804305720af406980ef02024944acc826d08ce3a9472581ab0d9e0cc43e387cd21fe1ddc2ff800302410406749802b0ace04040cd81ab1d4a09b472585ad2d7a436c3f087e50d8243fc43294272da63a6a080ce930ace03e4240827a81a738940d381252b323a4c06981011c9504963738ea50237073c35f41018ace0de42f58ea500ea1a6c74d40ef81f60184077406f80c203ec00282bd00de040492884670932046c09285652eae064c0cf826d1c79067e0308e168327009c0d38644824b0184731411b80de0404928846700c20ac4620800501f603e436086cb1d523a842af811b053a1ec43d6877710361cf41f08d8f277a3a5c26b83b71d3a1824092819b0a4d0496250925108ce001407d80f900c2048408e8027098a38942c8826d0ae245ec71d411b8d964944233800501f603e40308315065a392c1368e25004e04843b78773102621941f08d8f1d2e135c1db94451d3a360474d410180c20ac4620800501f603e402182bd075a38b408086cb1d2600ac1c9827b0fc20cb48c3410180c20af471682b11882001407d80f902023a4c750802b07261f843f280f11026219414e8d8f062a135c7258da1288a3a6a080c061057a38b41588c4101f60404002406f80c20ac462080fb000a0af40378e2d024a1b2c08d4125800a03ec07c80611d2600ac2b3839304f61f840d380f11c4a0a74077c26d01dd046e2b28101aeae197c44187e9223e3a347208f6704da3872037c3b9078601bc365810080df494423380610562310400280fb01f23a8474e8e9707c2501c251881d102a38ec3d987ef0af60a6c14e82c3062a08fc725802d00de09cc1cf4101a4a2119c03082b1188203ec002856505b6197c43d887f102621940808f6707c2387c1368e4282030184722911300de3a6207dc0610086001415c82b11f660404092811b1cce19740c9925107720f0c2338e6b033e56647378c4101f5067e736865d0dce111473841939f660f64734411b800a0494158804305720af408d8fa3032609b47d9815f0a8a067a000c0230eee1d54000419f9f661b2c92884670aca3eac7b4959903f611f41e587728327494423380231f661594365819f227607dc674819283ef3b54acc86e70347073c53f419f8356069c76b95990a8a3b5208dc11b05623e9208dc2b1057200140118fa305623ecc002848b024a15941c987e510ca1f9c42b811a824b010c1588fb082030ac47d980610086001415c81f708420404092903d1cea15841bd902b091622843f087eb0fce43fc3bc8857104a1a0c0af85f5222e519c98f84d506ee121c007854b04da096c7be4125824a04040fb82b11f66018400283f524a256641db8467033e39bc6208e6b01f703eca1284a30705067e1fa925108ce07dc1db81012b320ac47d981250d9610840028023082a10d46b88d6f205a1a0c0af80330cb621ec44187390eee1d549df9435033e047402c84a90346069c3c4443585623ecc2a28004882b151481a43f585623ecc09286cb000a1054814848b07ea088476c43f5a0523ecc365826d07ea3dea16cc1bd010213949ee82d92d22155c25f441585623e941588fb3000a1054092c2b105723e8a080c2b11f660184021800505721b9c09290231cce040422141258562001402180611f66049415c80430dce0ac47d98061000a10d481d8e710d96110e341815f18160c344ff443585623ecc15c80430dce018400282bd09121b340d58bed14fe5c7c50289ff02be3932092d039207a39cc244815f08fa1dcc3bb8865024907de1588fb300c2010c00282b903ee1b9c22184530d9610d481c9033088b14f46024435856207dc7d682b11f660ae4002804300c207dc22184530d96111421a8e6c88a71b9c7d99023203a040430486831812516c60544458572010c37386090c5a3022221d03d204a39d481d84358d9a1224341815f0717196c915847c83ef0ac47d98061008600141c581f7205640f473a837bab321584011837b206d07de1588fb30aca0e2c0308005057210d480d90231cce5664341802303ee0e6a21ac2b11f66001424182b900c20e2c21a85650d96110c7398e690c121a0cacc865b07a639bc620887b10fa03ec7b388130e7a3864222859104da12842b8917b1c71110e1588fb3000a01842a283d5056256647d54435a04e407473695990a8a40ba20ac6cb16e90e2e1c5806107a91006241815f004616121fecd7d22fd0fe60af86b087e716ac03a919925fe59220e8c561090620340e843b5862a01e42ff41a9835206ac0d38ef083533ba40d490908737407c9dd8e8486f71a0c0fb4377a04a069c76d42dda11e430436590be85a718f492741ad804e06b2147ced31cc6400c0d3815f0d5909ce1fc8e9a835b008c0158e1c81a7159c069419390d20496441811b8d9615946a24109a0fa1a0c83f408b90421342030c2b9057a022c030800d02de1532030c0610086022c15c827d001a019c0b3890d1512287c92883bb078e0ac415e811b0c8e007c6f8810903d2))) (q (ReplayFast.packedGroup 6 0xae40d3810104da06a47769599222e03b47774101800a00040d5804301f6000c036806f012a03bc1dc925108ce008c07c815f222e51b43b7831510263e3c7cc83e12b323e52077c043005a3f9404ac00501f6000c036856500021b2c200408b8d9603ba037c005000601b407d93bb000201b403786cb01f618f4002809501163f8a069c00101f6010c18a826d1f1903260028001034e01b4001802301f603e41118043043e0b4c0908f8d058644649f0866721423d8c1bf807500621d02045c00501f601b4037856524a2119c001802300021b2c080406f80da001400180fb2776010c809406d800a000c0af806d005a000401180fb01f201bc7f392510772119c08f876f0ee243fc078874f01163fcc7bc9401062a16b412b829904fe089c16191d71eb5022e1e1800500020184136828e80df00b40368fe7000a000c0af800100c201bc147800501f603e4001802324a2119c08f877310ca1dbc078800100860ae413690150abe400c7bc8609062a16b414e85cd0c86035cacc900a80df001407d80f90006057c011925108ce047c0008421076e01bc13690151fe61dc43a7876f01e21ce487f943528023de418a85ad076a022a037c3b7000a03ec07c800302be008c9288467023e1dbc39c80010446010c15c82bd1da601bc80a8ff306fa00cca1a873707ee01d42ea8ff88117095c091829880df03e40af802324a2119c08f876f0e72069c0fa8f911f3a57847cb95990dce046c7cd406d8086405a016c005000603ec07c8043057a00b4b6d815f295d00b62b38003000a03ec07c815f090247da000c2b91fb20ae400080050562022c0c24001800a000c07d80430572000401693bb212900b6000925108ce00b40028003004603ec07c806100860ae4158856502be445c9dd91390b0a1dbc3b8877705861b2416e88130e9e220cacc93b701a60f8408483b70cce0aac7b080cd22c500060168005000603ec02182b900da15941e183b924a2119c01180f902be445c00085850ede0334364881320ee0494842406d878642240af80cd000100b602182b91fae000c002815f032600b41e1806f0336159407d80050006008c07c82b9057a068c0e783bd01e2452c16183c3004603e4111819f019201b20e7c0f90cfe3cdc347811e8193008c06487531e6e4fca0d1c76f1e6e047a0cfd22f1db9032606380631c563d7c02c406d814a4f94036808128ba0aa47af8736805b064c037819b000a000c01180fb01f2088c15c802d1dc2022c0649251077200042339077018e047c1be8033014a1dbc0368736819303ec00282b9245e41aa045c00302be0012016c2b9032601bc00180fb000a00b40af922f2336182c3028565004603e4928800108ce07fc21480c928da161408f913902fe1b0c3b88359011500b615c806f0aca0014001802301f603e4021819f005a07fc0af922f23364944233946d0b0a047c0bf81b10d861dcc3bd88650f7e44bc18d402d800a000c0af82b9000a03ec07c800300de066c0c98043033e3f4c2b2802300c20af40008f370b0a047c360877711064edc33f8d21007614aa000c02301f249441dc8467023e00043b887b10e9e452c02c82c3005a51747af419f8aca008c27e84890d921b9c2c28ae31812015c031895683270ae47ea800301f64eec002410182be1612076d45f07c1034e1cd908c80df159407d80050006008c03784830c8901be030806f0b5a040406983d30aca1b241ea80fb0c7a0014001802301f2088c15c925108ce493c09082c30ede1ddc44193b70cce03b4426838127da0904acc908c81db008c07c81210eee220c31e924f02be4fb47b08031045603b2069c2b900de16b42b280fb0c7a0014001802301f2088c06992510772119c32281210d921dbc3b9877710ca220c9db867f032621342b585a30c0244ba0c9c37d070241ecacc9078824b56641f0908281a7034c15c8fc8820301bc12985ad01a6159407d863d000a000c01180f904460ae415e812507860ef479b90690202493c090837d05861dbc42685f70ad63d742d1861f1e5d04962b280050006008c07d80f90572049492883b708ce191409086c90ede1ddc44193b710264fb412081092b320f84846412581a603ec002806105720af40e8906e820319fc79b83f881a7159400285f5000501be002800300de15940028003004603ec07c82b901a6191409086c90ede1ddc409888302024fb4092826d1f123e2cacc83b91f0e0f847c241259dca3b9cacc83b91dc60f8476f410185723b741368f8281a7120c002406f8aca17d2001c0fb00c2010c00282b900063aac744863d00de034c724831522fe1ec4078881b0fd221ec88f8e9124a256642338e9f07c2519c74a83b91d4d034e15c804300c2000c744800505620af4092853724a2040423380d31d4d04960d3826d1c45040603780fb008601840018eab0c7a0ae474480052b3209b474f8e231b5e48aca3340d380de0ae4021806100063a2400280fb01f20ac415e826d1c46009c0d381210a6e1dbcacc83b910263a7c1f08e9480df0ae4021806100063a247558005057a1b9c75181ab0d9a01bc13681a280df0ae402180611d123aac07d800501de3922001c0610572394407d80610086001415c82bd00de000c31e85650d96025406981011c3a069c0c9835309123904747869b07e63a2a080c6cb2b32) (q (ReplayFast.packedGroup 6 0xa442f82b11c0646743f08739066237441de83291c010cc69ef82ab1c020f2463d432988fe0b1218ac39f0066320217acd0f07c636c2162c5330a5e0b1216ec5310a5e36a4242950485b71a1416cc56919ba465c3f1854910b50b4e2368db685630ac410042c799ba44d49ef42c595ee3372160c83b0a290ac669e85350a5e10cc5ed42ab8a6a14cc9e542a980ce4b3c3ba429d85c62274a5380dc853709e4800429980d200340c980ea851f01a4031940500d2018c17882e5139d03c61a68149051e019c034820102da03c2147c0011de9071e10595be829304c46f18149236208441a68935038d09ce185960e839b1ca47ef81cc84ab088cb0a42418b12006a0e9cb1f15ae090403480b9001a545412a834f2e6a09bc0e987cb1421074e54a834f017201a4006951506ca00040e94255817201a4006951517ce165403489f315ae0904178873f09862f8c0318b1f183e5642120c2550482096eb368ba284af0cdcb90425580d227cc12a85fb099a2cc212ac06913c909065de85fb166508fe79086851e3908de4858a71084e29ea01ac03505b108ae01a8c7e833300d40cc4229806a0eca111c0351445020e01a8082844300d4284421f806a42c2101c035185507f601a85d6808f00d402341fb806a15f20fbc0350c8d07d601a84ea83db00d434a41eb806a1ef20e8c03508e9073e01a82c681ff00d407f41cd806a07b20ddca1f23f906c69ab84492a9d06be28782031a2645bc0d841ab806a538427541a9913a590cac7419f80c60bd20c9c193143e028c04f826d04f209d4000938700d2067c0d4867121ca036ca479651259224b40268237056e157434c81af01ae06ac24f8f932a820f0ca6689b1187218747e741af8cfe14ac7c9972f2a82119ca6685c71ca23f2c78796d300460ca47e841aba4a22e6427941a980024e1c0d1c06901b9067e0c9827904ea0e120c9c00100d24e1c44e4185a38e4a3a092c9e100ae2b12091c20903fa29e201bc037259a2b22090c177221a49c412f9420823700d41088c5a8233143c9d9410996922ea207dc66f26ad03e6000960e81cf1cac2c940c9ace250e2037c5f10641006e000801b01920034037925b0da90236316823280df006c9a480c9001a01a403783c5040255f42d7840e80df0324006801b00ce4d24034806f03c20ebc14891112a4a06ea037c0c9001a006c037817909d901be064800d0036019c037825f076101be01a816502d2049ca10808309d9006e000957d0002006c207806f0192003434c808c803703241e2801a80df032400d80e7035d006e00d82bf0002006c15a80fa80370004037840f0192003400d86992afa0236034935e80df03e4064800d00de0adc7088067284101be000957d0d32042407c80c9001a4e6407d955f053e01bc24d808d00d2080413e410981f203240068069077e00049cc800704da03eca3b86992afa3bd4aaf80a527ca0a7c03e93a9219e0e1c03793270e024ca4481849e81f303240068069040203e2080c1311de903e60648001102200349cc8067020a03c601a806904223bd40038165259e020c13e40ed815a02ac523853b14c9006e07682790c5a0324006939b00d20efc98480012bbe4a9cadc826d000e5c0c07d955f2afa01bc7a6849b213e006c13a900681db032400080ed01e203e407dc0c9001a056c4448cb081f3003445b97032afa1a6409a806e81e3000423380f115ca032400686992afa5c0c15f813110221f041258cff0a5103c6444883281db0adc064800d00ce5c0c00080692afa1a6415a8201102232f413e80ed0496098c62e40ef83360292076c2112c9d039e28f80c881a71b2c11040c981a6032412482431eb1034e71b8e5f048a032600095a88137000416040958be24c1483a40759c5e2b72037c65515e22d84b1e8b3280db09740e6405981565d2a01fc37f00ea190201ac0350002348a01ac03f05c600d46a6805905c64ee202cc3c72282269a01ac0591a3e0adc65c93d31a82095412285711aae1a1431d84770069016612a822f1aad00fe02c806f1a0a0d8c1af8d9b1a6e34a4696806d007e32340148075012a066c04d876310d609bc6a885ab2332355a04acd2906be0d74082406d9a520d7c1ae810504da07aa02cc06f06be02540368d291aa209e402c406d812a00fc6a8806d04010256129806f0b92025401f827c812b00040378cb91a52348c04a8d1f27a632646a08f671aad0256694825506be0d8418a82c5167d01be15f82b51a5a0004205406d943e039a030d3f717ad01661ae832703d60412021c02319a900b62bd8daa800b0574a5840038c721062000c00501f603e4001800100da0184016832d286245fa016c02d012a01b40028003004603ec07c804301da01bc84e815f0906445c89c946d0ee20b0c069874f0cce3bac7b180c90062428c066805880df03b404a806f00860ee47f840ed805a0254037804301da0f0c7f240ed800600cc002815f012a01b400080050006008c07d80f9008604643b7877101e21d3c8bf8059062a40047bb80cd04da3b42030c09500da000400280fb008603b41fe83151eee03bc00080ed24a2119c0028003004603ec07c81210ee61f24199836500da0b4c16187771106196c33f831107fa0c4c03082b904da4c0c08240ed81de4944233806f0772025403680010006001407d80f90086) (ReplayFast.packedGroup 6 0x14bc0af961b055501160228051003e34f41e18d59076e070a022cd3d003e01141e28c7a808b34f400f8d590882204c43d83c51ab218ec01a801f1a7a0f0c640946718c100d669e801f078a0f0c6ac83b724a2119c24881c2803f356400f8035101e0d6401ac01f0116011c0128077006a001c00f808b008e00946ac83330562356466d804519c1022e01a801f00120ac46ac85310a5e326c6e18dbb0d9258646d88081011620d4077408b8012326c6ac82b11b86007c6dd96191b62020436480350a6214bc04580ef81de1452045c009193600d441d8883000e356439c8d3d0562370c00f8dbb2c3236c402385350a5e331c0458dad080e127c607408b8a6a14cc01983a4808f00d400f8d3d00120ac46ac85310a5e022c64d8dc31b7631c4364819d2c3236c41df842d1b5a066c0238515106a1ce418a8cf123fa09d40c340478a6214bc0cd81b3037214540e788350fda204c02384412c2a36da0cec08b003e06da045cd5908fe067401a801f011631f40de800719b506f600f8d3d1ab200ac1df8dd5058e0f24704408b9a7a0ac46ac808b0056011464181bd1ab200ac194408b806a0674158808b000e33820dec3c91c1d022e6ac8569011506766ac8569003e00241588cad19521214045c46f10721f9c1c64035806a06740458d3c833b002450f8c5e806b00d400f819d198e06f41588dc31ab2007c6dd86c90aca070444188270661070632f865b0c7a1a1cb1941bd803e06740dbc80f1ab106760db819c808b15a402241b79ab211fc0128d3d1ab2371416287e10fce1ce441c82ab08de37541de8e08833b0ac46ac835f02c60672045c0e118d101de6ac856900120ac46568ca9008b19f423740358226007c69e85350a5e2e6424f8433181d007e69e8d590a6214cc297823500ee00d40228cc70906007c03480e118e2057c5068a190892284a00fcd5900ee01146638483003e0ac46e1823504da09d40528d0f1b3e020402381f30d961ffc6b188570cb61a1c40b4047810201fc17a4045806a08d429c9562806b356415880771b8615946db82d30882204c43d80352246367a01ac2750469007e03b8d590562370c2b282350a6207040e28cc71b3e120c365801f1b6e156c223401f80ee356411a81c51b3e070466382b11b86066c1368d0f0116358c05080a3036e06f469e8035021e36c400f83e3008a011c3fd8cf11b5a1fbc18a4077857208d46ac85330a5e11fc03b8069043e558c16e8c7b0882205441084cf0d0e0af463742dd804a0d7c42f8163057a364210fc06905ba35641a9821f18f20ccc6674353804a00ac630421f80c6356423f85330a5e0b1442f8cdd0fce2094267868706a60ccc1ae8cd71982087c9ee4077857208d41b082dd00ee31e44e2835398c2356423f802b058a320469e85330a5e447c42f87e718f6209427293dd099e45e43438c6f0862087a03bcd3d1ab200946e283330fc2217c39c82ab06a60d8c667807719ad0d8e4e28d4885bb356423f82b118d2009419982dd10be58aa1b0cd590572056c634835f88fe14cc297949d1b890d4e6e589c519950ae669e823501c2001c15c8d5908fe34f41df8ccb2c420f2466f42b99ab211fc69e823501c20ac4089802b10be0b141e48e0f1c020b746f48035085908d60048d59193608d4643802b09160b1465583330572317a199c48b0a6614bcb128dc485bb52dc1ed42b9879234f211ac009046a329400482b9057e325215ccd5908e61104409887b00120ac46568565224508d6247852f06b22f9a0eaca1f0859034e50f8006801300246ac82b11bee0ccc6f780d31be61b2416e8db5046a585c0ea423589121b2429782351072219c41d888324fa437a069c0091ab20ac46fb85650a6614bc1a98db5005211fc1c987e7104a0ae42678da30d0e034c6c582bd03a90ae623f85330a5e133c34382b91b150d4e19995991bdd0cce299852f08da110440a8821099e1a1c0008d8a862b14d4299935480130ac400483151b8600a41998ddb0562356423f832919ba383c3f083c90e720d4a18ac2b11ab214cc1db83c3078a376c7078c830ac222340cec0011b2d00266ac85330a5e00241db83c3078a4f9c0e183150d06133c40f88230e7220dc9ef846f03390c5629a85331bb23204019839f0fe62094b0b835c838714d429981c30fe60d7c18a8dd886bf14cc297868327be133cb118dd0838714cc2978819104a110426786831c010676acc8dd48013356429a853306be0f241de800918e236b4019839f0fee1fcc3f887a3104a1ff4a1b8db10662119c241846d08f658dc6638db71b7654340ce91f30d36358c2ab8d0f2782336422e8d9f038653ca198c5330a5e133c268868702be35fc15e8cc680130d7c1de8d590aca14c42978029066246741ee87e7107200246e5847f08de0d846ea4009805246743f288650fc21ce46ac856507ba0cc41af83c90a6a14cc1cf839d055600242a38c790bd6436c863819b0d825b4c63e435f9ab2159429a85310a6614bc1af8dbf00520cc4199919d07ba37643f087e51bd21ce4432839d0a8e431c704836189ca2fe21afcd591a5e00a4194435d8a6614bc66f96392c390d4e1558c8286670cc46ac856907ba00a415885350a620ef41ac8cdd06a61f9c7078de9107211bc20383331c110d6623f8d5886a7356401482c4866713945ec43319ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x24ba11ac22711361bc416640af8c7a02ba116c5a1292248ec11d801a843f149cbaf88972089077617181f303ba08162c38bcc83bb0b8c0ee412b869a0c9409582a1013507ce17185a103bb0fec44e41cf8e4e1c64ac441cd927a4cfa0cec58f0cca06720a2d15f028a167c6a94145a8860f4a091d5431155038603182010b42234a058d31b01c100e601c8a750162130453c4039816229e40918039099a2622091c123131207cc10c830922d9048ead680b194fa29e40e78a7b0e4607744c481230986132453a8a73039a28c410f80b110ee21e442387dd2c12081c0a28a62816308d453e8a79039e02c40ee8989098629d42648a73043e19bc1718a7b0e46185c2c486a5040a1cfc1168a62846b073453c81dd1312130c53a81cf14f617842f28bb2845b1cc4af241cd946229e40e78a7b121610a453e81dd1312130c53a866f099229cc091872300ae073453885e5230a02b43b5925d10ee185c10285890d4907360ee898900ae29e40e78a7b085229f42618a750cde132453981232a8653445278439089239e453b8a45093a17f40e68a7e83bb02c41868a7c828b19bc9b482048163077453180b11312073c53d8a79028a293c173843b0fb6211c091872314fa130c2648a7514e619bc9c982050a7e087e21085b327f1081627e975f036211242fc86b883bb59c453e414594f202c44c48123039e29ec53e84c3099229d45398c7722364cd4aa196f1073210e453b8a7127f229fcbaf86a10bca4e24a9d84e1107d02c653c81cf14f629f4518820514c6087c53a80b1028a293c33482e5110e1f5c3e987b722e24db40ec81dc828b29f40e78a7b14f20814531821f14ea01a4485814b2ca21b946ba84bb09fa29cc34c9759026a5182058ca7d039e29ec1028a63043e29d4518806914e202c41168a4e8163073c53d8a710bca29e44858429041a051433482e5110e235c05887d7048e4f52116c14b14fa19c40e78a7b0bca29e4531821f14ea0d54034890b0e46522cb288a7f14ae1c6c35187db0fa6202404584a70de508163448a7c839f073c1028a3100c6242c02b97031311081653e81cf040a28c41168a4f1a6a077cb2982b52cdd08b669a8219001a26241758e4e840b073c1858a7c83bb192452241cf839e29c453e8587028d073e031890b015a29e42128a630e4e29f451892cb131200e42d08a75039e014425d975914e5073e53e80ad14f21094909817385c61a62058c90b14f61c94538823727d100e65318069121600e402881cf1462293c63b867b2a860e641e08a7103ba59dc17182f314f651bc53e403994c600e453e962f045900e653182350e4219fc034890b04160db43ed880900720e641d380b114e21bcc53d40398e4201a4485820b06da1f6443987db108e29e490b814d26121c1c2638a731be24b340b98a7b234210a427e975f03fa16241e8921511e616e401c41fd8c26172490a4173826a05ca0e7c0691216053402881cf14620b940ee8a7117224ce41d38a7914fa1c1c263873f14e610846f888d883e707cc10c830f29424b0a0f9ca7d043228c4034890b00ce014453c820d2e0629ec9be926714e20e9caa19143149e440c52280c521960a4c0f596292889073e51881cf05c60bcc53e968d0459073e034890b00ce01440a681dd14e22e4499c83a714f229f438391430a7a01a4485820b03ba29c40f9836d0fb61dac0a68205107a131c0538a4514e6107c14992cd288905ce53c814d02ee05cc95491b105c6086453181fd0e7e073cb3f8a72839f298c17181cf0e0e53a4058930883fb01a4485814d0842109494b8a70839f485c0a684fd25da07f4baf40b194fa1c84034890b04160db43ed8809108e29e41cc83a714e202b40e781dd08060ffc0588051098e17841eb84fd14e604d48d8828d29825d7a146d21703fb07f439586de846b0bcc518422d94f6087e0a68069121650641cc8a79043e2e44538421f8852082c39280ad0bca1bcc3578e211506202c2c487dd2bba4bec17186cf25fa29fa102d29103e71c9c53c41dd841602b40e793e9230a02dc376876514fa20149809418839f109453c41c9826a43da00ec1dd003904061a68100838b000457380410df6442a0e1d5810d222fd425d8c02838308640a583a2837f3ffc1248e588207040c99d40d5907e21143df90e90636075c06a41bd8b421a4a06dc23101b506e633884ee80f7000421883b7077e00f491181b900f601fc9388b9c8373018c0528431076e0efc01e83bd244a488cb608f42836f242c1468950827708b411e4107aade041c26184cd17890026004813a83670024102419d801244120afc0092d0103be00493aa81c300243c340d980121d22046c0090f09022e004885280ef1084046404798b224b201ccc9d07a5005e1a880170002072402740178002011c00b8038808f0d4477a804e807306fc01c404580d2036201ac78311b1007e2b183928013007c9288009008a00d4643801f1a7a356423383b7193e58840238cab078e317a022c01f27ce007c928801f008a123403b808b003e34f41db8d5928a2208443e8683104a2174b1082b11baa376c60e8001052e3612045cd59003e011424680772c421a0c60d8d3d05623564298852f18ea37546ed80e10d9258646e5842d0cb6066c160888280ef00d469e801f0786337c1db8dd9008e0f1464040478a66) (ReplayFast.packedGroup 6 0x25847d482b51f9e02bc3dd888305f6196c1978042815f017c78b802300023ef40b0875500b9017e0578e5903f63ffc06982bd1f7a06fc0b190030186400415f82b71f9e3ea4365863d0722220c3aa805f018e001c0f941fb81a60af415f803503e7494480180c320023f3c36582b7015e39647de816301a6124c373893114021cb44cc40d3818640048018565015e39647ee96ab1b8a1f9c42b82bd1f7a1a1c9db81f2815f02bc7ff90030d06030c800855f057e0adc7e78fa90d9618f432c887b21fe034c76493c11ee207d6006812702d205940418410815f0af450f83c720063ef400382b71fba1a1c76480af1f5107ce15b8fa883a35a64995801e8313088c9ac405baea6350a00ac6db0bb6016c0318015143e06249288d20839b13644708a68838b126ca41809a832308c437d407b80f60f420a9c45902a606440d5d2c12ac90666715819380964a8a0c2c9e113f623f49d389f082e31ca4aa8414f890611f43668a48827704ec00d41219e2e3ef47ff8e59200630347fd404d8402048404c941704de287c00a827904ee52d48ea93cf19260132095c3c30d3101364ad975f0099048600093870401043ea89809d829e0a9200ac20100d2287c219810f002a494c04e86db0db20624090852329e658b420491dc813b00540878201143e149ca0b852b091e09e48ea8d9c802b080450f84330002005436d86d90312176c9288121013a0664a07944d23e2004c36b8769087d027600a8201143e1b6c36c826f0312494409091dd021e148c219827923aa32dc0d581f508aa476c8be809d1c560f42090c1d103f60f4200ac201143e043c29394170a56048400a82ef0b85048608785270a560804137827728ee10cc000812109fa1084233941500d22a641378a1f018e17240c281711e1e04ac0058fd91f923e4c6fd417194b62a7426f860f0b121a64575412b9f923e4c1d08e50824309dc6b3410f86960802060c171052101f685a8929046d00d69288001006901360828fd2806b01341e183c729ba01a40318035018201f4b298299056e3ef47c9967c80fb01340609541013e0f0c1e394dd077209e413a826d03263cbca0492c11b9201f478640c1809a4e1c04f83c3078e537403480630772596c7158feb2812225c9608dc91e1a09e413a807d8136043c060404d878e01349288135009f00040bb404da4a200040268587078656bc13a859d0b420484b5a800704da026c02780811bf20a8c44b8fbc809f02940f98fbc809b01340908275078e0ee41e18017285a4f9410095b3009e180c25c9599096204aa026c04d04da09d4003809b000228541b9879106e25ccc00980190dee433c95181df1552559a026c121078e0ee41e1807d01420134715965b0eae04ae3cc8e591eae00041218fbc809b01f409081370402119c33f82750786400c1e380011cb240047e78f17009a02f62a2807fab323fea03ec12104ea0f0c21680a500fa01fc2cf85c30a4e5d7c7fe407f80fa01fc1e18fcf2ad2000405e8fbc824300d41198275006a0f1c1dc83c30b42161c2ce8cc51b0651a49a085ed0aba223c63b8cf30ebe0c4409080a117fa4802090c5272ebe2f2c10f8e810d762562081cc430ca2109c48040bda9924bc4a999743112d02d679788710be60fc2027d45d25464ec41929481299d00d601a80b507720f0c1a6842d285a000a01ac0b507860ee41e3820104da00040038035013605dc3cd8397085a020450a804f017a16f41f288d905a2511c0c8810f024216847c98103078e0f0c43181cd044218440e289c30256400a110ca2b29563f3a0e2c8630c221b2c4e1900102570cac159412182ee596c0ee81039e1a03067e38fc51c9e3ed42a28fbe817b458428d8a090f06105a01ac4dd054e00d205ac3c3077230e42ba80630b461be438380010d2d01367fe8e591e2e035c7e78fbd02ba0e2a025c04b017a1bdc2f988c30af601349ad92b90206381c938825f04c20482026c0bd0dee1ccc025804d118615ecb50872b01c217cc05a80c11e5e199c97784d902ee094c12e9309149a044c09a8655098e12ec2868b930b6a311a026c04b017a1cac39986270dee03842f98063009a030488681772356444493892b10442199c1089309025604d4460412b84e240c409a866081832d6c025404d809617cc02680c0824317cc9ad90ed0ab903062f9935b0242012a026c6d50eb20714852404b817a1ccc31386f701c217cc031804b077201340608013127103060069201120240c444b935b26f1013605e80e100960ee437b85f3182257da025c00d007a02f431383cd0c9a003401e80e1017a189c2bd83cd0cce0984025965d0c3252b4892404b801a098401e866720c2003401e804d017a030414385f31822189c0318d43288a012c05240c1801a00f405e86f70b0e038406082610c4e26946c1842b20ce0f32060c00d007a17cc9388f2f04fa07bc88740bd8be6161c89f83c9078600f42ce80e1017a44340bb96a1024e04d493893b104c212dc0e140bd81c2161c89f83bd017a097c1308a02817b03842c3913f0be60f241e1803d02560ef49388f2f04fa596486481e903de030405e8c7726f20ad41a782bf10ea523cb2e8c232d9e114431a412b8be6018c608826d014a04ac7974097812e27443348a168543083417042978d120032146c32f27b108de492894505ca)) (q (ReplayFast.packedGroup 6 0x2f41298717256a075c0a2c31b18ae275a07cc213033a00dc4f089f9013227fc28589f304724a343ec88730faa21b44fb818d09fa16dc01d89fb0e2e4a4c30986ef0da21a0c4fe8a1f0866051205ec0370b6e27844fc803b13f602644ff80bd03160a2c109829913ee142c10d89f3251a1f644398855250603a44f880f925250a661458213031602f401b85b713c227e401d89fb1e5a27c405d80e924ee03e62f380f88517062c01b85b713c227e404c89ff007627ec47e8ebf051635d493b8f2d0656179c4f889d7266626da145c03b11fa062c05e803713c227e44fd809913fe086c94688cb0d0203e44f8421b813227fc4fc850b13e613f41938930831700ec0c5967d06960a2a0c5c0bd0316084c05d80e90866010a074c421143e03a20c5c09913fe00ec01b89e113f23afc10d832706561b3c4eb873f03160c7414f80dc843700ec47e809913fe27ec01b89e113f24a3434080f8830b0d3449840bd806e278401d89fb013227fc38b808f017a028c47e8ebf030a086c6fa80f88437023c05e809913fe00ec4fd80a3030a23f44fc86cf0e8603e20c2c8fd006e27e404c89ff007627ec4f8818525c21b3c87540bd811e00dc2db89e113f202644ff803b13f602f44f8967d0bca3cb43dc92930a1623f411c89f2817b023c4fc803b13f649bc4db88d5014623f201bc9f9007627ec04c89ff0e2e00dc10d80bd00720674689884510e617ecb3889b713462da44fe419d93f200ec2108599294902f600096ba806f27e404c89ff007627ec45288a711fa3afc1a0803725b626dc0be8d13234200e428595ed017a27ca01bc34100763afc4fc809913fe275c01b80392b56121c0d782530e1100de04c89ff0d460d5c1a089f911fa00ec75f89fb0e2e57b44fe96bb098e0bf44f989a3138e04dcae7819d098226dc2f289f513e20e9c01b40bd817a360a145c437008508e604c89ff06560cbc4eb8039026e0ce207cd26f136d026604c80f9045222744fe89a313c200ec4fd834f2b6613f4aad89f9243a1cfc4f88d832d3e3afa114c099069e0e12091c301024100ee11c812313f208a42d089a51b06161c4d1873305fa0a2c4e380bd00761adc4f8403b8b4227f438f806311fa083409184250a7e20fc8b895f1136e00ec1e196448453268c091873300c623f4106822913e2109411c830b05fa27f46c189a5138e1c7c14580bd0a7e20fc8b895f1136e0804331428b8e660d1401d804d0dce56642fc86e084735ad4091422980c608045e44123853a27e44f091510fb6211c393812300c623f4105828b1b06269411480bd0a7e34c402688da817b02f44fb42298516360c4fc812313c208a439f84fd04720134a9b42398246039a114c72b00c6108469885f11792340caa195d1047208a2145d4e90e5e048c31540bd889217e405e41238b4227844fc806311fa22742ce812313e2109439f8d83134a13f42c380bd0e560a2a05ec9f7017a4dca145c59d0dbd048e21889fd13f2268c2c489e11b06048cae88311138e475c4db8075007a01443c7407580ea0a1e0218277878609da03ac075077209ba03ac26f078e2d7c031826f078e04ac14384211b06269405a8d3113f201d47274287ad6a018c14e875f04e3443468d426f8256013413b80430c5a3734abe8277143e03ac034804d025627f47c9925304de09c213bc3c5025655f413b8177182509de92883b70256124413b8287026a360a143c2bf1c5109de92884932afa04ac026813504e32274ad995c5181509be00382bf1acd04ae09592510d3216841dc83c72eb2550401a862100863afc1198f93025e236211bc7832d3908865a78594843f24ac5aa842916ad030e18c8b6e809b030c2c3804c83a3158c0e84193832600f210bc063009907ee7e28e4f1f6e3eec2d588ea83e70fac14541bf85a201ac0c48c66834b17cc2f785f1264253fa0b1c03d0af6018c9f2804b0479058633393b1255d053e33883372a7e0a7cb3c94f7256600b48dd4121869e3192087c10f0ca5034e9c98729069e1bfc2bb9640817b1ae450d40b5a4ca532c22688d8815f308c1a3407f8e0e085c20f405faea6381a021d003008602bc7ee404380be3c5c03f8e590046010c7ab80011f7a058405e8fcf056a3ea49dd91391ffe0b0c13580b4817b017c78b807f1cb200047de81610d0e053c7fe80d3017a4002069c00100be56640908035034902be02f8f1700023ef40b08687090615a49179763263e3ea415a8fcf0d96069c14d8ec880ff010c7ab805f1e2e00047de81610d0e120c03f8fdd198615a49179763223e4c7c1618fa90fd60ad43a58fcf065e0be203fc0431eae010402f80010376381c0348f17078e0eec7ff82011fd2400403f8fcf056a09ac7d486e907d501fe02f8f1700023ef40b086870906053c3658ffd0cb6220c41384d300fd010e02f8f1700023ef40b08687090608940218e59015e00ac7ee83c71ffe006c63585711f520ad47e7814f1ffa56645498ffa815f010c72c822500023ef4343805f1e2e25847d482b51f9e02bc00d83c70a3e034c7ee40af80be3c5c0008fbd02c21a1c4b08fa9056a3f3c0a78ffd090602bc08e8a61034e3fec76495991fba09e4069d6d5200102be02f8f1700023ef434380431cb21dc488c873d0fce447c3818fdd078e3ffa021c05f1e2e00047de81610d0e120c01180310486) (q (ReplayFast.packedGroup 6 0x341e3800124a201a41dd804d00ce010c161861b00be01da161c699003655f457042c18202003215cc0ab24b9076e30681da8563179c05582a188520a82153c567034d0a96034959311390a8e2f3871d0c2d041e2069749020d0a1e33891d684b702ac9894213841a12aa100c14d172102ee21980ba82471bac3778616821b0b8c08040e189fa485499c40c595ae043407080c500d21a244a58ba304162f9c1538727044a048c4d485890545074eb05803882470b945a9968b0ce2528c5bf804d02460a545f6818b0bb200e2062c027001a038456b80c517460bc40008e4e818b2b5c086966d0e6203142d08305040208b2062c8ff018903860868ad701c2009c02b894b04b6043456b80e1004e015c4a5806317d2074c02881450fb221cc109824111521084ac894dd17220d9a109cad701c2009c02b894b00c62fa40a287d322e2074c13f810d00a20894957926d17aa10cca6e82e881c30144086868917462b5c5f382a517da0a9c15882b90e5e084c07092af07a20c3414342b980d2252c5f4960b031600e2158cad7021a0a9c1528bed17ce1a245d18069129616842cf8be92d42582cb9c8038854f2f9c034894b00360904af385a116a62fa447f91030086361c58f42a5821a022e034830d01150a8e086829d861a1a620fec069004d0436151804303fa018c4a58ad717ce04341e483bd0c460a9402b80272e062e8c14e873f09fa070c0a693092e72485411042a580c6252c0218be7041a2fac2188bd5230a43a44d287d92e0659a45d1410d8546010c56b801b021a01041df800d2286070a086cad7003608940fe806312960a8c021843117aa2fac5f3810d054a015c013970317460a7439f96690fa6070c8b8814d24da5ce458f95d704410a965f5804317ce1c7c2188bd500c6252c72f89a50d165c0c9f48ba2854704340fe82138842018c037845e83fb07f427d88fe83fb010c5f58be90e3a496456b8be7134a01a44a58437041a084c5d1829d0e7e577410d81c309fa1f6499c8873183207f42d84213934a507c086c10d0546269403480c504250a8e08686f917d6108447f959100d230e401383a723d104364d280630e562f9c3998ba31296082c56b8beb2cd21f6c42382a308be1bdc08642a38dee1c4c021853f03862694110814d248e0a5e0988dfc84271bdc5d1829d00d2252c5f49259292e2f54086d339038503164a58ad717d259c45f580c5163e573c0c280ab16a621dc437876b22e25ca41428027044a086418184ca818b2fac0218be7086e13340629349004e08640e18bbf03b2084c90b814d03d64d1c68591ed2e720432127c04d0c5901ee03d83d4844f1de4240811c843f261c4b1897e82f300040bc41898a560624b6741ab943e06aca5582a3043e089c17682e526be0a5c27442278356287c00694ab0546087c1e4823307824c14152822700a2162412787950f6a4db415382ab2e32053446e929685572fcc4a6842917e10a9e5448a1f03560034a5582a3043e0f2411983c1260a0a94033965b26be281c11586390a5a300419e84c72e32113447f42a5964a2c9c2148926854706ac50f800d079208cc1e0930515ce579cb2d8a51260a2b9c61a405f80be53f214ecad705e62faa14dc4fd064e4a22101c66b0aa6080c04542998cd6193a118c01304624b220bac06721c258540ba427b86d64eba0d3d6bd0fd61d8c0d39649001e09ea145d0650429085e10b8374802b22bc00a84b8847319bca68421b85e6163c98c836d0de21a3210ac69915c1084e2ab85530ba212da103d1b52e320ee492141878262061a0edcb9528890766aa184368367006454841ab8792010a0c3c34d030d06762f9870c83233f8c7888fe71ea631ac7d2418d80021a620c5c13108f101662148058830b1c745b441518052076a0a2c725040d04ce10a851081d3181c0d940cf86ca12b205ec20d09390266000819081170d3c33a403b869a04ca01bc6f50641009e01d89fb13f202640459373006e27844ff8039065e4a24a5284211a321f5443687db0f021f4cb0588fd0e2e02ec4fa80bd13ae1a8c2ec8dc1274a3a1c3698605004e44e433480ee817b27e404c808b26e600dc4f089ff00720cbc01d89fb2c1623f49448421294a02ec6c189f51a321f4c8b887d70f6e268c05e9651138e0b3c9b6866903b208942df40bd943e537205dca1f01764a5c0a881550355022e4fc803b0116033ca52408b813227fc01b89e101d202f419589d704ba26dc193808b0b6e27e401d89fb114a229cb04817d069623f2067c03b019e3afa074c08b006e27844fc803b13f635d494488fd294a033e10980bb014603a2045c0bd04a600dc4f0835513f200ec4fd809913fe1c5c27e89f70a1627cc06783f70bca108c2ea92a1168a4a6434f844913ae27d4195928d0fb61f4c40487bf01160c6c25381d70805033e04c89ff13f2142c4f984fd019e03e60478184819f02644ff80f90d8a1b3c4fc89f7031a13f499b803713c227e494687d30f7e1f6c3b580bd04a602644ff803b13f623f475f80cf0d02075c0a289b681f327c405e803713c227e404c89ff007627ec07c88fd03160cac10d89d7011e097446a89b6831700ec4f880f91d7e23f404c89f913ee062c04789f9013227fc28589f309fa06120c5c03713c227e404c89ff007627ec9468681136e1f4c3df95c10dde) (ReplayFast.packedGroup 6 0x25ea051c00912a5027e004843680db00244994069927e0026000800880c70f5c19f406185ba2bf42258afa802b3f541248e5080134e1c50f800901d609b4031801500da541c06d806100d204ac49180352af901a6036806301464fe410b8a1f0092054491e40158176005428b81530d32018404f803502f6287c00483cd075655048e98069033e372424f419f9b925b3a034c06906cd05ee50f80092c4d054e50f8009014605ea06dca1f00120b2c0cf81a3036a054c11b891f08264abc8ac8c1101b5067e0cf806c836b002417f948f03be1b72090d65b1c563faa00aca1f001203ac1a78217024201a404f89a51b0600541b740b5874e02d20c8cfb71ed619cc7e24159aafa05647868fb71f42469c7e34159aabe06440da802b02b23c820dac01b036a3c747ac901512c23eba0dac1d105b63d6a02fc3c500bd00b67158287005906be397804d28de46ec91d81b8835b06b4adb950e82770134adc813a835b01342cb4173809a4e6a0accef31e3a08bc7854151943e002413a80ea829f157c01081e2827f339410a413d841a4c548c24117892e11c40624115878e093a087c04d04f9041e10f91cb03e1004e009806a81a73b047db802901a5038e57280c4806f1c0401b40d39f723f0c2b78fb6819f11fc26a40c79cc63d6c12182bd1f8d02e61868699078e5d6492840b380324d2a04ec13d027e1d12036c0090085018650f800901d501567e38fbb1f6e3f1476085650cf1014e7c9802680933edc7278fc511e23daa012c02507250026004834f000200243608277143e085c2198053009209f42ea81fa809309dc00480150092014c0308055143e01a404f826d251e0f44957801b02b101861a580690012564c54c80550842018c2c483bd00c2027c136928f2402041c6214061943e01a42aa405380120a94024c0090406034c34c4009869600e40048ae305c210842878049065e4a22024c0492cda0024562404985c200240248ae105ce01a48aa4049801201a46b08009069601a4024832f2825012600482e115c20d2c2108069099a4f644bf400985c20d2c13b8a1f084201a403180c7001209fc2fd8a99009201845e889eb14d62334467831f1a26210c41f87b70f7e02740298b77066e097403691db052a0a7c11282c91695014e68988410efa121c8b381af07121724129808f02a206b408a96e31cf6014c163409d8bf601a403182e3051e03943388231013a038cb28829506322dda030c04905c2018c00485fb069601a413b842100c213f49b98221098612541668bf280c3018439f404985c200242fd834b00d22a642108433009202e405982f126e64a24abc80cf085d02e65a495790bca2e82059c049069601a400485fb153202e421088d72ae617843eb824d052101262198049001217ec170834b084201a408780b3048254ac39f40b38b120b8c34c80b2821f00242c48433009217ec5d681730481033e2f092b2809301a401384cd05c10026170834b084201a403180490e46002408b82e71532043c067873f0fb221cca9584cd043630640c286c91381043e391842100d22a645a4853f108a21cc2108069021e13345d6411780120b841a5842100d20b8c9c380b3169201a4210834b05c2012400482e3270e02cc54c872304ee287c29f884510e6043c8e582f7120e2f4c08b8317066e06d2087c9b5030a27b2059c2f305e2366482792888013043c0fe810f069601a4b368a9900920b8413b8a1f0842053c0eb800916de00e408b80268013179c171806915321c8c210886314de2dec338817f08662ed45a480b3001214fa0ebc14f021e0b8cb36804905c20d2c034833703ae218c3389533053e24b20ebc06915322d240dac5e706261c8c210853f2af220fc122917110560a14936828103ae094c3a3947725362e9a0a7c10f05c60d2c034966d153201241708277143e10845218b1b136a0bac5848117029e2c2a08bcd13108221b43be850f065a121c0d786a302fe479c1c491b70b96023c08b81ad21b9043e21082e1036a1cfcb368b1308420b8402481b50e460d2c034966d153214fc4228873021e45920dac34b00d259b402482e104ee108427e822116924dcc8a884950fb20b344398fe11152043e2c482f480c301a4031928905e22bfa024c2ef2cda0b841a5804903be0bd41de95cd084201a416984db00c20bc40134061823200e2024c00105de59b450f821705ea0ef4024810f051e5cbc167404985de0bd41de80012cda0b841a58a1f084201a403191d7173a4a8c030814f0092475404781b50eba0b4c1788995035e276a0dac42100c606d417442f584ee287c555801a85df0b841a5842105ce01a403180e505d20bbc17a8119099a315217ac4cd15350bbe2668bce85d301a40318995144e04644f542e185c20b9e000938685c32ea41708adc83fb0bc40fe42e580023f12170c43305c20d2c0fe82f105ca01a454c842117b6179446b82418b120d2c13b8a1f04820f44912866724465b64b2b809d060255641668fc085cb2ea41a582e100d2166c54c84212ae61f64439843306922b72170c06318010876ba0821c85bb135cace844b0a062902169c06900c6289c62284c318a10b3e210806900c6009c5d58c010e7e132426184fd018a2fccae99371089246e213bc00104ed0b362928220858f01cc9968cee858b426440391a080bf)))) (q (q (ReplayFast.packedGroup 6 0x1db4b948ac480bb057c06c8d1d013a1e4a018c15b1756179c03480ab17521c8c140820d118e2324041805100ba027c0a4804f0a7e084ca4a972b107e4b7c2af91710f7e46a444d8571006200fa041c02105022eac0348ba9041a0ae493984fd1742061c027cba9009a00e4084952f0a1a05c40628203197500861cc8083009e0082048c09f00b9013e0348ba91756020c1cc804f0562162400882970121013e0988051009d02460858cba81070e64019c02717560a040348ba9137a31dc5a18e791589008602e815b05022eac5d4804d00d2008433f803309fa081c08440338bce02ac391820d0a7e497410994952e564b7c0f0402182b600e403480ab06b62ea45d587230502083446388c9175a32ecb63814d03b24b345a18ba72a5e573cb52818124ba084c41f80d9004200cc04881430e7501761408042807f16b4039802100ba1cec3a6875121fe213428e81830bfd00465628ba917561c8c0d5828101060144034820d118e2324053801d0166104415490e101e600e4065853f0b16497415c883f0126024405480ad162645c43df8745002221a4401803f01aa2e9c06180ff175e4ddc088829506322dbc35e819681ff10f40828699069e2eb42c78fd481ab0834391853f108a21cc41f882b09c64a7437786a902465cac2c685d2807f00fc9e685e32e55030e06a81110c664e5414a80c3175d03562288457018a12ec5d240cb8072045c5d440a780ce2eac0288ba900d2059c065816702de2ea45d5872305020144034820d118e232401c80ff01e6029c08d822b03da063c5d3952f16de0414b52858b24ba0ae43558093012202a444980d481ff03fc1408bab175210440b2822b0c7205aa0b2c05100d20654a97925d057202b45898ba121960efc20d40ff97562ea403483d701fe046c2088089010a08aa08dc03902ce05bc5d48bab0e460a0402880a7045607b40c78ba712362dba053c039175201a405381e924ba045e27e850d021254bc96380c481ff059c03380510197046c053925d09fa061a059c2810086020c703801d158a0a045d5805100d22ea4106809f077e02cc0ef82110196432c20f8b132cce3cac5a140cb80721c8c03483d707ce2e9ca9784e305721a843558b13175e10f45b740b3877e0f1404f80831c0e007456281ab05022eac0288069175208343e181eb16863cac58985fd219602cc28383e923da154c2c1833b1976045c08096ef0a4d020e0b680cb02ca05a402880691752083407f8ba5045a019c00c804317422b1492383bf230a19ec25981b322861d945a1961522e24cf4041819d162503fe5d48069045a010c1e4816d17521a642608bac819705a40288ac5175201a45d581ab01fe032c34c8cba81ff04c401c80ff0252029c062850d24b9032e0d58bab00a22ea4208822301961a645d640cb80d208342c7926705622e840658b12845b34fc00c825c832f065c0348337182e552c96e8b1284430134103cfdf2ba5080e1d3948c82e305c406241cd839a1a9402684b883c3157c6174015802a3ed2096c337025907360268602837f0134b514199809a56e20c9d545094903b60768230824b049403440058916001203bc04d00ed05e6245976282eb08940b5c09f008503ae10184d901d607320a3cc5506d2313a096d4c904ca157200cc4310031045613095ee821702e41e840bf857e001c08740958e5e01341168307294d02361ad80ab0119016e127805b00962e74037c0750079016e006804d00962e7402d806f007a585c103406f80ce0f040b49719261211740ba825504ce221202dc04d02ee0f040b5401980b6006403780bf02160254000803c821705349549296812b093c05f806f00b617c416883cf012a51748bd861b0b9d02fe02d824f0782346c2f888d903c205e2037c11500b60064954812d1a35016e127800100ea01340a385f105a200340cc803c803301bc00c805b009a051c215965c803300642f882d11b91006602d804d028e17c400c810b11b1016e2f8805b017e1074096c3b9049d02fe928805b80de1cac2f882d1017e04c4295805b0a4d02fe2f882d100de1cac098803903261ccc05f86f7267204b47e941938262088433b805ba6b20f9c02d412d8262041409a973f018a521c23540bf825a17c41689421017e350c2f882d100de04b40c9942100321f3c46c92af0576088c01e8271049d064e02685f105a201bc395812d02620aec3168271032605940df81690782020cb8b96150a56076a096c2bb0be20b44026806b052201bc39986f7028e010c31683b9033210ac68d971703de02fc1578897025a085c0fe91be852301342f882d1007a0f3c025862c84e30f1c1dc8270808f4cec00c8046851f5c0c00640eb841603aa004c00922410a1e00482aa8503002427441d9801207620e6c0090399040e004810280ef002403b427780121d7a003c009000d09a600484e6836f00240db425d80120aca126c00910a101f6004807c848300248fc4237801233ca119c00904d108c60048908845f00245ee4225801208ca10fc0092955085e004890083ef00240fb4203801223820fec009085907c600493e483c70024a0e41d7801250b20e8c00926bd06e60049206814b002405241b5801224720d1c009124d067e004896e82f700244a84153801225520a8c009122503ae004891081b700244bc40bb8012) (q (ReplayFast.packedGroup 6 0x3022003c01917f5001600c800504ea09e4014955b04da005c37381f1070e02940eb80150a32073400080070aa62aa411e82c2800f001c04d82ad004a4abc4f1800e804b0004003815708ca126c01a82c2802b001413695472191003e00c81748017006404f400584f2007c00380050016017c0008035001e00547318fc7202a05741248177134500563658f9302ee55f434c8a28801f389c7868f1d047e092410a400b800a09e400f802908ce09b4003800b1e421b2c022400b800a09e400f802908ce09b413a800f002a3de47f385ad005619cc00580190056119c1ca87e10fda1fac7bc85ad004a3fe403c83df07ee05d2012c4fd011e0f5c040969503fa4d9c0cd8047044e0cac0ad80012d7600c2005c5670015005613c801f000a1b2c000801504da00a402480a10102003c0128526809302940cd84671f6e1a1c32d88830eee04740ad815d001a394a012cf6f1fb6007c365856509ae43d200ac279003e001436583d8801f001c24f400ba2560e52002c279003e00a41368275000e3c3c7ec8f6d0b5a00547ea80351f92001406b83a8800b00640008fb51eda001c7878467035613f47e48d27011e39440ae8565004a00140bc87e1001e002c07a80f721fe09641c780ab03fe02c200ac58904ea012402f8001002a04fa024c58904ea2c3c13c801f1a4e3f640038f0f0052119c7e4931f2a4600ac16c86c70a9218dc3bf80e900021f4c00a869902a64bec4868bac808f2e0c03682c50e862df49378b0c808b3c4477b8567071a44a49b7403780320392014c0c524a2001caaf401f803e00dc73082d7000e3f14768805f1fca00a480b80470ad21a1c0224047806e398402f8fe508fe405a022ccdd0fce215c022403785ca00dc809824905c60a2a01bc0371fca0b9480b8dc508fe48c400f85690d0e01169db82b71f6100de00f9253201e0f0c1dc801f2c2e0064021853d1fe2402423484a3006e089405a8bf0806f006461392652b21007e000801f02ee3c7c7308fc502ba009a00fc00d000200640d580191f8a3c7c02f8fe5090200ac0ad901320c6007c34587eb0fce405c34c877910ae20949db811f023a196c0678fb101e6066c360850f056a10448078fd72732011c1318aea804700640d5401d8d921cfa00cc0012d6a007403a80190046011402480370b42227463b94bb0385012600c806f2b1e16840d74045809a18047278fbb1f6e3f142d58894806f01d400c83d1003b00640378075006e0ef44b84019801a00dc1e481732bbe019c1478019077e0f141608051084200743008011008a012439580e7037e4b5c09d81a901a501165ed817b18062b7405682f30089012601c828d00922b8c1798c0a809300e439f8119036e04f45f040478a4e51dc12540378c6200dc02d97031b0500de1278019008e00dc00880430b42090416080eb1af61f5c2c4823700a24352023c07500de0f5402581e4807b02ac9654023803200042ea804d0c02008c1f7808524e20fb401e805100be004c1118047009e3c3403d802b0321011eb5a80370d325ad401b82c104ee011c2918b990189011e02183bf0582064c87d403d804601d401e8bc707d9008e0488049057e05dc2ea809100ea008c024803d034a011c2d08f2f057e0ad4892905f2cb9011e315872f176e05cc01e8065244a05dc925804704790126011807501220b04006970300ce195c01b8199049e05cc10283bf26120d3c03381892b1e13dc95c8255093e118201bc3c90b42020a011c0750baa008c02882c1001a013cb8180670cae01dc1e480372dd206240244077801a019c16085d5009a066403b804909ca0624456872b037e554409d87a880930034033801d009a180427b8255201a072c0c8402381220afc03a804d0baa01242728e4f0c023c3471a8023032102462ea801d021d01ee6b4804e808b300c05b817a803b06f403d800d04da01ec00c8001058200741e483c70782010cb81804b03ca075413b845a803b09d403d800d2e0601ec00082c1003206b40478095008a381c00e824f084207545b2819924e20c8c27c975f01223f4a022c04500f5025612784fd2e0601ec00082c1003206b4047804d0c0210841e281d503ae14ac5b280450a4e119ca3b8a01213e0ab419280911e1e466c7eb958b1f99024652d823101da073c109407b800206f403d408384ee010a03dc083297601d403d809103ba058a048c04d1f8a01d47db85671c9e020c2338601004a1f94432826d225e3daa03dc07500f5020e4d2800702ed01a6146803880935714024404f9f6e017c727402183a20064120401180422eb4b638001006204d45d48021175a1c7c0088019174201a41168043041a05dc65d8051077e0b040a6918500724b348748ba7108a5a92010c031158a0254008c031002200845898ba917561c8c034822d041a020c5d68cbb2d8e053414b803901220e9c027971921964b3429f843907ae2e9c06f883e810701a45d4822d02d600c40088ba904022e9425d9759018900ce1d39374806301a45d4822d006226f40b58027099a58bc5d64031975200c45d4801900422c4c8658069004e00645d584cd175a04944de84c92b9a19bcaa19371018a055421c9375174e511405e8293175e51743524031874e26f2010c083175200c40348bab137a008440586f317420e9c01940838062009c03482810156) (ReplayFast.packedGroup 6 0x1c00980270986027a009c011000e007400680270e4e00f40244007803a009400680270026006401780110e4e0bc439f836d09fa13243ed80070ed6088412d80310232011a017c019001a0c2c0174019803a00b4013800d004a004c01a825b0ece1edc3b291710032201463b8399258a0e9c0284019806a003400c8029028208d2009c02d004210840428b91074e08e401984af00260f4a019c003014900be0048b9d0035005e00d800dadc2005c00695ed0071005e0178017160600340648026802f009c0f1800d013a020456e81b5117222ec6898093011a005c55c400d802200bc04e808115ba06d4b708ae3001a582c06e8039069a00cc04392891d8e13f42bf805f155900cea118ec6801b0204008802f013a06d45718add29a6074c556800d1d8d00be1a781cd2dc1005e19a817d0039002e078800b00762b8400e8add036a1304075809d00221c94214805900fa468427e806102664e5455b92fb0d022b8a005c03b002e00bc019842100162b840d095430082131c56e40418caa1ea2017c01d005e00ce0408042805f005c0da84210022027456e8039117222ec017808315b613f40198ad880775b0c0134033809a4854a6a402d899a009a009c013074e01ac1e292010e0e0b42012c209004d00765928025034600ec01384cd165210a4019803903fe00741398b2b012600b4586403b803a1a24551803300722c9459484c7163e00942c784c11642485c0a6803b163a550c020823b0046006a020c02515462ca42c7801d04322c9401980390982131c5908b1f242e05349cf823b025200ec58e83a7267201ccba981f900fe02240f5403b83460094056863f1c42140c1cc92cd164500ce00e83432bda2d6200ec025009a007c00881a304162a8c3928041164a10a4b0580430072002c0198b29001e007410d4033964a582c01c842900a61cfc2858501163e2c8c01d802700663f82029c2e305e2040401340419656004402681a315462c9421480430016010459482f3099a130439f802701c22c82020c429008101160048698808301340e6829b040d00b619a96728057007c001858900ea213c10b840d0bce02ac016828304a616b40278041030a1c74015886f1c9e495c7db805711d6025c0774041815635744e8824d00ae0ac2016c0ab0bce1e9c8b8876b10de5ca415193db144100567d08fc70c7a11fc00a40098046167c0208009235604b415f96c3045252eca6b800305aa016a004c005009a0adcb38808b057e0114016811500110116008800312da028406e8fb500aa0cbc0fd4009aa825cbc026808b056e167c001802d0272098404c97430cce0a641e68009288a1a6c22780e2800700041e38003008305dc0294003857e000a015c3411145000e00180010255000e000804d07720f0c1e3804f24a20194a5d80530926124409781db0bf2000c04a80428033027402082f705da011200ac6cb00e1003e086889c801b003c00a89a3001a04dc7c94015836a0b8c00884290e7e010c00a8a1b08921bfca68800a802b005c50e4007818a0054003800f826208440008710800f00ac0138011013a0054393820f099a0bc402b826900c61f6c423800706224cd4aa18017003201da003c011013a1c9c17882690fb61f4400b806f0842023c007823900ba1124003406f8022027439382f104d21f6c3b580570e7e034427e80f8802b01bc01384c30029012601384c3009101be0c5806e806719bc01940a580460f32049cd1310821df441f87bf0a1e0c641c4829502260d0404d408da5b62ae202cc7230bce02ac02c81c70ed61a2c43b93da8107083439191a10e8601f62f3883f108a212c8b890e910e61f7444d883d115218540a7836c80e70e9cb8c405f8cde4d5c22481b100be435ca6885c080cf1c942f388b5113609243d24063807e393a02fc44901f6079c27a405d972213c41d381ef0872018c20c404f800a09f2020c02905d6013a01fc04100be557c01f80c480b7041459d80c4808307d405f403f807e07d401f826b0136003402f8f4d0936127c01f826b00ce104412881f704ce097c0e0814b2caa599c0e480a5038a33f428c805a807f00fc15a804d0116000403e81bb008201cc703805c80fb017c011815880e709ec0dd405da21607cc38392b8807f0014087402f88521c8cb52884510e643a441f87bf22e2212c0c08503041a0d6c2f380ab011a0a148d4805905724b7c9d69495005e15c403980930abe017401f406985c605dc16194bb056e0afc00291ab2d86052403480c7145601f411480b901fa279c23f8bb880fb195403e808300ca11b423f9217177247941e18ecb1cb603340214069ad860b8c034958e81170014b4b406980d2022c5714069810204040538069145d029e053828d0021029e5668069820202040348adc814b5d64011829c803300640a3402d803200b2051c0190241028600c821c80130064004409f80320a1a04ec01915bd025600c810281230064690408f803208ba042c0190449020e00c8aa88103006410f407b8032596a03cc019299d01de00c955680eb0064621406f80324aea036c0191c55019600c85a280b7006439a405180323082027c0191449012e00c8b62809300640cf404780320542022c019139d00d600c80da8063006405d402b8032028a014c01916d5009600c8b26802b00645f9400f8032))) (q (ReplayFast.packedGroup 4 0x30d42bc9217009e0074129800b2c7e007c03480090006018c7db8f550ace44c49ae80c5005212f40254017857e001c000800900f6000c03682b51c0a05dc44b80631e1a3e847db8cc91f8d001e01f8033001a006c0008017000e00041a0802704de48941e8924b2d6200b200bd6b104de0f42003c18d0032005c018800d0022001c1788b38802f00640188017009a0b8c0028897006e00b40179659009e00840068011020e08cc54c8327069e0ad417882f305be0c5c392929502fe44940578a290bca02b43e98a1707ae1012018c01905c600c200cc00100c600640198fc704de55f47db847f037100660268001007e00d40978019011500d602680051d82018c233801f1e1a3f0c2af8fc704de3edc66481a71e7a3e82019c001006300fc0bb804d0116049c00cc26f05860f44b58801902c1002e13f800a805709fc015400784fe001a00ec0c1003900be12b801c805b026400e40278f220072012cce700390086937801c80330a2400e4013801201b2003c00100220034009802705e201140038f4f173a085a003c045005a007400680070022009c0a287d910e60bc40318723048e00848b24013803a001c2f38025001a10a4055801311ae55cc03182470fa645c41424013815610a42f38067048609141504007802659c400380748027) (q (ReplayFast.packedGroup 2 0x2e00380230016001c000800900da001400b8003009a003c15b80a1112e007c7db8ec1002a3ed2007c00b001a00440038001001201b4002804d002e026c00c8897001e041c51582f105e60a7c468401980063c34419801f1f6e3b041538fb48017005c000815b000e002402694bb00da004403d807900ca) (ReplayFast.packedGroup 1 0x70046000400580070012000c0268065002602441a096c308420dc4012800d03be028c6ad80050055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36758 : (runProg 6 (evenMask 217) (s36758,get4 s36758 0) p36758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h82 h86 h88 h90 h100 h102 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R (R Z7550 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z5029,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2001,Z2001⟩,⟨Z2859,Z6663,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3847,Z7705,(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z5166,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2151 44),Z6019,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3079 44),Z6825,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1424 90),(R (R Z5308 u84 84) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2351,Z6288,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7075,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4906,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5674 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6456,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7427,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,Z7584,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5052 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,Z5835,Z2030,Z2030⟩,⟨Z2896,Z6727,Z2896,Z2896⟩⟩,⟨⟨(R u86 Z281 86),(R Z4056 u84 84),Z7746,(R u86 Z281 86)⟩,⟨(R u90 Z1264 90),(R Z5209 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6873 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4778 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1496,(R (R Z5475 u38 38) u102 102),Z1496,Z1496⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6352 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,(R Z4926 u84 84),Z682,Z682⟩,⟨(R Z1788 u36 36),(R (R Z5717 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),Z6496,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3524,(R (R Z7489 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7633,(R u65 Z117 65)⟩,⟨(R Z969 u81 81),(R Z5072 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2104,(R Z5859 u112 112),Z2104,Z2104⟩,⟨(R u49 Z2930 49),Z6783,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4237 u84 84) u112 112),(R Z7850 u122 122),(R u79 Z343 79)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5256 u84 84),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2248 44),Z6123,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3177,(R (R Z6947 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4852,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5596,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2509 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,Z7135,Z3323,Z3323⟩⟩,⟨⟨Z715,Z4965,Z715,Z715⟩,⟨(R u100 Z1854 100),(R Z5739 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),Z6562,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R (R Z7508 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3810,Z7683,(R Z167 u36 36)⟩,⟨(R u86 Z1053 86),Z5137,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,Z5959,Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R (R Z6804 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z392,(R Z4660 u112 112),Z392,Z392⟩,⟨Z1393,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1393,Z1393⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨(R Z3225 u122 122),Z6985,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4883,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5636,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6408,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7350,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5003 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6604,Z2806,Z2806⟩,⟨Z3632,(R (R Z7527 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R (R Z7555 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z5036,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2006,(R (R Z5815 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2871,Z6691,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7716,(R u65 Z238 65)⟩,⟨Z1168,Z5176,Z1168,Z1168⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨(R u44 Z3088 44),Z6837,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4757,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1432 90),Z5432,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2358,Z6300,Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7080,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4912 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5679 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6464,Z2647,Z2647⟩,⟨Z3464,Z7440,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,Z7594,(R u1 Z42 1)⟩,⟨Z925,Z5056,Z925,Z925⟩,⟨Z2050,Z5840,Z2050,Z2050⟩,⟨Z2906,Z6736,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4088 u38 38) u102 102),Z7763,(R u15 Z305 15)⟩,⟨(R u90 Z1271 90),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2198 44),Z6087,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3138 63),(R Z6882 u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z489,Z4827,Z489,Z489⟩,⟨Z1503,(R (R Z5479 u38 38) u102 102),Z1503,Z1503⟩,⟨(R Z2399 u102 102),(R (R Z6358 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R Z4931 u84 84),Z689,Z689⟩,⟨(R u100 Z1797 100),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2705 49),Z6528,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z7494 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7641,(R u65 Z128 65)⟩,⟨Z990,Z5095,Z990,Z990⟩,⟨Z2110,(R Z5864 u112 112),Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z6791,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z360,(R (R Z4519 u38 38) u102 102),Z360,Z360⟩,⟨Z1362,(R Z5261 u84 84),Z1362,Z1362⟩,⟨(R u44 Z2255 44),Z6132,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3194,(R (R Z6952 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4868 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1541 86),(R Z5604 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2515 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7170,Z3327,Z3327⟩⟩,⟨⟨Z719,Z4984,Z719,Z719⟩,⟨(R u100 Z1863 100),(R Z5747 u112 112),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2753,(R Z6568 u122 122),Z2753,Z2753⟩,⟨Z3601,(R (R Z7512 u24 24) u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3816,Z7688,(R u100 Z185 100)⟩,⟨(R Z1075 u81 81),(R Z5144 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2137 44),(R (R Z5975 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),Z6808,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z401,Z4684,Z401,Z401⟩,⟨Z1401,(R Z5290 u84 84),Z1401,Z1401⟩,⟨Z2328,(R (R Z6238 u24 24) u88 88),Z2328,Z2328⟩,⟨(R Z3229 u122 122),Z6990,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z602,Z4887,Z602,Z602⟩,⟨Z1629,(R Z5648 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6416,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7398 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R Z5008 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,(R (R Z5799 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u63 Z2820 63),Z6619,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3639,(R (R Z7532 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z5040,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2013,Z5820,Z2013,Z2013⟩,⟨(R Z2881 u24 24),(R Z6710 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z249,Z3873,Z7728,Z249⟩,⟨(R Z1180 u88 88),Z5181,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3115,Z6846,Z3115,Z3115⟩⟩,⟨⟨Z455,(R Z4764 u112 112),Z455,Z455⟩,⟨(R Z1445 u84 84),Z5452,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2367,Z6312,Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4916,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5694 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6471,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3501,(R Z7460 u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7614,(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z5064 u38 38) u84 84) u102 102),Z960,Z960⟩,⟨(R u100 Z2062 100),Z5845,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2910 u88 88),Z6744,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4108 u112 112),(R Z7768 u122 122),(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5244 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2236 u108 108),(R Z6100 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z6888,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4838,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5490 u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6364 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),Z7118,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R Z4936 u84 84),Z695,Z695⟩,⟨(R u100 Z1801 100),Z5726,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2717 49),Z6539,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3560,(R (R Z7499 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3769,(R Z7651 u122 122),Z141⟩,⟨(R (R Z996 u18 18) u24 24),Z5120,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2116,(R Z5870 u112 112),Z2116,Z2116⟩,⟨Z2966,(R (R Z6795 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z376 u24 24),Z4548,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1370,(R Z5266 u84 84),Z1370,Z1370⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6140,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3199,(R (R Z6957 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1545 90),(R (R Z5617 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R (R Z7309 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z723,Z4989,Z723,Z723⟩,⟨(R (R u100 Z1868 100) u108 108),Z5751,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6579,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3613,(R (R Z7516 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3828,Z7695,(R u1 Z199 1)⟩,⟨(R u86 Z1110 86),(R (R Z5157 u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z6814,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4716 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1411,(R Z5296 u84 84),Z1411,Z1411⟩,⟨Z2339,Z6255,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z7032,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,Z4892,Z612,Z612⟩,⟨(R Z1653 u88 88),Z5655,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6427,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,(R (R Z7404 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5021 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5803 u38 38) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6632,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,(R (R Z7537 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7571,(R u65 Z28 65)⟩,⟨(R u79 Z790 79),(R Z5047 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R Z2885 u24 24),Z6718,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3881,(R Z7732 u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1256 u26 26),(R Z5189 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6062,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6857,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4771 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1470,Z5462,Z1470,Z1470⟩,⟨Z2380,Z6336,Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4920,Z669,Z669⟩,⟨Z1765,(R Z5702 u112 112),Z1765,Z1765⟩,⟨(R Z2673 u36 36),Z6488,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3514,Z7484,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7627,(R u1 Z103 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5068 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,(R Z5853 u112 112),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6766,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4217 u38 38) u84 84) u102 102),(R Z7829 u122 122),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2241,(R (R Z6114 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6898,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4845 u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u90 Z1532 90),(R Z5503 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6372 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩,⟨⟨Z708,Z4960,Z708,Z708⟩,⟨(R u100 Z1847 100),(R Z5734 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R (R Z7503 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3793,Z7670,(R Z163 u36 36)⟩,⟨(R Z1046 u22 22),Z5131,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,Z5918,Z2125,Z2125⟩,⟨(R Z2987 u26 26),(R (R Z6799 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z380,(R (R Z4616 u38 38) u102 102),Z380,Z380⟩,⟨Z1388,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1388,Z1388⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨Z3211,Z6968,Z3211,Z3211⟩⟩,⟨⟨Z562,Z4876,Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5623 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7317 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4996,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R (R Z5791 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u86 Z2783 86),Z6591,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3617,(R (R (R Z7521 u24 24) u88 88) u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3832,Z7699,(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2147 44),Z5999,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4738,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1417 u26 26),(R Z5302 u84 84),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7069,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4901,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1657 u88 88),Z5661,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),(R Z6448 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6648,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R (R (R Z7551 u24 24) u88 88) u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5030,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2002,Z2002⟩,⟨Z2860,Z6667,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7712,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z5170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2152 44),Z6023,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3085 44),Z6829,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4747 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z5309 u84 84) u112 112),Z1426,Z1426⟩,⟨Z2352,(R Z6292 u122 122),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7076,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4908,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6458,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7434,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,Z7585,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5053 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,Z5836,Z2038,Z2038⟩,⟨Z2897,Z6729,Z2897,Z2897⟩⟩,⟨⟨(R u86 Z287 86),Z4080,Z7752,(R u86 Z287 86)⟩,⟨(R u90 Z1265 90),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2191 44),Z6076,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z6879,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4780 u84 84) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1497,(R (R Z5476 u38 38) u102 102),Z1497,Z1497⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6354 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),Z7097,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z683,(R (R (R Z4928 u38 38) u84 84) u102 102),Z683,Z683⟩,⟨(R Z1789 u36 36),(R (R Z5718 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6507,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3525,(R (R Z7490 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7636,(R u65 Z118 65)⟩,⟨Z978,Z5091,Z978,Z978⟩,⟨Z2105,Z5860,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6784,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4248 u84 84),(R Z7852 u122 122),(R u79 Z344 79)⟩,⟨Z1341,(R Z5257 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2249 44),Z6124,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3182,(R (R Z6948 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),(R Z4855 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1538 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2510 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7136 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z716,Z4979,Z716,Z716⟩,⟨(R u100 Z1856 100),Z5740,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2744 113),Z6563,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R (R Z7509 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z172,Z3811,(R Z7684 u122 122),Z172⟩,⟨(R u86 Z1057 86),(R (R Z5139 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,Z5960,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z394,Z4664,Z394,Z394⟩,⟨Z1394,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1394,Z1394⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R Z3226 u122 122),Z6986,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4884,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5640,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6411,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),Z5004,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z5796 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u63 Z2808 63),Z6607,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3633,(R (R Z7528 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z5037,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2007,(R (R Z5816 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2873,Z6696,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R Z7717 u122 122),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5177,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R u44 Z3091 44),Z6840,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4759 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1433 90),Z5443,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2360,Z6302,Z2360,Z2360⟩,⟨(R u127 Z3259 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4913,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨Z2652,Z6467,Z2652,Z2652⟩,⟨Z3465,Z7441,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7595,(R u1 Z44 1)⟩,⟨Z926,(R Z5060 u84 84),Z926,Z926⟩,⟨(R (R Z2051 u36 36) u38 38),Z5841,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),Z6737,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4093,(R Z7765 u122 122),(R u15 Z308 15)⟩,⟨Z1277,(R Z5239 u84 84),Z1277,Z1277⟩,⟨Z2209,Z6091,Z2209,Z2209⟩,⟨(R u63 Z3140 63),(R Z6883 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4829 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1504,(R (R Z5480 u38 38) u102 102),Z1504,Z1504⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6360 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),Z7112,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R (R Z4933 u84 84) u112 112),Z690,Z690⟩,⟨(R u100 Z1798 100),(R (R Z5722 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2706 49),(R Z6532 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R (R Z7495 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7642 u122 122),(R u65 Z129 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5100,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2112,(R Z5865 u112 112),Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R Z6792 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,(R (R Z4520 u38 38) u102 102),Z364,Z364⟩,⟨Z1364,(R Z5262 u84 84),Z1364,Z1364⟩,⟨(R u44 Z2258 44),Z6135,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3195,(R (R Z6953 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4869 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1542,Z5605,Z1542,Z1542⟩,⟨(R u49 Z2518 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7172 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z720,Z4985,Z720,Z720⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5748 u112 112),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2764,Z6571,Z2764,Z2764⟩,⟨Z3602,(R (R Z7513 u24 24) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3817,Z7690,(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5145,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 Z2138 44),Z5980,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3045 127),Z6809,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4688,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1402,(R Z5292 u84 84),Z1402,Z1402⟩,⟨Z2329,(R (R Z6240 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6999,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z603,Z4888,Z603,Z603⟩,⟨(R Z1630 u24 24),Z5650,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6420,Z2594,Z2594⟩,⟨Z3397,(R (R Z7399 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),Z5009,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,(R (R Z5800 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R Z7533 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7564 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z5043 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z5821,Z2015,Z2015⟩,⟨(R Z2882 u24 24),(R Z6712 u122 122),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z258,Z3874,(R Z7729 u122 122),Z258⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6847 u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z459,Z4765,Z459,Z459⟩,⟨Z1447,(R (R Z5455 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2369 u38 38),Z6316,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3264,(R (R Z7086 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4917 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),Z5696,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),Z6472,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,Z7470,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7615,(R u1 Z92 1)⟩,⟨Z961,(R Z5065 u84 84),Z961,Z961⟩,⟨(R u100 Z2063 100),(R Z5847 u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2911 u88 88),Z6746,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4116,Z7799,(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),(R Z5245 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2237 u108 108),Z6108,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),Z6891,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z498,(R (R Z4840 u38 38) u102 102),Z498,Z498⟩,⟨(R (R Z1526 u22 22) u26 26),Z5492,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z7121,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,Z4953,Z702,Z702⟩,⟨Z1808,Z5730,Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z149,Z3771,Z7660,Z149⟩,⟨Z1023,(R Z5123 u112 112),Z1023,Z1023⟩,⟨Z2119,(R Z5871 u112 112),Z2119,Z2119⟩,⟨Z2976,(R (R Z6796 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4596 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1375,(R Z5267 u84 84),Z1375,Z1375⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6143,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3200,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4873 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R (R Z5618 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R (R Z7310 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z728 15),Z4990,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5752,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6580,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3614,(R (R Z7518 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R Z7696 u122 122),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R (R Z5158 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2144,Z5992,Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6815,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4731,Z406,Z406⟩,⟨Z1412,(R Z5297 u84 84),Z1412,Z1412⟩,⟨Z2342,Z6256,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4893,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1654 u88 88),Z5656,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6428,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R (R Z7407 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5022 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6639,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3704,Z7578,(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z5049,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,(R Z5828 u112 112),Z2027,Z2027⟩,⟨Z2886,Z6720,Z2886,Z2886⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,Z7733,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1259 u26 26),Z5190,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6063,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3122 u108 108),(R Z6862 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z481,(R Z4773 u84 84),Z481,Z481⟩,⟨Z1471,Z5463,Z1471,Z1471⟩,⟨Z2381,Z6344,Z2381,Z2381⟩,⟨(R u63 Z3268 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4922 u84 84),Z671,Z671⟩,⟨Z1783,(R Z5704 u112 112),Z1783,Z1783⟩,⟨Z2678,(R Z6490 u122 122),Z2678,Z2678⟩,⟨Z3517,(R Z7485 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,Z7628,(R u1 Z104 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5069 u84 84) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2084,Z5855,Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6778 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4219 u38 38) u84 84) u102 102),(R Z7831 u122 122),(R u79 Z335 79)⟩,⟨(R u90 Z1326 90),(R Z5251 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2243 44),(R (R Z6116 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3165 127),Z6899,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4847,Z512,Z512⟩,⟨(R u86 Z1534 86),(R Z5504 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6374 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨Z710,(R Z4962 u112 112),Z710,Z710⟩,⟨(R u100 Z1848 100),Z5735,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2733 113),Z6555,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3586,(R (R Z7504 u24 24) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,(R Z7672 u122 122),(R Z164 u36 36)⟩,⟨(R Z1048 u22 22),(R Z5134 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,Z5930,Z2128,Z2128⟩,⟨(R Z2988 u26 26),(R (R Z6800 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z383,Z4624,Z383,Z383⟩,⟨Z1389,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1389,Z1389⟩,⟨Z2313,Z6155,Z2313,Z2313⟩,⟨Z3217,Z6969,Z3217,Z3217⟩⟩,⟨⟨Z565,Z4877,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5624 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4999,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5792 u38 38) u102 102) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2788 86),Z6595,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3618,(R (R Z7523 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3842,Z7701,(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R (R Z5162 u38 38) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2148 44),Z6007,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4740,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1420 u26 26),(R (R Z5303 u84 84) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7072,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4902,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6450,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7420,Z3451,Z3451⟩⟩,⟨⟨Z758,(R (R Z5026 u38 38) u102 102),Z758,Z758⟩,⟨Z1989,(R (R Z5808 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R Z6652 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,(R (R Z7546 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R (R Z7553 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z5032 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2003,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2003,Z2003⟩,⟨Z2862,Z6668,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7714,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5174 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z6028 u122 122),Z2153,Z2153⟩,⟨Z3086,Z6833,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,(R Z5310 u84 84),Z1427,Z1427⟩,⟨Z2354,(R (R Z6294 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z7078,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4909,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5677 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6459,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7435,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7586,(R u1 Z39 1)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨Z2039,Z5838,Z2039,Z2039⟩,⟨Z2899,(R Z6730 u122 122),Z2899,Z2899⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4085 u38 38) u102 102),Z7755,(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5220 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2193 44),Z6079,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3136 63),(R Z6880 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z486,(R Z4782 u84 84),Z486,Z486⟩,⟨Z1499,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1499,Z1499⟩,⟨(R Z2397 u112 112),(R (R Z6356 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3273 63),Z7105,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z685,(R Z4929 u84 84),Z685,Z685⟩,⟨Z1791,(R (R Z5719 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2700,Z6512,Z2700,Z2700⟩,⟨Z3536,(R (R Z7491 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z7639,(R u65 Z126 65)⟩,⟨Z979,(R (R Z5093 u38 38) u102 102),Z979,Z979⟩,⟨Z2107,Z5861,Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6787,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4448,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1343,Z1343⟩,⟨(R u44 Z2252 44),Z6128,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3185,(R (R Z6949 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z531 15),Z4857,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),Z5601,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2511 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨Z717,Z4980,Z717,Z717⟩,⟨(R u100 Z1857 100),Z5741,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2745 113),Z6564,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R (R Z7510 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3813,Z7685,(R u100 Z174 100)⟩,⟨(R u86 Z1058 86),Z5140,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6806,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z397,Z4668,Z397,Z397⟩,⟨Z1399,(R Z5285 u84 84),Z1399,Z1399⟩,⟨Z2326,(R Z6168 u122 122),Z2326,Z2326⟩,⟨Z3227,Z6988,Z3227,Z3227⟩⟩,⟨⟨Z593,(R Z4885 u112 112),Z593,Z593⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6412,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7361 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z5005,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R (R Z5797 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6608,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,(R (R Z7529 u24 24) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R (R Z7561 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),(R Z5038 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,Z5817,Z2009,Z2009⟩,⟨Z2876,(R Z6700 u122 122),Z2876,Z2876⟩⟩,⟨⟨Z244,Z3866,Z7720,Z244⟩,⟨(R Z1177 u88 88),(R Z5179 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,(R (R Z6046 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3093,Z6842,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),Z4761,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1436 90),(R (R Z5445 u38 38) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2361,Z6308,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4914,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5691,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2660,Z6468,Z2660,Z2660⟩,⟨Z3467,Z7451,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7599,Z88⟩,⟨Z940,(R Z5061 u84 84),Z940,Z940⟩,⟨(R (R Z2052 u36 36) u38 38),Z5842,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2908 u88 88),Z6738,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4096,Z7766,(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R Z5240 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2229,Z6095,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6886,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,Z4831,Z492,Z492⟩,⟨Z1510,Z5486,Z1510,Z1510⟩,⟨Z2401,(R (R Z6362 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3294 127),Z7114,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,(R Z4934 u84 84),Z691,Z691⟩,⟨(R u100 Z1799 100),(R (R Z5723 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2707 49),Z6535,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R (R Z7497 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7646,(R u65 Z130 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5116,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2113,Z5866,Z2113,Z2113⟩,⟨(R u113 Z2958 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4541,Z366,Z366⟩,⟨Z1366,(R (R Z5264 u84 84) u112 112),Z1366,Z1366⟩,⟨(R u44 Z2261 44),Z6136,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3196,(R (R Z6955 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4870 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5606,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2522 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3351,(R (R Z7307 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z721,(R Z4987 u112 112),Z721,Z721⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5749 u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2775 u22 22),Z6572,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3603,(R (R Z7514 u24 24) u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z7693,Z194⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5146,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2139 44),Z5982,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3049 127),Z6811,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4704,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1403,(R (R Z5294 u84 84) u112 112),Z1403,Z1403⟩,⟨Z2331,Z6244,Z2331,Z2331⟩,⟨(R u63 Z3234 63),Z7007,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z605,(R Z4890 u112 112),Z605,Z605⟩,⟨(R Z1631 u24 24),Z5652,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6424,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R (R Z7400 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),Z5010,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R (R Z5801 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6628 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,(R (R Z7535 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z5044,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R Z5824 u112 112),Z2016,Z2016⟩,⟨(R Z2883 u24 24),Z6713,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z268 u22 22),Z3875,Z7730,(R Z268 u22 22)⟩,⟨Z1235,(R Z5187 u112 112),Z1235,Z1235⟩,⟨(R (R Z2183 u108 108) u122 122),Z6059,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),Z6854,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z460,Z4766,Z460,Z460⟩,⟨Z1452,Z5458,Z1452,Z1452⟩,⟨Z2371,Z6324,Z2371,Z2371⟩,⟨(R u63 Z3265 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4918,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),Z5700,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2671 u36 36),Z6482,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3508,Z7477,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,Z7620,(R u1 Z100 1)⟩,⟨Z962,(R Z5066 u84 84),Z962,Z962⟩,⟨(R u100 Z2075 100),(R Z5848 u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2912,(R Z6747 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4168,Z7819,(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5246 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2238 u108 108),Z6110,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6892,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4842,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u86 Z1528 86),(R Z5495 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6368 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),Z7126,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z704,Z4955,Z704,Z704⟩,⟨Z1817,Z5731,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6543,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R (R Z7501 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z155,Z3773,Z7663,Z155⟩,⟨Z1037,Z5125,Z1037,Z1037⟩,⟨Z2121,Z5872,Z2121,Z2121⟩,⟨Z2977,(R (R Z6797 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4600 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1376,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1376,Z1376⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6144,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3201,Z6965,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4874 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R Z7311 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),Z4991,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5789 u38 38) u102 102),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6587,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3615,(R (R Z7519 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,Z7697,(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5159 u38 38) u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2145,Z5995,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z6816,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5299 u84 84) u112 112),Z1413,Z1413⟩,⟨Z2343,Z6260,Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z7066,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4899 u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1655,(R Z5659 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2621 113),Z6436,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R Z7408 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5023 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R (R Z5805 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6640,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R (R Z7539 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3706,Z7581,(R u65 Z32 65)⟩,⟨(R Z810 u112 112),Z5050,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2028,(R Z5833 u112 112),Z2028,Z2028⟩,⟨Z2888,Z6721,Z2888,Z2888⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,Z7739,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1260 u26 26),Z5191,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2187 u122 122),Z6064,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6868 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1494,(R (R Z5473 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2384,(R Z6348 u122 122),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4924 u84 84),Z676,Z676⟩,⟨(R Z1786 u36 36),Z5706,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6492 u122 122),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3521,(R Z7487 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7630,(R u65 Z115 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5070 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2095,(R Z5857 u112 112),Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4221 u84 84),(R Z7839 u122 122),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5254 u84 84) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u44 Z2245 44),Z6120,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3166 127),(R Z6900 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4848,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1535 86),Z5587,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u44 Z2465 44),(R (R Z6375 u24 24) u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3320,Z7133,Z3320,Z3320⟩⟩,⟨⟨Z712,Z4963,Z712,Z712⟩,⟨(R u100 Z1850 100),Z5736,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2738 113),Z6556,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3587,(R (R Z7505 u24 24) u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,Z7674,(R Z165 u36 36)⟩,⟨(R u86 Z1051 86),Z5135,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2130,(R Z5950 u122 122),Z2130,Z2130⟩,⟨(R Z2989 u26 26),(R (R Z6802 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z386,Z4628,Z386,Z386⟩,⟨Z1390,(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),Z1390,Z1390⟩,⟨Z2316,Z6156,Z2316,Z2316⟩,⟨Z3223,Z6982,Z3223,Z3223⟩⟩,⟨⟨Z579,Z4881,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5630,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6402,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3375,Z7343,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z5000,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2794 86),Z6596,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3619,(R (R Z7524 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3843,Z7702,(R u65 Z225 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5163 u38 38) u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2149 44),Z6015,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3068,Z6821,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4742 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1421 90),(R Z5306 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7073,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5672 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7421,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5027 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R (R Z5809 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z6659,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,(R (R Z7548 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R (R Z7554 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z5034,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2004,(R (R Z5814 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2870,(R Z6672 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7715,(R u65 Z237 65)⟩,⟨Z1167,Z5175,Z1167,Z1167⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨(R u44 Z3087 44),Z6835,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R Z5312 u84 84),Z1430,Z1430⟩,⟨Z2355,(R (R Z6296 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7079,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4910,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5678 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6460,Z2645,Z2645⟩,⟨Z3462,Z7438,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,Z7590,(R u1 Z40 1)⟩,⟨Z922,Z5055,Z922,Z922⟩,⟨Z2040,(R Z5839 u112 112),Z2040,Z2040⟩,⟨Z2902,(R (R Z6734 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z300,(R (R Z4087 u38 38) u102 102),(R Z7758 u122 122),Z300⟩,⟨(R u90 Z1268 90),(R Z5236 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2197 44),Z6080,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3137 63),Z6881,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4804 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1500,(R (R Z5478 u38 38) u102 102),Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6357 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z7107,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R Z4930 u84 84),Z688,Z688⟩,⟨(R u100 Z1796 100),(R (R Z5720 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2701 49),Z6520,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R (R Z7493 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7640,(R u65 Z127 65)⟩,⟨Z980,Z5094,Z980,Z980⟩,⟨Z2108,Z5862,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6789,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R Z4517 u38 38) u102 102),Z353,Z353⟩,⟨Z1355,(R Z5260 u84 84),Z1355,Z1355⟩,⟨(R u44 Z2254 44),Z6131,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3188,(R (R Z6951 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z539 79),Z4858,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1540 86),Z5602,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2514 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨Z718,(R (R Z4982 u38 38) u102 102),Z718,Z718⟩,⟨(R u100 Z1860 100),(R Z5743 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,(R Z6566 u122 122),Z2750,Z2750⟩,⟨Z3598,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3814,(R Z7687 u122 122),(R u100 Z176 100)⟩,⟨(R u86 Z1059 86),Z5141,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2136,(R (R Z5974 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u63 Z3031 63),Z6807,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4680 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,(R Z5286 u84 84),Z1400,Z1400⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨(R Z3228 u122 122),Z6989,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z599,Z4886,Z599,Z599⟩,⟨(R Z1627 u24 24),(R Z5647 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6415,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z7363,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),Z5006,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R (R (R Z5798 u38 38) u102 102) u112 112),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7562 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z5039,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2010,(R Z5819 u112 112),Z2010,Z2010⟩,⟨Z2880,Z6703,Z2880,Z2880⟩⟩,⟨⟨Z247,Z3868,Z7727,Z247⟩,⟨(R Z1179 u88 88),Z5180,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,(R (R Z6048 u24 24) u88 88),Z2169,Z2169⟩,⟨Z3106,Z6844,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4762,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1439,Z5446,Z1439,Z1439⟩,⟨Z2364,Z6311,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4915,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5692,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3498,Z7459,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,Z7612,(R u1 Z90 1)⟩,⟨Z941,(R Z5062 u84 84),Z941,Z941⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5843 u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2909 u88 88),Z6742,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z4100,(R Z7767 u122 122),(R u15 Z315 15)⟩,⟨(R u90 Z1315 90),(R (R Z5243 u84 84) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2230,(R Z6098 u122 122),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4836,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1516,Z5487,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6363 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7117 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R Z4935 u84 84),Z694,Z694⟩,⟨(R u100 Z1800 100),(R (R Z5724 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2712 49),Z6536,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R (R Z7498 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z7648,Z139⟩,⟨(R Z995 u24 24),(R (R Z5118 u38 38) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2115,(R Z5869 u112 112),Z2115,Z2115⟩,⟨(R Z2961 u122 122),(R (R Z6794 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z375,Z4543,Z375,Z375⟩,⟨Z1369,(R Z5265 u84 84),Z1369,Z1369⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6139,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3197,(R (R Z6956 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4871 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5607,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2524 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R (R Z7308 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z722,Z4988,Z722,Z722⟩,⟨(R u100 Z1867 100),Z5750,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6576,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3604,(R (R Z7515 u24 24) u88 88),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3826,Z7694,(R u1 Z195 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5147,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2140 44),Z5983,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3050 127),Z6812,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4712 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1404,(R Z5295 u84 84),Z1404,Z1404⟩,⟨Z2338,Z6248,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z7025,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z608,Z4891,Z608,Z608⟩,⟨Z1651,(R (R Z5654 u38 38) u102 102),Z1651,Z1651⟩,⟨(R u49 Z2597 49),Z6425,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7401 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),Z5011,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6631,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,(R (R Z7536 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z5045,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2024,Z5825,Z2024,Z2024⟩,⟨(R Z2884 u24 24),(R (R Z6717 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3880,(R Z7731 u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨Z1254,(R Z5188 u112 112),Z1254,Z1254⟩,⟨(R Z2184 u108 108),Z6060,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6855 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z472,Z4767,Z472,Z472⟩,⟨Z1454,(R Z5460 u112 112),Z1454,Z1454⟩,⟨(R Z2374 u38 38),Z6328,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3266 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4919,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5701,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R Z2672 u36 36),Z6487,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3510,(R Z7478 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,Z7621,(R u1 Z101 1)⟩,⟨Z963,(R Z5067 u84 84),Z963,Z963⟩,⟨(R (R Z2080 u102 102) u112 112),Z5852,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2914 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4212 u84 84),Z7827,(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5247 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2240 u108 108),Z6112,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),Z6893,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4843,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5497,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7127 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z706,(R (R Z4957 u38 38) u102 102),Z706,Z706⟩,⟨(R u100 Z1845 100),Z5732,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7502 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z158,Z3774,Z7667,Z158⟩,⟨(R Z1045 u22 22),(R (R Z5129 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z5890,Z2122,Z2122⟩,⟨Z2986,(R (R Z6798 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1382,Z1382⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨Z3203,Z6967,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4875 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5622 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z7313 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4993 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z5790 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2781,Z6588,Z2781,Z2781⟩,⟨Z3616,(R (R Z7520 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3831,Z7698,(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5160 u38 38) u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2146,Z5996,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6817 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4734 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1414,(R Z5301 u84 84),Z1414,Z1414⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4900 u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1656 u88 88),Z5660,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z6444,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7409 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5024 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z5806 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6647,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,(R (R Z7543 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3725,Z7582,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5051 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5834 u112 112),Z2029,Z2029⟩,⟨Z2891,Z6722,Z2891,Z2891⟩⟩,⟨⟨(R u86 Z276 86),Z4024,(R Z7740 u122 122),(R u86 Z276 86)⟩,⟨(R u90 Z1262 90),Z5192,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6067,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3124,Z6872,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),(R Z4777 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1495,(R (R Z5474 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2393,(R (R Z6350 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,(R Z4925 u84 84),Z677,Z677⟩,⟨(R Z1787 u36 36),Z5707,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2681 100),Z6495,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3522,(R Z7488 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7632 u122 122),(R u65 Z116 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5071 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2096,(R Z5858 u112 112),Z2096,Z2096⟩,⟨(R u49 Z2926 49),Z6781,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4232 u84 84),Z7849,(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5255 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2246 44),Z6122,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3175,(R (R Z6932 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4850 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1536,(R (R Z5589 u38 38) u102 102),Z1536,Z1536⟩,⟨Z2478,(R (R Z6376 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3321,Z7134,Z3321,Z3321⟩⟩,⟨⟨Z714,Z4964,Z714,Z714⟩,⟨(R u100 Z1851 100),Z5737,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z7506 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3799,(R Z7677 u122 122),(R Z166 u36 36)⟩,⟨(R u86 Z1052 86),Z5136,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2131,Z5955,Z2131,Z2131⟩,⟨(R Z2990 u26 26),(R (R Z6803 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z390,Z4652,Z390,Z390⟩,⟨Z1392,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1392,Z1392⟩,⟨Z2317,Z6159,Z2317,Z2317⟩,⟨(R Z3224 u122 122),Z6983,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4882,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5635,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6404,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,Z7344,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z743 79),Z5001,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z5794 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6600 u122 122),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3620,(R (R Z7525 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3845,(R Z7704 u122 122),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5164 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2150 44),Z6016,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4744,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1423 90),(R (R Z5307 u84 84) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2349,Z6283,Z2349,Z2349⟩,⟨(R u127 Z3253 127),Z7074,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4904 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5673 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6455,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7423,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5028 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1999,(R (R Z5810 u38 38) u102 102),Z1999,Z1999⟩,⟨Z2855,Z6660,Z2855,Z2855⟩,⟨Z3666,(R (R Z7549 u24 24) u88 88),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36758 ok36758)
