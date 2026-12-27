import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995500) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 131953610063926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 11946229810) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615675)) (node (node (lf 9887652990688889487364) (lf 105562780467216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134153036538004) (lf 765688908842614796) (lf 134153036538004) (lf 134153036538004)) (node (lf 138003542139035) (lf 97862440910898) (lf 138003542139035) (lf 138003542139035)) (lf 1958079)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115557187765) (lf 1062942977796333610) (lf 106115557187765) (lf 106115557187765)) (lf 16577781959) (lf 3359035)) (node (node (lf 103914386137229) (lf 963880277192015916) (lf 103914386137229) (lf 103914386137229)) (node (lf 118210990497927) (lf 134149814779916) (lf 118210990497927) (lf 118210990497927)) (lf 7718199347) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 1135007172595253302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 9150566947541339553850) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 120958896275516) (lf 16309248211) (lf 16309248211)) (lf 68726792364093)) (node (node (lf 11745239183) (lf 6715317487938654404632) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 1004413777510744084) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 1098999263142838328) (lf 14832853149) (lf 14832853149)) (lf 3219847)) (node (node (lf 12282159251) (lf 9297969746852769595420) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1004423676336767044) (lf 516155) (lf 516155)) (lf 16846266603) (lf 3342661)) (node (node (lf 516111) (lf 7084369475098456277038) (lf 516111) (lf 516111)) (node (lf 57730333745223) (lf 846753701665669132) (lf 57730333745223) (lf 57730333745223)) (lf 139104933028083) (lf 3506557))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 8043708267617806041160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259268) (lf 134153975529546) (lf 134155184259268) (lf 134155184259268)) (lf 141304224653501)) (node (node (lf 10805715085) (lf 6641611576436974796824) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 13154902084) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 111057654448202) (lf 942187) (lf 942187)) (lf 3490073)) (node (node (lf 10805780629) (lf 109961632350236) (lf 10805780629) (lf 10805780629)) (node (lf 565315) (lf 1099000918181838922) (lf 565315) (lf 565315)) (lf 139104396091621) (lf 3359063)) (node (node (lf 2214830105) (lf 100067638165556) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 9932963860) (lf 13893197963) (lf 13893197963)) (lf 9298276040563618513076) (lf 981874338628845584))) (node (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 119861129461846) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 846770192460890150) (lf 999917328870719638) (lf 999917328870719638)) (lf 974943)) (node (node (lf 7748434236364146507923) (lf 9150404799263056248856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 1826920) (lf 33539064504365) (lf 33539064504365)) (lf 1876069) (lf 3391789)) (node (node (lf 1286173) (lf 900818886352863276) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 1099000919389798492) (lf 13490495621) (lf 13490495621)) (lf 16040911023) (lf 3178857)) (node (node (lf 1400995) (lf 131953475846196) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 11408965674) (lf 14832672909) (lf 14832672909)) (lf 66528440295481) (lf 837759151358033948)))) (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 9298276005921082507318) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583948817) (lf 13153894456) (lf 7583948817) (lf 7583948817)) (lf 16980599003)) (node (node (lf 9731940485) (lf 9150485859658302554128) (lf 9731940485) (lf 9731940485)) (node (lf 31339772698647) (lf 76972190007308) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 882803390479368242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521)) (node (node (lf 10537312389) (lf 9298275989428408090648) (lf 10537312389) (lf 10537312389)) (node (lf 139100906021045) (lf 14965997624) (lf 139100906021045) (lf 139100906021045)) (lf 66528037642313) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 13825065004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 6567806579146423091212) (lf 127007486173319) (lf 127007486173319)) (lf 16443662515) (lf 3424633))) (node (node (node (lf 1155205) (lf 1080966176089964602) (lf 1155205) (lf 1155205)) (node (lf 1433745) (lf 9298276008120105762874) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 108864805060676) (lf 120410953375891) (lf 120410953375891)) (lf 114852675792889672121417788)) (node (node (lf 11745222791) (lf 85772107743256) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023605) (lf 1062930883168428052) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 909830484728037436) (lf 16980353181) (lf 16980353181)) (lf 3326211)) (node (node (lf 14429905047) (lf 9150404801462079504412) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1099000917779185732) (lf 1564859) (lf 1564859)) (lf 16040943787) (lf 3162443)) (node (node (lf 1319055) (lf 105564793733166) (lf 1319055) (lf 1319055)) (node (lf 7047159881) (lf 76972793987084) (lf 7047159881) (lf 7047159881)) (lf 139104664576181) (lf 3408255))) (node (node (node (lf 1646727) (lf 16107462768) (lf 1646727) (lf 1646727)) (node (lf 102816485367955) (lf 119860189937736) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098999269451923604) (lf 14764703832) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 139104127525053)) (node (node (lf 3422724115) (lf 9150368770466037219352) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 14966898758) (lf 102816351084699) (lf 102816351084699)) (lf 1990885) (lf 3522845)) (node (node (lf 6107144219) (lf 117658213859356) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 115455701016658) (lf 1614019) (lf 1614019)) (lf 1135039063399416036) (lf 3211609)) (node (node (lf 4362346521) (lf 102266661453876) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 846758099712180244) (lf 129207314800843) (lf 129207314800843)) (lf 7986667575) (lf 1116982327450206224))) (node (node (node (lf 13624254603) (lf 9297861653864642740240) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 103359999082534) (lf 66526426882121) (lf 66526426882121)) (lf 2105591)) (node (node (lf 10182836929063844724740) (lf 105563317338136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 15839518828) (lf 68723570860077) (lf 68723570860077)) (lf 7852630117) (lf 3440943)) (node (node (lf 51131384569869) (lf 900819985864507436) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613957) (lf 666609716570521612) (lf 1613957) (lf 1613957)) (lf 7584211049) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120959836651660) (lf 11409227818) (lf 120959836651660) (lf 120959836651660)) (lf 66527500640313) (lf 1116982328255512604)))) (node (node (node (node (lf 1204357) (lf 1080962877555081268) (lf 1204357) (lf 1204357)) (node (lf 1351139265865949226) (lf 9298023806540972556346) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1728595) (lf 720952) (lf 1728595) (lf 1728595)) (lf 16846250203)) (node (node (lf 1171471) (lf 119856431841296) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 14966489108) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1098981670956531768) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 1237015) (lf 900805692213264412) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 891820484734795844) (lf 139101174472861) (lf 139101174472861)) (lf 13282196222757368004680) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 1117012562409111596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 801717703244398604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846315699) (lf 3539321))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 1974465) (lf 113262583201856) (lf 1974465) (lf 1974465)) (node (lf 14832787605) (lf 13154189380) (lf 14832787605) (lf 14832787605)) (lf 139105067245789)) (node (node (lf 1187857) (lf 810731499300421656) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242404376) (lf 12819185706) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 778327) (lf 1062952873400926268) (lf 778327) (lf 778327)) (lf 3440913)) (node (node (lf 48932092846101) (lf 9150422815860589019164) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 1004423676470984774) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1941613) (lf 3178833)) (node (node (lf 1269903) (lf 119858445107246) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 93468420816916) (lf 58829979639883) (lf 58829979639883)) (lf 139104933028021) (lf 734170311808974864))) (node (node (node (lf 1646725) (lf 16644595832) (lf 1646725) (lf 1646725)) (node (lf 6863008549520194945170) (lf 138551887888456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 14764802140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513899808129212)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 14966997074) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892547) (lf 3490079)) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 120952655151192) (lf 1613893) (lf 1613893)) (lf 7449731119) (lf 3391835)) (node (node (lf 12953329821) (lf 8855301945472603127860) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 458790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743) (lf 819744752580083736))) (node (node (node (lf 13624369291) (lf 6715425569931664982032) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136882) (lf 9298276025712291807322) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248486510664) (lf 6936777505910978658346) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 2056439)) (node (node (lf 99516071190675) (lf 8043681219631762702360) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723839311925) (lf 93464864047142) (lf 68723839311925) (lf 68723839311925)) (lf 15906676933) (lf 3162419)) (node (node (lf 86322065875085) (lf 900822184887795756) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 9395699724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194349) (lf 3375473)) (node (node (lf 90068884532266470469812234) (lf 9150449851752004452406) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129757137633420) (lf 134151828045866) (lf 129757137633420) (lf 129757137633420)) (lf 140754200477940) (lf 102265520603180)))) (node (node (node (node (lf 1335431) (lf 900819991971561526) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 8043708259921224646714) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 16375513144) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2072701)) (node (node (lf 3154239495) (lf 138548129792016) (lf 3154239495) (lf 3154239495)) (node (lf 135252682399894) (lf 122605479067668) (lf 135252682399894) (lf 135252682399894)) (node (lf 1810651) (lf 108858631045176) (lf 1810651) (lf 1810651)) (lf 17249018049)) (node (node (lf 10268893331) (lf 6862999529118679597084) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671898730652) (lf 1004418178778546244) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7315742795) (lf 3195205)) (node (node (lf 221207) (lf 1117024657037197356) (lf 221207) (lf 221207)) (node (lf 4899528773) (lf 945832893065134092) (lf 4899528773) (lf 4899528773)) (lf 68727597867061) (lf 3391869))) (node (node (node (lf 1171591) (lf 13825761358) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 13288407110) (lf 16443482309) (lf 16443482309)) (lf 141304224719085)) (node (node (lf 9731956877) (lf 900803493190008856) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 1564728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 107759119564868) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 10330573028832560988180) (lf 9150449837458353291292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559201) (lf 111057050468426) (lf 12953559201) (lf 12953559201)) (lf 13429788191944845590572) (lf 3195219)) (node (node (lf 1826967) (lf 9150666020136072118318) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 107762072190996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980549861) (lf 819744752043212816))) (node (node (node (lf 900803498022584452) (lf 6641512492847125954576) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 8929061901273685835922) (lf 119860592590926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 16375513192) (lf 118211661586583) (lf 118211661586583)) (lf 1056887)) (node (node (lf 14161207443) (lf 7084369463003828371480) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 14765514844) (lf 35738222026805) (lf 35738222026805)) (lf 1925283) (lf 3309863)) (node (node (lf 12550627467) (lf 11677319212) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 129749620613208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194287) (lf 3318163)) (node (node (lf 1335331) (lf 9298059832039456702516) (lf 1335331) (lf 1335331)) (node (lf 15906611403) (lf 720934) (lf 15906611403) (lf 15906611403)) (lf 16577781943) (lf 1134996726496591896))) (node (node (node (lf 24740152582149) (lf 100065222246416) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702859460757) (lf 9298276037806919712880) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278171) (lf 8707709972986590625834) (lf 51133398278171) (lf 51133398278171)) (lf 2023663)) (node (node (lf 12147925139) (lf 113259898847256) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 801734198536060970) (lf 33538661785629) (lf 33538661785629)) (lf 7047274567) (lf 3359031)) (node (node (lf 88521223348365) (lf 900825483422728236) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393167559) (lf 9395961868) (lf 118211393167559) (lf 118211393167559)) (lf 7986913395) (lf 3178869)) (node (node (lf 129204361715851) (lf 9298059833138968330294) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 111062620389426) (lf 113813078204559) (lf 113813078204559)) (lf 17181909238) (lf 117658683621420))))) (node (node (node (node (node (lf 90117) (lf 136350381572140) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 136351656640566) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 129754318340146) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255135803)) (node (node (lf 9887652997285959254020) (lf 9150449830861283524624) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499191) (lf 1004400582834143244) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 97863514652722) (lf 138003407855819) (lf 138003407855819)) (lf 9445859000902036996286)) (node (node (lf 10268876933) (lf 136349643374616) (lf 10268876933) (lf 10268876933)) (node (lf 106115557187741) (lf 1004410480989077554) (lf 106115557187741) (lf 106115557187741)) (lf 135255904018630) (lf 3391803)) (node (node (lf 121506572181645) (lf 13422362668) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007083520135) (lf 765688905285812236) (lf 127007083520135) (lf 127007083520135)) (lf 16577896691) (lf 3252619))) (node (node (node (lf 1409392645) (lf 864793393975787578) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 131953878499386) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698569875) (lf 12617318460) (lf 14698569875) (lf 14698569875)) (lf 114852675792889672658419804)) (node (node (lf 13892722831) (lf 7084252369413516525592) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 1004418175557320724) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 882808886963765308) (lf 139103053766813) (lf 139103053766813)) (lf 3252619)) (node (node (lf 14429642899) (lf 7084369465202851627036) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 107759119622212) (lf 516151) (lf 516151)) (lf 15906726091) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 100067235512366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973286981) (lf 8707709956493916209164) (lf 5973286981) (lf 5973286981)) (lf 16712114419) (lf 3539325))) (node (node (node (lf 1187975) (lf 14631329882) (lf 1187975) (lf 1187975)) (node (lf 102816619602099) (lf 113263120072776) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960373522580) (lf 14093582418) (lf 120960373522580) (lf 120960373522580)) (lf 139104664527069)) (node (node (lf 1319057) (lf 6715398552731947221016) (lf 1319057) (lf 1319057)) (node (lf 103916399583387) (lf 13154115652) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 120953259130968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 87971199107220) (lf 9150485866255372320796) (lf 87971199107220) (lf 87971199107220)) (node (lf 581699) (lf 115455096979538) (lf 581699) (lf 581699)) (lf 16175177957) (lf 3424599)) (node (node (lf 2214830097) (lf 8855256909476329340980) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 129752305074196) (lf 15772377291) (lf 15772377291)) (lf 2023543) (lf 10939924496))) (node (node (node (lf 9597722763) (lf 9150269686876188377104) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 93464394285094) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 909407)) (node (node (lf 1220629) (lf 9297978751853001097240) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 15838576703) (lf 33539064504349) (lf 33539064504349)) (lf 7315726437) (lf 3457325)) (node (node (lf 33537050976269) (lf 12080021548) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369576645) (lf 134153237332072) (lf 15369576645) (lf 15369576645)) (lf 16040714415) (lf 3211625)) (node (node (lf 1466531) (lf 136351522422836) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 103365502009386) (lf 15906414733) (lf 15906414733)) (lf 66528306077785) (lf 864780749122306076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768497676632116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 7379562422871689527354) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583899665) (lf 13288128568) (lf 7583899665) (lf 7583899665)) (lf 16980598971)) (node (node (lf 10537279629) (lf 113259361976336) (lf 10537279629) (lf 10537279629)) (node (lf 30239992635415) (lf 990868890211549196) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 103359999082552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801)) (node (node (lf 12147990677) (lf 810733698323677212) (lf 12147990677) (lf 12147990677)) (node (lf 139100906021021) (lf 12818645048) (lf 139100906021021) (lf 139100906021021)) (lf 108807751488355205487820872) (lf 3375425)) (node (node (lf 8117288054694580748428) (lf 1117005965339246636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044231) (lf 6936741460621285212172) (lf 127008023044231) (lf 127008023044231)) (lf 16577880275) (lf 3449251))) (node (node (node (lf 1220741) (lf 1116994973108994106) (lf 1220741) (lf 1220741)) (node (lf 1974447) (lf 109964048269376) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 111063828348996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852565098911132447113276)) (node (node (lf 13892706439) (lf 8855139800492854706200) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119897) (lf 1099000914557960212) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 945859281747066940) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 7084387479601361141788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564855) (lf 1004418178912763974) (lf 1564855) (lf 1564855)) (lf 16846250155) (lf 3244363)) (node (node (lf 1564833) (lf 109962840309806) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 1062926485121859596) (lf 13490512069) (lf 13490512069)) (lf 16443662517) (lf 3506559))) (node (node (node (lf 1187973) (lf 16107724912) (lf 1187973) (lf 1187973)) (node (lf 102816619585683) (lf 9150566955237920948296) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184144532) (lf 852056) (lf 134155184144532) (lf 134155184144532)) (lf 9445872513900345131228)) (node (node (lf 5570207763) (lf 6715425574329711493144) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 13557555274) (lf 138001260109995) (lf 138001260109995)) (lf 1876131) (lf 3359007)) (node (node (lf 6107389979) (lf 9150548916650155622428) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 1062964968028889170) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 3227993)) (node (node (lf 4362346513) (lf 9297996781644673400884) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 990873288056700948) (lf 120410416439435) (lf 120410416439435)) (lf 16712130803) (lf 1116999919636250640))) (node (node (node (lf 11476787339) (lf 9664036880) (lf 11476787339) (lf 11476787339)) (node (lf 64325524332597) (lf 136354072559706) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106505241) (lf 107758045659174) (lf 48934106505241) (lf 48934106505241)) (lf 2105583)) (node (node (lf 10182836931262867980292) (lf 8855301930079440338968) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 16376127604) (lf 68723570860061) (lf 68723570860061)) (lf 7315693637) (lf 3457327)) (node (node (lf 85835946946058649289785356) (lf 12214255660) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 9395552268) (lf 1630279) (lf 1630279)) (lf 7584194665) (lf 3244397)) (node (node (lf 10847144912192639614982) (lf 7379562420672666271798) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129755929673868) (lf 120957688315946) (lf 129755929673868) (lf 129755929673868)) (lf 113643749955258445950943288) (lf 1134996726765027356)))) (node (node (node (node (lf 1335429) (lf 1135006073083625524) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 109963645616186) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512453668972421186) (lf 14764703800) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846250171)) (node (node (lf 3154255887) (lf 9150566924451595370512) (lf 3154255887) (lf 3154255887)) (node (lf 104465887019158) (lf 122605478920212) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725718605853) (lf 891820483057057848) (lf 68725718605853) (lf 68725718605853)) (lf 17249050865)) (node (node (lf 3691192343) (lf 10469343260) (lf 3691192343) (lf 3691192343)) (node (lf 139100905971869) (lf 1004411581708681284) (lf 139100905971869) (lf 139100905971869)) (lf 13282196226605860044872) (lf 3522881)) (node (node (lf 8117414157133615890572) (lf 16107044908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 9002812825677532119052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16309182643) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 1974417) (lf 117660629778496) (lf 1974417) (lf 1974417)) (node (lf 16443400389) (lf 129755526299716) (lf 16443400389) (lf 16443400389)) (lf 139105067245757)) (node (node (lf 1140973581) (lf 819738698689380376) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 14966669354) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1098981670956761148) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 10330428900450345598996) (lf 9297996768450533867548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268288241696) (lf 108858631249990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727060930605) (lf 3211601)) (node (node (lf 1564827) (lf 131953073193006) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 97866467393556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712114405) (lf 734172510832263184))) (node (node (node (lf 1253521) (lf 16912769148) (lf 1253521) (lf 1253521)) (node (lf 8929061901273753084066) (lf 9150666034429723279432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 129757136912476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9335178535360133824700)) (node (node (lf 12013707411) (lf 8855247886883911794712) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 1564760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892515) (lf 3522847)) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259681833026) (lf 122610311200856) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16175194347) (lf 3178845)) (node (node (lf 12953329817) (lf 9150449850652492824628) (lf 12953329817) (lf 12953329817)) (node (lf 14832722117) (lf 12616957990) (lf 14832722117) (lf 14832722117)) (lf 16577880279) (lf 837759151089598488))) (node (node (node (lf 13624500363) (lf 7084360451406527102992) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995733) (lf 136355548954736) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900403601495359512) (lf 846770192461004842) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056431)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 35738221912093) (lf 122608700391462) (lf 35738221912093) (lf 35738221912093)) (lf 16443547845) (lf 3277107)) (node (node (lf 103914386186389) (lf 12482723884) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 103363488743436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248952557) (lf 3441009)) (node (node (lf 90068884532267569981440010) (lf 9298023804341949300790) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 11945836594) (lf 1695823) (lf 1695823)) (lf 140754200477940) (lf 105564055535660)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 113262180548666) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 107764756545596) (lf 14698602707) (lf 14698602707)) (lf 68727329366109)) (node (node (lf 5301985295) (lf 9150666003643397701648) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 1004410478975811604) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 120952453791800) (lf 16980353243) (lf 16980353243)) (lf 17248952513)) (node (node (lf 10268893319) (lf 7084360458003596869660) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 107758515585092) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7315742763) (lf 3227973)) (node (node (lf 221199) (lf 1135043453861691436) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 76971719983116) (lf 57729259987013) (lf 57729259987013)) (lf 13724936103172250681444) (lf 3416479))) (node (node (node (lf 1237127) (lf 13826023502) (lf 1237127) (lf 1237127)) (node (lf 32439284441139) (lf 138551351017536) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832672917) (lf 129755660517446) (lf 14832672917) (lf 14832672917)) (lf 141304224719069)) (node (node (lf 1187983) (lf 10200907800) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550600218) (lf 1826872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1098986069003272260) (lf 843877) (lf 843877)) (lf 3326229)) (node (node (lf 10330573028833030774806) (lf 9298023790048298139676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17248559293) (lf 122609103208522) (lf 17248559293) (lf 17248559293)) (lf 139104396091627) (lf 3227987)) (node (node (lf 1564815) (lf 6863008549512073887796) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 111060607123476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104664461493) (lf 837759150552727568))) (node (node (node (lf 1138699) (lf 6715299469142098378768) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 131955220676686) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 134156257230956) (lf 135804116164759) (lf 135804116164759)) (lf 1056863)) (node (node (lf 12013756563) (lf 7379517368183718068248) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026797) (lf 14967079004) (lf 35738222026797) (lf 35738222026797)) (lf 1990851) (lf 3162411)) (node (node (lf 14698111115) (lf 819754091852234796) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 134153237332056) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040943823) (lf 3514795)) (node (node (lf 319523) (lf 113261777895476) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 852006) (lf 14832722061) (lf 14832722061)) (lf 16577650871) (lf 89620667007004))) (node (node (node (lf 24740957921293) (lf 9150404794865009737744) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366241173652) (lf 12818939916) (lf 103366241173652) (lf 103366241173652)) (node (lf 104576584825608357357895706) (lf 93465468403754) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023647)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570810925) (lf 93464864161834) (lf 68723570810925) (lf 68723570810925)) (lf 7047274535) (lf 3424567)) (node (node (lf 103914654638229) (lf 12885426220) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486189767) (lf 120955675049996) (lf 127007486189767) (lf 127007486189767)) (lf 8255348851) (lf 3195253)) (node (node (lf 129205167022219) (lf 113261912113206) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 115460666966066) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17181909236) (lf 119857706909740))))) (node (node (node (node (node (lf 155653) (lf 136352529055788) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 138550679928886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948873) (lf 134152364916786) (lf 7583948873) (lf 7583948873)) (lf 16980599027)) (node (node (lf 9731940491) (lf 9298023783451228373008) (lf 9731940491) (lf 9731940491)) (node (lf 31339772796967) (lf 1004410478438940684) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 1098976173398360114) (lf 120410684874907) (lf 120410684874907)) (lf 8658067577)) (node (node (lf 12147957909) (lf 138548666662936) (lf 12147957909) (lf 12147957909)) (node (lf 139101174472891) (lf 122608700391480) (lf 139101174472891) (lf 139101174472891)) (lf 66527500755017) (lf 3473723)) (node (node (lf 121508719730837) (lf 1117002666804314156) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 76969572352012) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147) (lf 3375481))) (node (node (node (lf 4630618117) (lf 900822190994817082) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 136351925076026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 129754989428796) (lf 16309182611) (lf 16309182611)) (lf 114852675792889672658419772)) (node (node (lf 11745222795) (lf 7379400274593406222360) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 81370236518420) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072797) (lf 882808888037507132) (lf 2072797) (lf 2072797)) (lf 3285391)) (node (node (lf 12282159239) (lf 7896026204447548293148) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1062957271447494724) (lf 516143) (lf 516143)) (lf 15906726059) (lf 3211591)) (node (node (lf 1319067) (lf 9150404811357684154414) (lf 1319067) (lf 1319067)) (node (lf 7047028805) (lf 909804097522712588) (lf 7047028805) (lf 7047028805)) (lf 136905641320629) (lf 3359103))) (node (node (node (lf 1253511) (lf 1117012565295038554) (lf 1253511) (lf 1253511)) (node (lf 100617462112403) (lf 117661166649416) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259220) (lf 14093713490) (lf 134155184259220) (lf 134155184259220)) (lf 139104664527037)) (node (node (lf 1204243) (lf 7084333434206809341976) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 14966882372) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1098999263142838360) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 1269787) (lf 9298059818845317169180) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 122609640079442) (lf 614467) (lf 614467)) (lf 16980517101) (lf 3490135)) (node (node (lf 4362346525) (lf 9150404814656219037748) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 134150351650836) (lf 14698504331) (lf 14698504331)) (lf 8121147479) (lf 13087408144))) (node (node (node (lf 10403029131) (lf 7084252365015470014480) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 136353804124246) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 103358120001574) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138689183988937637950)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 15839256684) (lf 68723570860085) (lf 68723570860085)) (lf 7852597349) (lf 3359023)) (node (node (lf 51129237020685) (lf 1135006070465789996) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495621) (lf 1099008066416705644) (lf 13490495621) (lf 13490495621)) (lf 8855513644349823500462) (lf 3228009)) (node (node (lf 30239724199943) (lf 138550545711156) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906611341) (lf 107763548586026) (lf 15906611341) (lf 15906611341)) (lf 66528306077753) (lf 981874339434151964)))) (node (node (node (node (lf 1106053) (lf 981883685752750132) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 105565599039546) (lf 59927477723149) (lf 59927477723149)) (node (lf 184725470298184) (lf 13556596792) (lf 184725470298184) (lf 184725470298184)) (lf 16846315739)) (node (node (lf 10537246853) (lf 117657408552976) (lf 10537246853) (lf 10537246853)) (node (lf 65424633159703) (lf 1062926485121916940) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 103361072824376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034753)) (node (node (lf 12147925125) (lf 837755296490553372) (lf 12147925125) (lf 12147925125)) (node (lf 106115557138589) (lf 134153237332024) (lf 106115557138589) (lf 106115557138589)) (lf 13282196226605860044900) (lf 3408193)) (node (node (lf 8117414157133615939732) (lf 14362001452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 765688908372852748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577880243) (lf 3473785))) (node (node (node (lf 1613957) (lf 1135009371618508858) (lf 1613957) (lf 1613957)) (node (lf 16174817455) (lf 9150485886046581620800) (lf 16174817455) (lf 16174817455)) (node (lf 14832787653) (lf 13154058308) (lf 14832787653) (lf 14832787653)) (lf 114852675792886373586534460)) (node (node (lf 13892968591) (lf 9150287705672744402968) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 1564710) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 990895278289256508) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 1253401) (lf 7379535384781250838556) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 108858027212870) (lf 1564847) (lf 1564847)) (lf 15772246187) (lf 3260747)) (node (node (lf 1826977) (lf 113261375242286) (lf 1826977) (lf 1826977)) (node (lf 13490503876) (lf 9003074034455920082956) (lf 13490503876) (lf 13490503876)) (lf 139104933028069) (lf 3539327))) (node (node (node (lf 1253509) (lf 16644333688) (lf 1253509) (lf 1253509)) (node (lf 133603213631667) (lf 131954818023496) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 15838576728) (lf 1761367) (lf 1761367)) (lf 9445872513900345131196)) (node (node (lf 5570453523) (lf 7084360455804573614104) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 14966931530) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1925351) (lf 3408159)) (node (node (lf 10537361555) (lf 119857237147676) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 1098993770618060882) (lf 1663171) (lf 1663171)) (lf 7584211023) (lf 3277145)) (node (node (lf 10805813401) (lf 7379562419573154644020) (lf 10805813401) (lf 10805813401)) (node (lf 129206509461643) (lf 11408850982) (lf 129206509461643) (lf 129206509461643)) (lf 16712130791) (lf 1134996725959720976))) (node (node (node (lf 13624270987) (lf 1116971880478507024) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 138553095848026) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882073) (lf 111056580591654) (lf 66526426882073) (lf 66526426882073)) (lf 2105567)) (node (node (lf 10182836931263069331460) (lf 9150449835259330035736) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738221977645) (lf 16375513183) (lf 35738221977645) (lf 35738221977645)) (lf 7852564549) (lf 3506479)) (node (node (lf 85837127663781805736280084) (lf 1116992771199516716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 93467883945996) (lf 47834058006599) (lf 47834058006599)) (lf 8657969257) (lf 3260781)) (node (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 129757137682572) (lf 11409358890) (lf 129757137682572) (lf 129757137682572)) (lf 113643749955258445950812216) (lf 98966985670700)))) (node (node (node (node (lf 1138823) (lf 837769597188259894) (lf 1138823) (lf 1138823)) (node (lf 1351139265865949196) (lf 9150485882748046737466) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12470404365078690807826) (lf 852024) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846119099)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 135252682399922) (lf 1004396185324437524) (lf 135252682399922) (lf 135252682399922)) (node (lf 191323345494106) (lf 107758045659192) (lf 191323345494106) (lf 191323345494106)) (lf 17249050817)) (node (node (lf 5838675991) (lf 1116978477548273692) (lf 5838675991) (lf 5838675991)) (node (lf 864795044787683484) (lf 909834883244310596) (lf 864795044787683484) (lf 864795044787683484)) (lf 13282196226605860028488) (lf 3547567)) (node (node (lf 270359) (lf 16643981356) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 846753699786588172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9224480056519836713138) (lf 3219847))) (node (node (node (lf 1105927) (lf 13423108168) (lf 1105927) (lf 1105927)) (node (lf 16174817425) (lf 119859653066816) (lf 16174817425) (lf 16174817425)) (node (lf 14161584277) (lf 134153572876356) (lf 14161584277) (lf 14161584277)) (lf 139105067180253)) (node (node (lf 2214731789) (lf 837753097467297816) (lf 2214731789) (lf 2214731789)) (node (lf 33539064487979) (lf 12819251250) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1098981670956892220) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 10330573015638421454868) (lf 7379562406379015110684) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11806492703664705601568) (lf 1099000917913403462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13429788193594314408036) (lf 3244369)) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 9932570644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 136905641205941) (lf 89619861700624))) (node (node (node (lf 1646737) (lf 1117024659922944112) (lf 1646737) (lf 1646737)) (node (lf 8929043885775664726162) (lf 117661569302606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 134155183489116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872510601273245884)) (node (node (lf 14161191059) (lf 9150395792063801491480) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 778328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 3162407)) (node (node (lf 12550627475) (lf 9150666010240467468316) (lf 12550627475) (lf 12550627475)) (node (lf 1459205866317692932) (lf 12818645080) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16175194343) (lf 3244381)) (node (node (lf 12953329809) (lf 9298023803242437673012) (lf 12953329809) (lf 12953329809)) (node (lf 15906463941) (lf 13153894438) (lf 15906463941) (lf 15906463941)) (lf 16577880247) (lf 864780748853870616))) (node (node (node (lf 7453250302387237781643) (lf 98965710602256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460787) (lf 138554572243056) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549304248486395928) (lf 93464394399786) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 2056415)) (node (node (lf 99516339626131) (lf 9150485864056349065240) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311917) (lf 122610311200806) (lf 68723839311917) (lf 68723839311917)) (lf 134156258156740) (lf 3309875)) (node (node (lf 121506572230805) (lf 1116994970222805036) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 107761535320076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541484) (lf 3457393)) (node (node (lf 102816082649227) (lf 109963377180726) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 103366038880306) (lf 5302214727) (lf 5302214727)) (lf 140754200477940) (lf 109962102112300)))) (node (node (node (node (lf 1335435) (lf 1080963977066709046) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 117660227125306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 115461338054716) (lf 16309215443) (lf 16309215443)) (lf 68727329366077)) (node (node (lf 9731956875) (lf 702645107706527768) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813337) (lf 1004411578487455764) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 6980042808) (lf 14832853149) (lf 14832853149)) (lf 1157563659344281792)) (node (node (lf 12282175639) (lf 7379508363183486566428) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898681500) (lf 122608700555332) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 7181262891) (lf 3260741)) (node (node (lf 778267) (lf 6715425586424339398702) (lf 778267) (lf 778267)) (node (lf 5973286983) (lf 76972793724940) (lf 5973286983) (lf 5973286983)) (lf 13724918087124272316468) (lf 3441021))) (node (node (node (lf 1630343) (lf 14362632278) (lf 1630343) (lf 1630343)) (node (lf 32439284424723) (lf 9150666030031676768320) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482261) (lf 134153707094086) (lf 16443482261) (lf 16443482261)) (lf 141304224719037)) (node (node (lf 10805715085) (lf 1116976278525018136) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 12819333180) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 990899677141106756) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 10330573028833030774804) (lf 7896107269240841109532) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17248559265) (lf 990902975072010314) (lf 17248559265) (lf 17248559265)) (lf 16175177963) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 7084369478396991160372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 115458653700116) (lf 14698537163) (lf 14698537163)) (lf 16980549813) (lf 864780748316999696))) (node (node (node (lf 2885787659) (lf 7084234350616960499728) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286643) (lf 136353267253326) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 801734195516096550) (lf 135804116066455) (lf 135804116066455)) (lf 1007727)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 1564776) (lf 35738222026781) (lf 35738222026781)) (lf 1990819) (lf 3326251)) (node (node (lf 14698373275) (lf 837768490630152236) (lf 14698373275) (lf 14698373275)) (node (lf 1646789) (lf 134155384815704) (lf 1646789) (lf 1646789)) (lf 16040943791) (lf 3162467)) (node (node (lf 352291) (lf 117659824472116) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 15838576678) (lf 15906463885) (lf 15906463885)) (lf 9150697582724241866934) (lf 810737553593761820))) (node (node (node (lf 24740957888517) (lf 102264245534736) (lf 24740957888517) (lf 24740957888517)) (node (lf 134153036538034) (lf 9396019212) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510733439179) (lf 1062942977796276266) (lf 121510733439179) (lf 121510733439179)) (lf 2023615)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570810909) (lf 882798991828877354) (lf 68723570810909) (lf 68723570810909)) (lf 6912794663) (lf 3178809)) (node (node (lf 121506840682645) (lf 1116998268757737516) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 9396092940) (lf 113812943986823) (lf 113812943986823)) (lf 7852679251) (lf 3228021)) (node (node (lf 837765199679471754) (lf 119858981978166) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 11946098738) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315) (lf 1335340))))) (node (node (node (node (node (lf 286725) (lf 138549404860460) (lf 286725) (lf 286725)) (node (lf 33538124898317) (lf 9150666024534118629430) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198289) (lf 12616958008) (lf 5302198289) (lf 5302198289)) (lf 16980599019)) (node (node (lf 10537246859) (lf 109960827043856) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796951) (lf 909804096918732812) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 882803389405626418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569)) (node (node (lf 99516339626117) (lf 9150666008041444212760) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399665309) (lf 12818513976) (lf 103916399665309) (lf 103916399665309)) (lf 66528037642341) (lf 3506491)) (node (node (lf 121508719730829) (lf 1135017065582231596) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 846753699786440716) (lf 118211393151111) (lf 118211393151111)) (lf 16443662547) (lf 3408249))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 138550948364346) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 134153036005436) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672658288700)) (node (node (lf 13892706443) (lf 7895909108658213191704) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542169) (lf 122605479329812) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810589) (lf 891816087292264508) (lf 1810589) (lf 1810589)) (lf 3293443)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 1062972120760156228) (lf 1581247) (lf 1581247)) (lf 16040943819) (lf 3260743)) (node (node (lf 1319063) (lf 102266258800686) (lf 1319063) (lf 1319063)) (node (lf 57730333745221) (lf 990868890010189836) (lf 57730333745221) (lf 57730333745221)) (lf 16980549875) (lf 3383707))) (node (node (node (lf 13490135175) (lf 1135026963804553306) (lf 13490135175) (lf 13490135175)) (node (lf 133602945179827) (lf 9150548940839411433544) (lf 133602945179827) (lf 133602945179827)) (node (lf 134154513055892) (lf 134154512400466) (lf 134154513055892) (lf 134154513055892)) (lf 139104664395965)) (node (node (lf 1543675923) (lf 95667712540696) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393243) (lf 13288333382) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1098999263142936668) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 3959660571) (lf 113260167282716) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1004423677276291154) (lf 680003) (lf 680003)) (lf 16980484325) (lf 3178841)) (node (node (lf 2214797329) (lf 7084387492795500675124) (lf 2214797329) (lf 2214797329)) (node (lf 15772246155) (lf 6567806583544469602324) (lf 15772246155) (lf 15772246155)) (lf 8121147447) (lf 1080953530431176720))) (node (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 138552827412566) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 108856349229094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105595)) (node (node (lf 10182836931263069331474) (lf 7379562404179991855128) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33539064438813) (lf 15838576735) (lf 33539064438813) (lf 33539064438813)) (lf 7047258181) (lf 3408175)) (node (node (lf 51131384569877) (lf 864791188308672556) (lf 51131384569877) (lf 51131384569877)) (node (lf 1876165) (lf 81373255860236) (lf 1876165) (lf 1876165)) (lf 1974385) (lf 3260777)) (node (node (lf 10847144912193109418018) (lf 7084387493895012302902) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129757137682628) (lf 108863060230186) (lf 129757137682628) (lf 129757137682628)) (lf 66528305946681) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 1351112876580225036) (lf 9150449853951027707962) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 184723188547600) (lf 14093533240) (lf 184723188547600) (lf 184723188547600)) (lf 16846315707)) (node (node (lf 702640716170477700) (lf 9150548910053085855760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 12819005460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1062952873400696888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969217)) (node (node (lf 6641530511650192507012) (lf 864776894657429532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139101174472885) (lf 134155384815672) (lf 139101174472885) (lf 139101174472885)) (lf 13282160193960349040712) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 14630469676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 765688909446594572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846315731) (lf 3506553))) (node (node (node (lf 10000375941) (lf 981890282822516800) (lf 10000375941) (lf 10000375941)) (node (lf 1581201) (lf 9298059838636526469184) (lf 1581201) (lf 1581201)) (node (lf 16443482323) (lf 120959433146436) (lf 16443482323) (lf 16443482323)) (lf 139105067245805)) (node (node (lf 7600842263877932630150) (lf 9297861658262689251352) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289750364184) (lf 1826854) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778331) (lf 103361073053756) (lf 778331) (lf 778331)) (lf 3375377)) (node (node (lf 31337759301653) (lf 102265050841116) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 122608834773062) (lf 1581121) (lf 1581121)) (lf 9224444023324234301610) (lf 3342667)) (node (node (lf 1269911) (lf 117659421818926) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 9932423188) (lf 1663051) (lf 1663051)) (lf 16980582645) (lf 89619861889040))) (node (node (node (lf 13490135173) (lf 16643981379) (lf 13490135173) (lf 13490135173)) (node (lf 133603213598867) (lf 136352864600136) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 16375513176) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345000124)) (node (node (lf 10134659219) (lf 7379508360984463310872) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 14094426194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990887) (lf 3473695)) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 1099000918718709842) (lf 1728707) (lf 1728707)) (lf 7584210991) (lf 3293529)) (node (node (lf 10805813393) (lf 105565196386356) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 11945787430) (lf 129207314768011) (lf 129207314768011)) (lf 16712130775) (lf 89620398571544))) (node (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 9150666044325327929434) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426767385) (lf 801734195918815274) (lf 66526426767385) (lf 66526426767385)) (lf 2105535)) (node (node (lf 86321931657363) (lf 9298023787849274884120) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738221977629) (lf 16376389748) (lf 35738221977629) (lf 35738221977629)) (lf 16443613413) (lf 3522863)) (node (node (lf 85837127663781805736280076) (lf 864793387331960876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 97865930522636) (lf 56630687948871) (lf 56630687948871)) (lf 13577380161132323242088) (lf 3285391)) (node (node (lf 32438747504683) (lf 8855301946572114755638) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 129753781469226) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 113643749955258445145505848) (lf 100066497314860)))) (node (node (node (node (lf 1204359) (lf 864791194952532022) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9298059835337991585850) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 15838576696) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9298289549712696230074)) (node (node (lf 3154239499) (lf 136349106503696) (lf 3154239499) (lf 3154239499)) (node (lf 1107989974220161174) (lf 1004400583371014164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 191321265094684) (lf 107759119401016) (lf 191321265094684) (lf 191321265094684)) (lf 17249018097)) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730676) (lf 1004413780731969604) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1925227) (lf 3178821)) (node (node (lf 778273) (lf 16912449580) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 891789696731381772) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 3375485))) (node (node (node (lf 4765048839) (lf 13423370312) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 131954281152576) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400341) (lf 13288276038) (lf 16443400341) (lf 16443400341)) (lf 139105067180221)) (node (node (lf 1224996691971784716) (lf 864774695634173976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550665770) (lf 14966734898) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 945863680867319876) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 84628054252200188107210772) (lf 105563585773596) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 945866978798223434) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13429734148749317144620) (lf 3162451)) (node (node (lf 1564823) (lf 138550143057966) (lf 1564823) (lf 1564823)) (node (lf 12175328513094792527882) (lf 103364025614356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712114357) (lf 810737552788455440))) (node (node (node (lf 1646745) (lf 1135043456478969976) (lf 1646745) (lf 1646745)) (node (lf 8929061900174174208146) (lf 8855401038958056620110) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164807) (lf 15838576744) (lf 135804116164807) (lf 135804116164807)) (lf 1056891)) (node (node (lf 12013723795) (lf 9297969744653746339864) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1826904) (lf 1548349) (lf 1548349)) (lf 1925315) (lf 3260711)) (node (node (lf 14698111123) (lf 9298275991627431346204) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 6980100184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194319) (lf 3277149)) (node (node (lf 864779649611399312) (lf 109963242962996) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13624713357) (lf 13556596774) (lf 13624713357) (lf 13624713357)) (lf 16577781975) (lf 10939990040))) (node (node (node (lf 1155085) (lf 7084369458605781860368) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 138555109113976) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 846770194340085802) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 10537312403) (lf 9298059816646293913624) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 6980100134) (lf 68723839311901) (lf 68723839311901)) (lf 1892455) (lf 3375413)) (node (node (lf 103914386186381) (lf 1135009369000722476) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 108861046964236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1990771) (lf 3482023)) (node (node (lf 129205167055019) (lf 9150485880549023481910) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 107764085456946) (lf 131405532717255) (lf 131405532717255)) (lf 16712122612) (lf 113260637044780)))) (node (node (node (node (lf 1335443) (lf 1116992774085738550) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 119859250413626) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 12617187388) (lf 14430134419) (lf 14430134419)) (lf 68727329235005)) (node (node (lf 9731956871) (lf 6641530511643681980440) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136309) (lf 909808494965243924) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 120953259130936) (lf 16980353243) (lf 16980353243)) (lf 3187075)) (node (node (lf 14429659287) (lf 98966515908636) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 990899676537126980) (lf 532543) (lf 532543)) (lf 16040960235) (lf 3293509)) (node (node (lf 778263) (lf 98967723868206) (lf 778263) (lf 778263)) (node (lf 7047028807) (lf 1098955282677432332) (lf 7047028807) (lf 7047028807)) (lf 13724936101522781798452) (lf 3473789))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 9298276011418640646208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 13556842570) (lf 16443285653) (lf 16443285653)) (lf 141304224653533)) (node (node (lf 1187981) (lf 1134990677302935576) (lf 1187981) (lf 1187981)) (node (lf 103916399648923) (lf 14966816828) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 1098986069003403332) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 10268893333) (lf 8043681221830785957916) (lf 10268893333) (lf 10268893333)) (node (lf 1153027620231151776) (lf 1062960569982378058) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16980484331) (lf 3293523)) (node (node (lf 1318945) (lf 7379517383576880857140) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 9932832788) (lf 15772278987) (lf 15772278987)) (lf 16443547829) (lf 963859940119330832))) (node (node (node (lf 5033271307) (lf 7895891089861657165840) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 93462246801446) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007711)) (node (node (lf 14161436819) (lf 8855256894083166552088) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 852063) (lf 68723839311931) (lf 68723839311931)) (lf 8929278100447367282850) (lf 3375405)) (node (node (lf 8043618171440365453450) (lf 864790088797028396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 1062970465587028060) (lf 15369576645) (lf 15369576645)) (lf 16040911055) (lf 3195235)) (node (node (lf 417827) (lf 119858847760436) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 97867943788586) (lf 15906611397) (lf 15906611397)) (lf 2039929) (lf 819744752848519196))) (node (node (node (lf 9887580933094851559428) (lf 9150422809263519252496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134152566751380) (lf 14966423564) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139091) (lf 846774590507515954) (lf 138003542139091) (lf 138003542139091)) (lf 1958111)) (node (node (lf 10537345173) (lf 9298140881439586730008) (lf 10537345173) (lf 10537345173)) (node (lf 68723570745373) (lf 1004410480452206634) (lf 68723570745373) (lf 68723570745373)) (lf 16040911047) (lf 3326265)) (node (node (lf 103914654638221) (lf 1135012667535654956) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 129751768203276) (lf 127008023060679) (lf 127008023060679)) (lf 7852679219) (lf 3277173)) (node (node (lf 1053944579064422562) (lf 9298140897932261146678) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 120958225186866) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615707) (lf 1597484))))))
set_option maxRecDepth 524288 in
private def p25993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70c47047778c0e34023adc3251a651d6618f8d188e7b00a439e47158b9a17c219bc31f066d086e192821a83e707740f943bb868a0eea1b8c34306e10dde1a1837683d7076c0f541e783b6079a10ec32504390ede1a283b6856f0c8415b424183be0902199c31f06650cc618f83308e27009c1aa4417868e105a1b9c34306e50dd61a1837488270d1c2094415868e105223dc4af08f51b2e38a86ca8e131c5438946ef8e2a1bba0d1c75b03451b1e3ad86c68d671d6c35946c18eb61b02005c70900151ab638486ac8d4f1d64353474f8eb21d3a39fc7590e7d1dd63bb87748dd71ddc37546e38eee1b8a3a1c78b0e851dfe3cd87988ea31e6c3a847038f361c0a370c79b0dc11b4e3d386d28d531e9c35447418f4e1d02380c7a70e011be63d386f88edf1dbc3bf47578ede1d5a3a6c76f0e991d563c187548e6b1e0c39a472b8f061caa3a4c7950e911cce3ca87328da31e4c36847378f261cda332c7ad0cc91d7e3d486648ebb1eac33246d38f4a1992261c75f09851b463ae84c283471b440d146cf8d9e068a365c6d303451aa636581a280171aa400546a78d4e002a15cc32105710aee19082ba88a312c4228445589621152229c4b108a50ed61a283b487730d141dc43b3868a0eca20cc347083115060f085409a930ca46a44ce3896a338a69cc3271a71349e25b8d26941f07845074d3b865234ea698c08b1a6134362c98d0c99cf0d046734d05864234122fdc3430bf533462518cd0844b0cb411244038972100a0fec1e103f908060f0820083ff07840ff4487896a121a1e8c34d07a10ff625c83fc87f712e41fd44018972100214ac32b05290a66195829885ab0ca416a42cf86520b3a166c3290599080e0f0820284a3078c128425583c60952215c34f08550e4e1a5839288cf12dc2334465896e1192231c4b708c50a4e1958292852f0cac14b425983c60962129c1e304a5095e0f18256840b0784102439586960e521c8c34b07210e361a5838c871f0d2c1c7445f896e117a230c4b708c10cfe193833e9aaf155c4f8448f896a123a245c4b50915122625a8488891b12d42464d2b83c234aa672c4b719c9064e0f1819299db0cac6764d55847e345407546bf8f161afa366c6cd0345354e26785c08e8b1d6c3a246fb8f161bea6a8c59d06b2353e38f87808a83087c03582008a7714ec2a084de815302a4052802086b30d041ac4d4d8c12128c3274d4b838a0b740a3816c8d931c543644d498c160b3a6a3c5550aa6137a6a2c32b023a0a4a3c4c78b0f11350e37887169a8319a4338864a92eb0d0401380e91a460d6248ac975127224c416d8914941f0d3429684de92eb283c4be82dd12e934fe0178ce085a30ca416846dd8e121b7269ec259004207d40ac82d2847f077c11f4a0f85ce0bcc5074d3b8c160b42680c6931a0134e634a833e9a6f08241068bf100ce2e0269ac32703a60c3c19f4d3381260872698c1cf061612ac69642d386520b4a697c3290c160b4a696c151031d34ae29680730405274e2738510938b15842ae84de937b113c23941f1841607c246cc89700f6254246ac46f14892336236846b149d232e46c88cb119a26f415689c4919b0a8415289d29197236446a88cb05462332694c6710cce17e2693c11f08c50d6e01284eb06b507c6275851b0682077402e802503e11c7e3ac871e8d731d6435c4d2589de19142e04d238e421aee38486ba9a43133426786169a3f19dc33982249a3b1a543284d1b8a9e0c94049821a9a331a241994d1789d2187429c4d158de21ad2689cd070d221a0a688c34b097212dc1ca46f18f261bc2687cc3309d230d2686c0df08550a3e191828e9a1712dc66b8021029a06f2684c70b0dcb1e9c37246c58f361b12683c6070c0a137a1ffc4b9015a0ffa682c60302960ae2681c3290c2634062a986828327164c06f8254832306440d281928bf713f401b83768bef17ec33485f699ff1a4c325476b8e821e9c35e46a38c3614e229bc71b0ad61a8c3b5853686a70d041a94cfd805633ee069802099f30d041ad4cf783a6050a67ac1cd02850d5e1ab853919e71c6c678c7830ed51cf60bf873c99df18742cf46db839a074c18a469f817e023a0f8c1f10db61a7c38b835a99db176c09482968e531ca43c9871699d70e9464e4ce9828204fc0de4ce789da009c1ad4ce58bb604a423146b78ede1ada3c7c6c10eb61e3a671c60909153386033808e99bf043c00d86d50e7b030404746d581a2033c0de400789f6001c288873d0da90ffe2b183fe8cab08245f546538ca6199c32a4ccf83c609dc667476389720ffa391c7930e5107a634f8722800f001c00084fb03d11cf63c987608dff047c0de46ab8d561bfa352c6a50e791a8635087628de71a9437947258d421c9266ec72b0f061cea66dc7930da91bf636a87930df9336627d851099af048c093802099ab0494090802099a7046c08c802099a318240a9848a93e312d41de83fe834306840cd8601057618a438087a70f2d0cd618f833491db010c025802091c301ec05b48d991c223b4155829f11b123b647089f1053a23b2470c2a905360a9c4704ccf81a6162412a4ccb834e06bc0c74cc9835206c40c74ca587523292132c2651992332c613426584ca09ac12e8c04999b19bc333815105a1332e1308bf49993301c132cc1904ca2fca1aac34106a9) (q (ReplayFast.packedGroup 6 0xcac196832713420a944624e5f86520cac72ec0df0b26096272dc329065a393a72cc97d054225b272bc329065a369a72ac1810629394e2c482529ca3246c48c82df1241393e03381fc9c9b160406684169c9719bc33e85f8937f26fc46782a11399114623684509c930bc43ac4e47864218043694e45949a290c20488869b6316446d84e438b4e16e44e24e418116073c0c74e3f874e274a71ec15d0c2a122a04fc6910b5e17d204ec09d013e00826b0cd61066d38ee0a38601057138e627885489b570bfc0f78daa88a304542e284508ebf1c0c3af4e3799aa008412282969c63235448188f308d223ea46ac8cd11aa2992716c995130611bc45d4b6982ce05a45b44a198c0217fc50c4e238a6618b2710c12908cd03760a6818881b3037406c81bc9c3f106c22f4e1b81f200826ccc151060e06226c1c1c905e21a24153833291270ca40a881bc90ff0544169485182a60f0c24647cb894e02341b483f08d9b129c6ca8e0100410aee15d86cd1c4638d42558e311c3e214442687cb0c160c2c0a88d3b0ca2194c2c4866b08021d8c1bd83bf1c711f2e3668e231c6e225c71a8d9914d60aec512814b0f960b5c43f8d828f971b3471182bb1c6a1f2c43fc5631c5a0ffa3e5c6cd1c4638d46cc89951c6e225c71085c983a234e215dce370d9a388c71a8d99132a06a405380ab015a26d42a782bb109a21442e48e1b1c4117260d884ab0b910aee0d481b1012212ac3e487cb11260aec43f85c98616172469d42bb83de180c0a5821b0dce1c0c6c682bb11060b5c69c4e398b72137a711c6cd14e608a471c808b1c453756100855b1ba9387e3668e1f1c6a38dc71cca5d080a01545274e378d9a29ca71aca73112e102452e4e338ac602b42004e31912e29cc2058a4e9c4328e45128a6b05b6052c6c14d73829e33ee0538d728b9306a4664818d011a33ea08bc1170b91363616d81ef1b19387e7108e1f0ac602b41ff8401069a0f641e08e2f061606440a88d3b01a6078c01e8109004138be1ff80ad0ac638b669582249c5705ec36a4e2984b637f41324e1f9c421b3470f8e239c461b3411780531b3229cc51c8995136a289453589030d1e07bc16d86030296072415d83351c4f1c0c3864e238d9a34c41858237095634b2710ce231c4138960338e189c470f741ff4e218d9a022c70fc2371c3b074470dc3111a71376e6ed83589c33149410046cd84661b32684cd09043536f61858dbc9b33127c6cc46cd846208ac3498897147226544da81cb0126386452e8545095615d433c86730ca20b5c1858313144a278c0f78daf0dce1b94381870b066a0cc432b82a705360adc4818a0304721b3270cc6930aae385e2a285749c2b225c52e8407149d384e0a88d3a9b0728944ca89b51abf180c6f1410386ba129430483bd1aee357c24383e70362108429f8d8307f903ce079810300413846014808e9c1f106c2314e0d89de1702705c423088538262ff86289bcb37940b64e0780560162702c1210525380e14985d504ad38060a680f7031537fe11d8d049bfb034c1284dfb825211926fcc11f08c906860f781a09be737cc20d8671091537de1a7834d0911378e0f78d1b1bc60aea6fac1ef1a351ea60a8818c8237129c0d7811b023235d46ca87a88b9317241474df38836122423183c519ad37c61e2815b09193406022804d19a634026f6c3bd1bd937be08b85c90f5937b6333866b1bd712346f4c1b10ec5288630085ff1441379e364816e9adf12646b74de58d8e1c1a6f1c7030dcd3786017808e9bbf06c424644c38d42130a6eec6ad0e41376e2888dd98d421c626d9c3291b65375e01586e30041375629687629ba714041c94dd18a8a194433985749aef18246bb4dcf8a4a08a41004dcd823a050a6e5c3790759372621f83f09b8f0cd40b786c70e21371625283f09b8716342ee4dc1829a053c4764dbf829a053c0104dbd82a234ba6ddc14d01ee06326dcc6690ce219426dbcd4d086e06326dac5d30d0536ce30782d11b6316343414daf8aa2086a696c1d11a5936b617f8ba29afb0bdc6be4dab828e180415d4da983260b426d3c52503fd1bfe25b86fe9b4b1a246d04da386ba0f9a6d0c3350c52367e3bf870c81f703ec07780209b3b07bc15d4d579aae0ef405580a70912366e21180209b3318246cbc1531aed365604681090315364e19986c10275364666a82989b1f185424746cd823a0a5a127c60f02aa093c16a46c58d8a1b32364c6c90f4536360a586030575362e1ae84409b13092c1494d8786ba0faa6c2c11d0531360e1bd84de9b03358419a4d7f822a04ea6bec689066935ee0a9848c9af3054418b447b8292124c2ff847a9aef0ef42464d75839a03fc0c54d73878201d26b8c3bd07fd34f63b886e50e0234f410d41a18c0218a40d087970dca086a6b7c3bd1adb057430a848c9ad70de41fe4d6986f210046b3c67908c9359634783349ac70d741f84d618d661c426afc5470b72192a6aec14902dd356e0a3816e9ab3195c19a46c18d821c4269ec19b057534ce352871c9a33022c0c54d018042337e079814291c301ac03987628dc700e401d81bc842b1b8c10a47ad83461d723d5c4ed1aa11ea604380208f4f155c2ba47a586f211923cdc0df0b26095a3ccc6e104211e563bf862c8f27078c69e478b805e337a1abc34106ad1a8e27486a28f07) (ReplayFast.packedGroup 6 0x2b125a2c4e715892b360128ac4948f0ddc5238374954314941014a99958a2bbc5688acd15660d0427380250afa33e40ee851d0e2e1b44549c4fb155d291e21e8ae10cda19ec2f88aef15ae178c4ca437586ee2b845508a99148e2a6c273802507360d6438b81e907ea0dd454941df83be1b442c0857f154610bc5554a4795c219b433d8b4508722aac55385f10bc610b4523844f15452d161d08aa689872cec21c8aab154e15f42f184c2966301ec4c44a99953a2a6474c8a9a95332b845538b3b09ce00941d383590e321a845758a9886ef3a841bb8b3108952cee27d8a9296632aac570866d0cf62a9c2f885e316572cc4520c3a11d322a721bbcea106ee3a7459d8a41086a2b84336867b0be22d1421a8b4f08ee2cc41d08e9916552d3e25a8a6a968b12d45a2847714d529061bb8ea11d3a2cec21a8ae1169e178c5a28477096a12e41ae8b5314820fd474c8b2e96a72b8474c839f165d2d3e25b84b516ba2d3c23b8e9514c12c3e5848b0f16b92cee5708b4116c22d4c2f18b3a96c319b433d85f096a72b8459d8b4787522cc61ae8a4e961317942f18b08961f17a45874b21896e12d47104af581a6095a1bbcea115c22d842728af506ee2cc45908cf90e321a845a985e31c7d2cc65708b610cda19ec21a8b470be22d4c2f18ea507422cc2752ca47089e2cc674c8b30948f12dc1ae8a4686ef2bd40008005004a2c8421a8e99168e2d4c598857d089e0e841bb4af589f62bd2751c5250a913a8674f8a9084ef1624069827704ad3a7e21f8e9d80ee0fa21bac03709fa0dd274dc1850639344601e8d109d3312dc25c803d07560e3a74bc4cf04a93a561ae846914911a8e10586a28d771aec3904e93896a12e4748c0730a5a0f42747c58904ad3a3600a808e9a8712dc25c8d429b3f367c3124e85857a0c5a741c4b7096a355273cc2bd062939ce45488fd09262412738c1b9035a10ec0a14daf813636ba3a4c7490e31342604d85511a1137fe301875f1bfd39a66cf86269cc31da438f83529c4303542154dc78ede1d9a6d0c46d13b935561a78d0c9a870e5c68bc03d071d345630a815d05a533be34485ff1b4133761848d3a96c71a5c2fc4b5586a62d366ec850e95d70e9c2738e7e95cb2d5444b4ad984560802567c05f1d051306260841895971354101473f8e7e1bd255ac6970be22ac633c8574951f178c2384a7b8bc6142a4f4c2bd04ad279e305864c8d771aec07449bb8ce219a42dd864c9243176c71048c5807a0e523bec59f0bd91aa66be86a90e151db60e28dc68c3f03342c084188c3b0b7c4af459f8e121e4215ac16715820ad455c44bd8ede1db21dcc68d0bda1e443848336856b2ad4556828514f6167c25e84eb09da2b945758e851562187415a861f0efa2a3c21b8acf019a0ee23bec0c9004e03a468a823e8c3f3a145588aad050a0ca41958327025a0ab446289e703de259a30ec25f0efa2a3a15ace8515620ca4193861d056a2af43228317063209e40b08a8f0192009c6aa461d86520cac4dd85b713d1167e55a859f14f62a3c3be8aad050a187c5568285086e2b3c066861c8efb0ca4193825b04ba395455e461f95d619bc195867d15a617d42f38a028c3b10dc5678ad30b020e8c11f8d4306a5167e55a80c904be3a444ba83a315a514e625f823e82cf0ca41958e73158229ec0b3825b0b3e2bac13b858904ea2a3c12c8b4d0022006c34f8539035606cc1f2818c8a732a3c55e8e5b15622b9428d8209004e0ca41938cf90e421c6c35d8cf101d614e417b82eb1419167e53d859f1cb62ac22cfcac11ce629ec0b3859f1ce22a3c0138329065609640628e5f159e15f412d861d0b3a0ee46738ae50e4233bc35d80eb01d207047468ab88c3b3a3c3c0459f9cbe2b3c2be84d51cd22ac430e8ae50b3e0ee61f283dd15b22b2c030851d08ee106466e83b88b3f18745728e5f159e15f412d80051cf22a3c1398abd19f21c743b7859f0c3e0f9456c461d89aa39a4558851b1cbe2b3c2be825b12422a3c1398abd0c3a08242cf877d19e2345a490ce5f159e15f412d8e8f0f02167c30c8329064e187430d8abd1cc22b620b3ce5f06520cac1288dfd04a603142c4816706520c9c18a81870891059e5758acf15822a3c0d581b3157a09bc7498b6315ca0f9456c818d0c3e059c4904e938cee19bc32683e50c9d2d8e0138329064e09bc30e8cef139627543c082dd16c53a460988ad29d1f1c7c6734b4d818a2d32746c5971cbe08e4194832b064e0a9415689e7028e1124248816f0d861c0415c8e3b0af6167a745c161011d33be2be8cee9cd30ca41968e689d1317942ce4e87865a0c9c05f82369d0b0ca419685251cd11a8e28d86a29d0711dc1dc4e81865a0c9c11b4e7f8bd2144273ec05f076d39ee4f582a514592d3606583290656397c12c8589169939e606480cb156a397c5674e77854a274a73ac2a5055a259a739cadd09ce2b02738c329065639be0698258826f1e3c09b4e6d8bca278a735c4d50b8139a60338204810301740404e678a5a01cc10244c3898614425b1c6b901d5105e28e83b686ef0ddc20b8b5b8d4a1c9a5aac46d11192c36259809b03452c2e42d82a310b92c1e5838b0b16b617945aa4b0b8bd2179c5b14b07960e2c2c2f18b0c86e313e41b84e65807a0e4a731c0610a3a0ee2730c187063126861d28358918b))) (q (q (ReplayFast.packedGroup 6 0xbbc16c890c9e7317041324e89859e3a241684f3782b2080279ac4a50c95360e79782968efb0ab46c185990ef93cce20e846289af135c2b24f3186ba112a797c1af05a93cb621083bd090d3cae017810e9e53147c2a44f2782a20c1c12182d09e4b129c0c84f2383c60a526f2ce3b05d6051c6f24f2186f23c22566c55f15993c7e73a84de9e3b19cc33c841d0b56165278ac5091e293c6e08289e29e33118c22f8127072139d61a7834b08bd396673a8e589e2f19ac33c85f8900b200c40284de8fff1ff43ff84de9e2b0a8c7544f13932a11a44c64f118b26111a787ccd708c93c3611c85949e1710746934f09883a117a783c0af03793c1624f848c8f2b01ac10046c98d9205b23acc68505ea07243ca87589b2704546c9475985ea0ab43ac4f039e060ab415488b09e0722dc155895e9e030bdc4894d7b894635ea77fc1370bd93bf615e81fe9bff12bc6ff4efb8036005c0574ef9848633b277bc66b0cf217c277ac995054a25aa6ffc3231bfd3bbe5e08eef18b13bce180825904fd3bc601e83fc9ddf099c6004eed873230c2775c305061e095a774ca4d08de29ca3b5c76b02753b9e20289889dcb06bc14b4ee382260a3a6adc2e71ab5114e2e284529dc31014518436386c616fc27a4edf8b7e0d9c27a408383920394177808302713b7606d81bc8f2b1e54386495b854e0a844ad478f82761e3c2f64edb82520a6276cc01700b13b5e18586509d7b3af44ca4ec181b63b023a8c7510e193b562538d749c1305246f38e08832b0394099413d857a09fa09cc13d032a04e2769c2bd063121c60aa88ec90b73b4c4388859053e216a438c2a5055621c2769c87b13c60a744314ed19d9e278c4e182a511a53b3e76782ab053e237a767ca07053a241a766c8eb055628f24f4c27513d1364e0e48d929d77019475d4ecb805a0162764c03b08cd3b1e20f80209d8b057416a4ec382ba054c18d4ec1857e095a75fc49908361102746c00d1d193af6236898c9d7705dc0474eaf805e3aba753c00f1d4d3ae615188b29d6f19ac33c85b50be53ad6161820286db0db42294eb381a60952758c6d5021d3abe0c0810f0036023a756c0d908553aae08282809d53171c2f7497f82a20b423b9c7890ee525de4bf82f105b225da4bfc96f05ca25fa753c01500b13a9606b82549d43073c0c44e9d807a0e4274acb4d06b13a26037820096c3139c5b04e7789ca3a22711c6871c45046e0d3811a9c8b02fc708450d89de1432575c4fb15d52c361928b0c9b2b129c6ca4e3f824a0a6271dc2eb1c75214625088509b2f0c342e44d7d838a35f26bbc49f1aed0d6e2508d9686830d041ad4d358d2a34d2668c4b519a130a61cf83a5185137ee0f181e11bb30c5c18e815105a9371e1e080a707f936862ed8dfa9aa312746a8428f8b8e0a3a6a8c41b1a1933ce6798a489a872d747224d0d82a6122a679c891080e29621c7c041071d33c60d781a703152d765ae84070816296a5aec88b080a2252293c52707a12d4e27f8390969f00fc0de4b3b9462101c5154b2b93f6101c4fa4acf9b62095a566c55b09bd2afe33987629567019c1014aab8cd619cc3254aa78d2217c2551c1d1067d2a6e2db85f6952f0a8c1508902952b161c2154a418b1217024e9c1811a7d1c8627785250a191ab62778d250c8a13542a444c188ee130456746a380360044047459b8926252229bc35d075914d6185864e8a1b19142a444c38302378225ec42b088d10462d7831c873733c429a437780ce08021bac4b70972345a1abcda111a10d1e2ce8dc70a1907c64e9835283bf095416a40838d820cca040c2330a9101761ba8e9300ba0f545488acd156612d425c852307a2016c1ea8ae1158a0ddc390871d0e321ab43a686a10106020403f820702c20ddc38e874d074a139c25a84b90a460f4400d800f157e077c0878abb04b609cc13c8ab715de15fc2f28d5081070e9427381b90cf612e40ef8083155e0a6455d840909f627ec73b88f883bf0e940968ad708ea17a455d40839526143a02ec05d154e0174574837515c219b433d8083155617c42f181df1656112a0efce93152a146c0ee8b3b09c60d340ef842d14822a8c1a384c283bf12dc25a8a9b088e0d041ad8d0d0e2e077c54b408386ea01745708ae9010610bc55183471d262a5428d820b09c610e454d853706b5020e02e8ae906ea3a4c54a8ae101062a8c2198a9b07362d72041cae900ba2b8433f866d0822110c52085750ad60d74526405d95d20dd47498ae115662d4c56d805d158a10d45688ad7010610fc577408389c6178c2be86a3097a166a02ecad7169e2bbc012851b0416017427183a706ae0d640f887170e420acc39b86ad04ee020c55b84930c3e10dc5684b539d262acc28d820b09c610ec562802515ae0e9c5a949d39bb2274a2cdc61b0b352d861d389a11c7d2d7628d820b004a138c5a9c53706b12d3e1a086a319e60d6a5a2c57d0b392a7600d810e8737350c1cd8a9c9613101c4c44a9988122622523c0d3021d09060668240934337641ac437789ce26821baca4706ee0dd403b843b07d5291e1ba83770876291c5668b4f15c210ec5a2843115a22c240c28649087a2aec5778a99161e0e942be8d5104b6098418d82bd156d2c265a7843115a22b8421d8b45157e10f467c8aef0e3a15f43b78b090b3a0bec2cd4b4f8876) (ReplayFast.packedGroup 6 0x2ee41338bf68b1f163c2c586829fb3174c341858f08cd1c6e39a871a8b0b16142c186829faf070c17f807b02dd3cb63068f2c9fab072c7e9c2f506693f4607b810901513f3e07a810701513f362e685cb09bd3f2e2928ab29f931a647cf4fc78b9e17c27e2c5cf1f870de43d28fc1836a10027dfc5d11b09114e08a846d08a53ef671782368cb3196419b4fbb8d22192a7dccb0713c53ede22c804107253ed62e784649f670c1c43f4083854e020a7d8c107011a06427d7c52307a13eb62808682952b112c54a84429f57072c19a4e699cd20cd26c0c1cb1b0202da4aec95d07f53cee2698f3a9f533e9c4b0897905e2261a7d3cfa7139a0bd44ec4fa785da0bec5174fa58b1209627d1c4c5099a15227d0c38d12bb0e4c01f87628c3b257430e89649c13070c17f807b1c113e7e1868aa29eef19cc333857481db33b43cd8ce481cf16f4329400581da00140734a0d9eee283264cc9371476124c51a4c9794d229d4249894e925324a464b839919313cde2988f369e67174c7994f518d163d42771c2a51dc53c262e98f089af718246bd4f0b8ba63c2a709c5db1db5214630888509bef0c2c7094df39bee37ca6abcdf71aad3b2601e8ec89f3b16f41404f9b84f6191413f4ebd9d7a22ea79acc170ad63cd27cccf8518493e565ba820b17c93e167ca8f849e6b3cd47cbc20b17d93e56106820916d93e167c28b729f2715ac6114f91995e0e946514b53807a2d4a7c7c3791b413e3669583e89f1704ec360c6c106613e265b5820717993e0e7c18c4c9f0f3e1c60b48b5916a28e27c3cbe104162dc27c2c20b041a2f8a7c1cbe904162de220bc061082d3dfe5f2820716e93df60ea830f1a713dce2768c589ec3193421c86509ebb13ac2738c569e6b15ac5be47ab804e1eaa044c0891e693cde2758d0e9e6b19cc33585bd1e6913d62dd84f4925b24b449a897905ce282a75cce59116d25c63808d8c925b24b417982dd12e124b648882db1259324e72c8eb9117924a61d2839f1925228645089289dc336344d947058e0a1bac6d748a1855a228266ec1c911e52a5e54b8f73055a2372519c68f066d22d6519846d11d11dce2328e30826b072409a44d194020a84480408980a608a411984d1116a08bc28f86790ee6337414c8f2303fe069c0da8089009601547ae8f370782245651b8ee114551dce02a8915046622d411785310a9628e47b087729ef30c4c08582808ee723a44f682a50ee53d8675488e88ee728dc4f68a2b0d1614243b94ea988de28aa3b9cea90ee615ba45ac8b50626022c2558f6c9e6f0a647a681af00e922d602988b4922b19ac33c8edc916b22d41178229046614c425285bd0ce619ac33c85f30c9e24544da899505ae0c243868a250dc207bc1084edd8b6217d263ac3bd07f922d602a868d1ef219e463a8337066a0ab479b88a919ba22d263ac5df04663de42a3822909a219cc33586790e1e1afc63a8e311db616f42528f370c9e0c2402180bb01863b7413f8f1d0bbe38c47b08acd1ebf3d7c3eb4f6181c619e45a98465022204cc78a4edd9dba09cc2c9844498eb08cc2a3822909a219e463a8f23052a091c5668c11055a3c567b08900811302140448cd498eb08cc79b870f0f1208a428f8f7f1e2a0bcc6458c9d061207fc63a8f7d0a12288c0f789b29efb26ac0f78a129e6f0ab415188dc9a77352479b8d3a922b3de47be8f7319ba24546b28a729efb0cc419b868f1ef922d617982dd11693e06246842a9e2b1a3449389411e2a253a7bfc68d12d6260c78a89929efb255417989989ef714242b74f79839207144544f779eee0b7c17b892e9eef289c16e89529eeb037c22346c98d9218a2494c929054222b276ecedd04b13d760258f5c9ee72a5c5014f7194e629742028a4e9e3f3c2c78f42b9835e06d403a8cd283330a3c0cc82b8827311bc09c4f6f806e07aa7b6c10b03213d960858f2492770b8c172893a9ec71a347b14883812a024c4d6487394a638c242ecf6511cd216642c887311060aac42e4873854e0aa4431485993c621cc15688589617090c77282d090f700a402c487790f62c2c15682a510ed21ee4418863054221ea25ec49909792cee59d88809e4319e47908acc9ed711b44d74f6981aa11027b3c79b04ee110a7b2c2ab139909062bf82409143228c15188a09ec71a1451d4f6191e6101447c4f5d99aa1a0433f8679052e3d740de4edd8d0219fc06b8edc90e3056443843338d1e0cca7afc46f10693d760f180db11d93d6e346833289a30d2c2684a0d926e28341758a3a9eb329cc480846d14c53d5e27f83949eab162412a44d1869a13447a9c0a307f93d463468a369e7f19cc33c84251e7d3d3e20f84629e9b38fc71b4f4b91963042787cda11c613b3676689d09ceb23cc1568a4e94a739d4787493385b20bbc1788932919f0ab415488ce89af1a343478a5289a3134426b4f4980ca018c0de4f478062023a0a7c5290401045e11d8116829b01bc0de40fd839a03f40c6804d008a05340a7802103c609ea66ec2431dca33727a2c34f1d8d33162f28cc49e8707840f1882f1d8a208a7a0c499090d3bfe07281c10d0a166477f4f3f8b4e16524cec2a5133917be29481fe826f04dc2f74f3d918a0eb24b3c29d12cd3cee00c83908acb133c26a85649dff044c2e38efe921b0a9c4f1490b921a242c16e895c921b)) (q (ReplayFast.packedGroup 6 0xd2c1bc837d06f620f424a8441088e1d2c248849b093a038c533894908420f241e584df090a16547e68a650b3227740868e1a890b12c441e8cfc884312c441e81970c1a1d8c50e8679159a3c346f24413807e01841d6434f80c21d5409b84e1095a12c41a78413083620f42118421159a0fec20083cb090a11f40d481bb1bae112a209c34f0eaa00fc09b84e109620de41bd883d092a108456684df07921d8c0d88499091901863aa803f026e1384258834900c2104c1bc837d107a108c210836500422b341e580a70ec5104e1a484b1083620f4211842106ca10b4566872708020f2c7fe4061807e0184576839709620eac5998b4908261ce439285fb15ed2a7e33583fa951f055c0104755896612c452a803f026e138475f84b3107620e42588a55075600b4247c41b1e12387c23086710bae06bc66b84df079e123a01fc13709c212cc258803f14aa20e441d87550932106c546c5d7084f125421384df0786121a3aac4b3007e1d542588a551c3e04da213c427151d1d56259803f148620e42588a550eaa2a32547c5d31e311d5609b85d70eaa00b424c8e0f035e37ca546c03f1d392a1e1e18f40807f04dc543841b007d2a267ee84de8a3b147458d8399165914761ce83a3162100fe2588a450eaa04dc1de8a87007e10b4393403f826e0ef4258883d150e13845448393007e1472544c34f0abe0e243b180a7005a366a543c137077a2a1a28ec51d0ec52a1e09b84990e351d2e0d883f9091d04de03084e1096612bc258874b1086298452c8841026e2a2c7fd838514922a245438a8d08c6028c33485d31122137c2058a690a7e15d2544c4af0e9612c453084b314b22a2c7fd80610cf219ac2f88a88951b12bc3a584b114c212cc52c8a8b070a04dc420884300c213843b18a8708c6174c3a34a87895e210c42084b114c212cc52c83851ff6292425681b7023e117468988fd150e29aa545c46108be06d43d2c679080104de2578841096629642588a6110861d2c27081371ff63c847e08460826f2bb43a584af14da12c45308ce513fa21042598a591086018452487a514d616644ef8137088a111c01683d30e6a0e1c54487630352028c0538d0100b12a262578a6b149212c453086791a4e23f4543c46f16ad04de25780e3020a23f415281368f4b1d2c25784b114c2173c23188410966296442187a5150e2a241e98444951300cc1e08cd6950f12bc2588a61096629643a585cf08c606d43b1866b1f8d1e962578755149104de23781368eaf0dec2af84008eab01845ab83a316451d2e1a784e1096612bc2588a6114b221043aa8a490e960e1c1c287570146029c1fc8891081629a45438a890f4a137c29e802907d52a26257884109623d145304a87895e21042588a61069e0da47634757896612bc52c87570ec612c4530874b070a21041a784e1077e107426f47a5895e12c420e8a608eaf12bc2588a61108212cc52c834f09c21d5a3a5c4af108212cc52c84b114c20d3c270874b08021d5e20e8acc8e9712bc42084b314b212c453084e1036a3f743a584648eab12bc42084b314b212c4530834f09c23fec7908401036a3f743d2874b8cf2174c1fd8747877e137a39ac3fb07fa19e4233c1b508cd1c9e1fd83fd0ce6377a38dc487091219cc6f4460d82ba363a28ec4b1107a12cc52a84af14c220fc3398acd08423d0224ac60d0c22137a1d9c5570ec504de3308197033e196c09b437181461002030c06115da2b542f183a90ad61394547874d0ece1452030caed076601842728b25074a3fb45ac406187662bb427284b3095e0dc41f283dd089600bc0308b1b16722d441d283530e361c5c38e80b10e461d5c1da849700b63a2a030c4e509660ea47f68a8f162a2c7c3a3874b0e461cd43aa8061081e2b0c57e80b115150dc61d98aed09ca125428e837107521c9a24acad507b2148c1d98aed09ca138425984af07523fb45478b1f0e961cd43aa840d092a159c30c854886e3139425783e9093214741d48fed06e229247fd8b108a3b2c6c5448b39074a14721d9caed095e0ecc54383e307be0f545448b51167234cc39686a50eae125c2098165168610d45524a8796b20ece1d983a915da12cc2578a8f0e8e1d2c39187370e6a1d54209840f169602c45438a8d00620f5c1f08b3f16be018424b8b01151705846704a87895e34cc59f83d316be10d424b816515510ece1d484e115da12cc25783e307be0f5454787470e961c8c39b87350eaa104c2068567076634cc59e8b37092e10d40b28a9e876712cc2578a8b150e12541d986190a2e15227fec0ab00411c9e3938a8e8e53148c26f451d804a34cc3948358877715c43414061896612bc030851d07753fee25984af096229841bc8a589ff317dc5274ff784da39da7fac5571fe71a5c2ba4ff1897e142a7f7c74d0ecd2b0e257849689c30d9c2704a8f89622a3a270cac315da2b7c2708feb15aa3fb625885e306a61d242384d33896612bc699471b8966103c38d83529fd73fac1d283a316ad3fae59183a91635104e2be84af0962104a7f4c069004102f60328f4919d202f443d4fe780ce0082393c74d0e4d3f9603180690ec50dc625984b106e134ce02f83b4882b009c1aa8d33095e12c406584149fc703540104fe18b0208fa470c55711c238627efc40913b5399e2f78e670ec53f762eb84649fb7) (ReplayFast.packedGroup 6 0x21a61798868946b131c73548eb883e110a46fc8df11d60a8414e89d093cf173c7a743cd814e0f324d2cf5d1866138c61845ad8b4216b426f49899896179462746618d321982475c8d3053623aa4a6c29d13492526091846292771a544f348df9386237c15389ee92670d4c27d8b4c908700941ac483f83c200f41a580291fcd20f60c08f2a8f230e5426683d08f1f139c27d8e948f1b30542f18c188f0f161c1a74785989e307c13c8bbe879b0f343b1476b88da04543b584528eeb155c7ab47558b9e118a004c57f04c200223a5c4fb1cfd1ae6039852d0401001635c8004870f155c1c3840089371a6424d474783fa029c73347399ca224cc49d892a8e630ca41938e548e5308ec63f4725896e36d238dcdb104b11c260ab842309110afe15f82588d9700ac7f143238646044c36546f9835e0b4237bc6890292124c3b646c98c1634720ccc2e50331198e34c8aa2829b07f4035814c8cc317442fc465f819a3f8203fc02506b2377403f465b87d23ebc1f845eb841a2dc2247c48f1d71167e2738f728a3b0784112450f8ba20a5a122c2450525136e6df818889673e54619449f89f6143a247c32f192511f605f887a88cf07240e5886088430d4c6a78e76801313ec14285110ec2336c37881eb001208fa209cb21088109c60138bb283330a7c11d86010b32066437b827083331be43808198881b173c22f43658b66168c26f4137865a1584341403f84f2050a01ac035026e12cc2578a59107620e42588a55081a104c1bf8495070200fc20d842108720d94245842782b62a3a210c4b1096604dc52a8413095e296420d840d070220ec41c842102b6055c010802b0932110a210c4b1096604dc52a8413095e296420d8035107620e4206837f092a1264245441580523fa2209c4b3026e290c7f58137096600d441d8839096229542578a59007e10e420d8369084e37cc2eb81af1c1d103601a84b3026e20ec41c84b114aa12bc52c803f081a290c7f5843308722a3470f440d826e12cc01a883b107212c452a84af14b20eb41b2848e86e7173c147c6990bf108d6242862483d31acc05b419d892a0d3c24641978836122201ac03f09de2b9c01a856b15bd00d62098137096612bc52c803f09de13cc0cb83c507e20a3c1cb883b107212c452a8a5b081a1cc40f4819d011a08d46868429004200d41c08373158d08d633386730841067627784f31c8a0fc20cbc03f026e12cc2578a590b2e197c0cb865b0922128424f8947033a297c51882f71cd1067609b84b3095e29640ce849f14bd067609b84b3007e13bc279828f072e104c1ed8a7d128e08d452d84af14b211f424889890cbe06740cb865b05fe14cc3648b4b082a2c9211ac2351662222a209c03f09de13cc09b84b3095e29642cb865f033a065c32d83e707d61284248849f00ee251c52f83c905fe26221e4cde70c4d0a3e01f84f3098a04dc2598a431d3a14720cfc94f0816219a09bc19f026e12646f6419f895e04dc1e4819f051e29243948841108612c4530866b0cd200fc20988fd023e37e46938385070e10dc20f8f1f028606a40268763079a0082209c4af0962298433482a51db627f2147c4af09620184530419f826e12bc2588a61033e0184524419f879204dc2578467033e29b434a8693146a104c534419f88ce0f2426d87910e121e1437c81370cce12bc0cb819f0b3e28d41478f5a8b3f04dc257869b14d214cc4c744678792136c3c68775026e00fc2cb86630cbe12bc0cb819f0cb6119c7bd8a6888cf1a4c34d8a6d08ce28d226dc03f0b2e198432d85ed075217aa233c6670f0a1e1c3c886f90efe1c24312828f9c920b5c17b82df13be253450f8ccd1e4e08e414789fc882700fc2cb8661032e196c2b58412879304dc23383c90cd612bc421884114d61a5c7e28a6914921ca4205889101460f2c3a3876288cf12bc2588a608793119c01f858709ba136c09b866b0cd212bc2588a6107920de4524846319ca349c0d781a7036a27f447e87630782335c2d585a70b4636544ef8a6d14d62534155846f1dfd119e01f8587026e19ac33383bd08cd12b64a088f301ca275a233c3fb0e961d8a1e4c467080104de1e48499026d0f2609b83c9007e12bc217843915160de47f58a48826f0f2401f84af095a167c42188410e361c941bc838507ee292409b87470e5300fc2798fea8e4b0f2401f87250b0e2a2a392c3c90b3e12bc392871b1082210c5668401036a0efc5444725807e12bc279851d075a292238dc4af0b3e210442183c9007e1c9438d873507f6161c566471b8b3e12bc1e4803f0b2e19840cb819f0cb60de4524871b0b56168c78589df14d623f423782ab0f1d1c6e2cf8725095e21044218acd0e351c9601f84f309de0f9a38dc59f095e0f241bc8a49070a2104421803f0ec6028c448840b14d2108426f853d0f4d167e1e483bd08361c6a270c3bd1bd50f2627084b1107a20fc2578a61007e167c79683bd0e3610cc1f384ef159a37a41e4459f895e12c453083bd095e12c4530803f0e361c9c219837b1fd629121e4c49509be0f2424644e1896212bc24c8a60893b0ef41f3449b83a60cfa242c7a30e120cd2210c4ef0ae9104e19b859f0bd50f2e2af838508010d3e1a684ef0e5104de2c285870b0606dc23140618cd619a47e1403f80c21d5401f813709c22bb4258834f0826)))) (q (q (ReplayFast.packedGroup 6 0x1df2040c2dd01020b6434984ab1ba10b663fe8809101607bc0f082d903c631c463087eb18e60a1440d47eb8fd60b7404582dd0102078c2558ccb052520ce0a58d5e85b30b64405822f0ffa0b6c418481381461d8a16cc80b1066204c16d82d9108e12bc0a581cb1012024c19281e30fda39ac5ab87cf10061a3415683370e22068c08981150fde33b43fc48479016204c16c82db01021fac34982dd0ff635342de87ec9027204c41848339026202c73487bc902708c43f5480b83c607840408d49104d1fae16e80811c3a0cc23eacd450fa91f6641181470fc50b763fe82dd03c607840408d49101207bc41342dd85ba1ff2198c809042e08da16ec1e303c202046a4882703c20b741738be285bf10fc1f442dd85ba078c0f080811a920b7c16d880b1efa1f8a16fc1e117c50b7600e8013011e0b743f381e303c20b9c6308c71171601ec3de8edb0f720a1460342dd8026007404781e303c202046a48809042e0cbc16e8f990433151411b40818102209c19882df101207840f78be28103078c0f082cd02a2057410c808105cb1f643f3408183c607841668151010201dc17282190d120514198876d0fcd020604082df05ca086434481e303c20b3416785fd02a20574198801d0026023c3948f850e1a1dfc3f386290fb3124c42042e585ca20c2040c33105be132c26c81e101023e62198c21905be0b940f181e105ea0bfc7248b390fc5086616f82e503c60784419821905b60bcc4168b390fd5086616f880905ca20cc0f181e10fb207bc416815d059a31e40a88847028a20843f584af038a215c409829b04321c44198485783c6202416f87d903de09f42db882d18f22084172883310ae0a8c60347d985ca20cc0f181e118c231c46398285104234cc6a28857055a1f62415c8151a6620aa3adc5fd0bfe18047a1421990120c940f181e1053631fc6328c73051608640d1428d8e161b9438883250126072c3ad828d03451ca63448fab1afa1eca16fc2e503c61fcc403868905be383c3ed81c51afa1c4438686c70efe1ca43f6827b04fa038c2cb8df30ff605743f88601028e352c312816b092214c403b8dc88e530b943f9880705be383c3ed8d7d0e1a1dfc0f182651dba165c59e8df30fde1fec394815d0fe1383e77287f105ca201c16f87f303c6383c3f68edd0e522cf43f7472985361ca2772c1e303c22ce216fc7f303c6078416f82f7059a05443ed4edd89ba078c265825b1e710b7e16f87f29d1712c42e286d29a67078c59e4c7983c6078416782cd0ce23b92172c22f1012078c26584d903c23b6c42982e5046220747458d33102a15243f7853305d207bc63c42e583c60b9413d810b1d1708c442984cb003a13640f080130a92023c3fe8e8b1f310b96407823109ba078c265801d09b2078400982650b821a6424d8aa3067e06941668549011e0b947cc8c07053a1f3a76dc1e3052a0a4c3348ec7834e0cfa75cc7e100f61eea745c1e303c20bfc17488271a661f9a73fc1d31a7139ae0f18b5896af078c5ab480b901639ac3f882f90fc139ae17082e30fb5202e3f6880b05ce1f72172c2e50fda202c174881285cb39ac17282fb0fe139ae40382e1105939a616d87b49cc72f0c12f8c0287df0d741f74809901208ac42482291cc5399e3448fd49c2f1a4c70b4e638f86202428e8e55881220e216fc2df0fe10b7672a87db05ba1fc272ac2db05e61f82728c1cb146539263f9883305d2208a71dc1b50449389e16f8faa8a3b02b42b1851c813f173c04f4e1b894e042c7984e0f83c6042c13d4df38926189a1a5c6870a6618920aec15d069518b60f181e1061235222aec55d044918ae31686570c5534f60f7854f1a7a15ba666c6710cd20c0458882d0990b0b441668c838a560dda640cc83190a178c6404b1b94a225042498a4890970c2c0c6483b8b9a140a3e2c1c5038622021a5c1e303c2185416a406180c21e9a1a4c34910761f141a5884a8f8b20ec3e28ccd069120ee11987c506922c6c203883a869b1a5c2f9434b86960d342028f53107537a63488edc9bcf19cc32746a9863e05243544de58ba20a62362c0930d8a3f5a6efc303154537760e98db58d2a0c1419f4d9b860a08da6c7c6710c9d353e0e48a329a670c0c59c4d1d894e1122686c599183133f643f866715453336205884a99271a6c7cf47a9860e1ea263dc2310a91314e16682cf034a199c19f4ba99dd634e237bc2f70ded11d623a87498e920d525afc5af0bed2d66082827a96af16dc13e4b5381fe2d460e68189106f06bc0a14349869220da54fca9f067d2d2e2e885f482db07140a4816c8c4f17fc34486269693389c71d4b4380f61db259fc0bf1bc12cf62e88294967305441664b37894e1102599c3f3082d1be61218295052619c437c4b31888e191c2214b2d8302023a592c6710cce17d2591c4771cc52c8627e8f6e963f0ba40d0434986920d2c1d64b1b86960d345764b15894a0f9a588c1a5067d2c0662a8bff04c2304a57ec10b08912bde0d781a703191956610865518a52bb62ab83fa8c7f3a3c3cd80db19c504f609e82808c6b18fc31a868295cf275c23788d095bf0f643b14ad58b6a17da563c11d15870a64554c5010bb63992552c07107a12a3e28085cf1cc92a362ab8b5295133f6c61a4a7d893237ca28fc51f0a421a0a536cf491e0d29965d48e2518f5) (q (ReplayFast.packedGroup 6 0x19c40d782d51055052e3e0814b051a020416b880909ba078c265801d09b2134c0f080130e0a0a0c59e82950526215433881af05aa20ac40288330dce21141ad808e8e0b1f0404084cb003a13640098705053a0a9c40b87ef0f3220ac1818305011e15243e747998e0a0a743f7881d025a0adc12d80811012078c0f081ef0dce20b4757826104da2f1a382c7c10e0a1fdc40484dd03c6132c26c84d303c2207c402823b03de2f7a373c14b01020b5c40481ef0f9e346c29887990dcd1c163e387d3095f1f04404814b01260adc0408325042e08dc40188010fe21c1419d854f06060c1425787db100e070c0a486870bfe37bc7e387f88fa7052c4048217010208dc19d87df1bbe20a43e98057081620923efc809042e08dc04084cb003a1364009808f0f9e152418288268f9f078c0f087cf04c22dbc3eacbdf0416300a3e7c2b7105a1f3c3e8c20b18b51f3e15b81e3105e2e4a3e3c7c102960adc40482170102132c00e84d9002620ac3e882370f9e205418183050f8e023c2a48bac8fa3052c0f1826104da2ecc40d8b6f0fde1f1e4048217010201ec11b83030fbd1f060a580811012078c0f087c705520a7c15587d506761f3c3e8859904c209b45ef8bb303de206c41c87c116de01ec3ef47d18f8e0a7c15587cf056e202441681ef1072207414f82ab0fa2316402b8509103120e60f181e1052a351414986711e5e1f4a417c2b704be2f1440d8b80905b07845f847cf83c61fbc6a287ce8f8f1f1c3fe481b810200740098b2c8f8f0adc60c88090102085c11b875f03de0cec265801d09b2004c2cc87c1011e2dc45c58eb9060a15223e0c0811bbe0c44416475f83c22f820a5c08105ae202419281e303c21f1c2a787f70f921a2c40d87c1095e20bc3dc82950526170c33881af05aa1eec301814b0f6a1d7c6ce482f90361f043e387f70f921a2c404854f056e020416b8217053e171c6ff87bb046e0c1468687cc90371fdc3e4815d0f76078c41787b110360aac3dc8ced0f7e11b4608482f856e078c6a287b9053e08ec640481b847620240f181e10f620a7463781ef0f691fde15b85f68faf11b46c9472983861f9a15dc1cd1aea03fc41b42b781020aec39484d90a1a34cc14684dd0996007426c84d303c2004c15b805706ba0eb41bc87f7094e023c42487ff10361f5c14e8f348fef0a34040801f003a004c1f383f1077a023c0c08a948e530aec12d828d0d2e1e9c040864516c619c411888468e07020416b84dd0996136426987c30ffe08c44298831108e1a2473385fd1b3d0aee12d808109ba132c69285c10c8e18f440482170102007400982bb056e0d741f8808f062208da15bc2b710910aee3d3828c856f1f0c2058834851b20bc707884910721ca404087c3051a3424185880903960b5c26e84cb09b2134c3ff882703de1fdc6d786570d1a1b9c15d87031a660adc11d881a9a1320240e5832f04b6024c04084dd0996007426c84d3062e05741e884a71072101c3ff8853106a399c1ae871107d21acc03b80b68e530a3400e8013011e0cbc12d8081063a0c5400e84d902ba0f442a284a507d90a364078d0901020a34316831310721ff441388310f86072c04082d710121fdc0f786571b5e1b9c3818d9d028e1f9a146cd0901020a3418388530e5220e2450c80903de024c450870b0dca086c2a5808105ae1c3437085750a620842394c7c310621ff441381cb0d121fda146c7e710a61f0c684808105ae36ac0ae828d0e221ca4417cd0910610a360e1808105ae1b1c14687f3105e01ec2498d5c851b0a3403d86f7108136ae18c80809a13383c11888488fef020416b880903de342419a47058fe205743fd46a983de1c146d5455184620c52146c081063205744048093064a1fec3ed88070fee1fcc25785ff0292070c6be85510d121aa438581110da6170c14682990fdd389e118831c9c1f39543e14d198942054c68c4e098942021c1e283e8969f01045a74dfb892638226f9c1cf0116375e2538db79b22062a425c151109534660e78d188947074434a831102a633442518db69ba302ac0104515894a194a081cded0205144e71e83db0c1912ee28a84bb0a25372627f8fac9b8310942c480e08b5b129c0a9877d077a02341f44349869216b2365c3490d950d961a48364833b0d240ce44158692105224ac3490929109e1a4842689b70d2426d4dbf86923f426c8c3491b7d357e1a48fcc9aaf0d247e74d4d8692364215cc349057121c61a488709a970d246e04d4786923d3207ec34901f92b361a48acc9a270d24721409d86920272685c3491c6d03ee1a480fa81e70d2407946cd86921b324e2c3491389046e1a4811a82070d240814d078692375a680c3491a0114ee1a4853a99af0d246a3479386921e4a66ac3491a25334e1a48d0a98ff0d246834c7986923352639c34919a531c61a48cd691db0d2447640218692008226fc34909bd0d5e1ab89e28fab078c3ea881698cb0c3c403482183c6351240ac081102a2074182882098c32dac1058bcc904314cc4104be383923e2a5c5c1e11f0d2d5e2538d629673173c5b14adf8b6e09fa450c6891c4d215e0518ade908f37ec040438781560e1a15fc0db057d202e3048f04848b048412247eb89323cb21e6c55b079902a61a48217101202a225ec4bd08951df624c8d5685bb0cbc45042d98d12) (ReplayFast.packedGroup 6 0x12e459a8b651682113c1fa8ae10aea15ac52b41ad80ba001456d842d15a1017658e805d097212dc1cb8d17095d0176198866d096e19ec0ee805d0bea38c202ec331165201742f38b0480bb0cc402e81b90cda06b433d85f51e36050a0eec057066219b425b867b0972077452a88f908da17c452e41dd86622ca411d805d000a2b6c33684b503ba2bcc58981db1a2213dc38a8ae109ca178c427859d14d61de43bd86d10d420ec42588b170ad60f6459341dd800a2b6c1fa8b171d260f641458aff164e2a1425b805d06622ca411d81dd09d2146c1a1820b0bbe3af21a1c3430b3a1de43c086d10e9e0dbc23843318c362b12145c00507b62b6a02ec05d15750a1e00d8202847b0e8422a41838056015c523405d955e01745488183000a2b6c21c8ac5004e2b5c5708a930bd22d820c1caef04da2a4202ecad7047a15fc12d8ae10bd2038c02e800515b610c433d81b905322b4453f8ab7005e060c0698a4704aa04b473884cf158a34441d38aeb15923fbc4de4005800a0eec11ec43f0b6a2b12002c28b000a04b424884b7047a11041ae85fa847b0eec11e8abb0afe096c071805d000a04b474180d504ca20f4541423d95760a2c5708b0f047a00140968a93092212dc198828715ae15dc71883970a222b8411e87690ece1c7c3b783531cee2ca2198c28b000a04b457084b706ba38c41988a4e87772aec548800502622b5a002c5b515c22aec562861b15de104c1dd8a7f00ba05947fb826d000a1e0230dc35d037219b425b81ad0cf610fc2fc81430bf738c456b45b595c2139c56b83a706a62aec38c86a115c22abc5758ad689831c8c39b84c08b5b04c401386bb0e25169609889748aff09845774455889e11545ad8e4c8ab716dc2fa4539853a27b226ec02b021d12c65498a7a895f0e745894331873e0cc20f8c4e703e1115622785fa877715f42bf83bb15a1104e5778ae1092219fc33a866d07c6192c2ba8ae90c3615ac53a43bb9d062ada1bacce7004e1aea198c375165d0a363a28454851719b433d85f8850f104c225423d89ca2bba11dc57d0afe2c647418b028433038c22241d98cf219ac2af855b013217d20d1cf8917a5054e0a9877d06d216b20d0cccd16160a5c3338ec682bb15cc1dd414b8a7a150c26f41458a7e151c6af40998b6a169426f409786ba294203ec0a7015603ca009c14b01020b5c404815d028a1f343db830f0c5a0c4c3de87bb0f661ed40e2814700261c1c3888d591b39004e0a2814b0f6e05743e6862d0f76078c3a2807d002608f406687b919da208469987bf0f6211443e4407d828a05743e6814b0f6e1ed4404862d0f7607bc0f181e117bd004e0ec814502ba1f34040814b0f6e1ed418987b303c21ebc00e8013011e202431687bb03de068404c809716da01f435386f50db2068c0a581450f6e02040ae87cd061e1ed4404862d0f7607bc10b81e104322fba0d1c1e10a622f345c582850a7207aa0d0c14502961edc040815d0f9a0c4c3d9862d0f76051c18787b5066220240f787bd038a0c940f181e103421ee40d18c5d15f208ea0d1c809064a0784145828703450a2e0f08af1050a2bea0d0c14502961edc040815d0f9a0c4c3d9862d0f76051c18787b506621ef40e28809064a078c67682930f7e044425881a2828b052c407814b02ba2024049828d01020b5c00e801309ba0c3c3168313011e068414587db0fc207bc2578fab0e161b94380821b1b1a19743f28d9d028a35da257c08106261a343f485b10bed0a2e25784dd0c5a209c4048093028e0cc435987828343195c4048093064a078c0f081a10fb21f8c411807b03de0cc45408b891706068c14581110526205a32bc1cb03861f8a26ec15d10a50a1e143828b18bd0cc640481ef01020b5c376870705cb086c32e8d9c8477068c1448c6e834302043f68c650fe505763e1814b010208ec0ae830d101d0576118814b01020b940ae830103421a1c42441a18ffa212404082d71012153c29981a1104d057630c808110221fb418d87dd0d0e14cc0ae8dfb10190b9600e8013011e186414684cb09b2124417283bd18f60fb211dc61902960a3404083310476137418c815d05c9137604084dd060e203a26ec49101020b5c40487fd1062209c45081cb0d120cd46f6870b12e22102141c41b072508ee198828d0cae08ec2508ded06b617f4418828d01020b5c0e582831b4908ee418884103961a2404082d7066a1c2c380880909ba132c26c84d319de14c411d8307104e36343ff423b84761e9a32bc28d0fce020430c831902ba0b5c0f181e10dce195c2fe875b0bfe0b543fd814516851b9e0408619063212bc418872901020b5c0f181e10d1236945a18531028a0b5433387a6895f137426584d909a61ffa15bc5fd05a90a0e29887a68297096c0a5828304771a6c11d4283829608c40a5828d0f4e052c15b825b0a621514423867110a61c0c2cc85f1109908ee3338693108d052e0a582b701020cc419d84af1bbe0c4460c814b03c608ec40d8267976a099c5f9423b899613642a4814b0506078c5c587ef0fe208ec5f944af8102052c00e8013011e12bc18286e70fe23ae45b844af84b6020418d82b3099613642a4801d0026023c141814b171612bc3f746e78ebe20240f787fc85070a0c0a587c1101213740f184cb09b2134c0f08d33100a1d7c14a829303de))) (q (q (ReplayFast.packedGroup 6 0x26364c188bb08d6263257dc6730ca1261e7808996917f03d40838020913b22fc17b889c8203261c17b891081e30404078802095f30ea41ce8ca68aa715d42a9855506c929566c88a5493d3154c2aa80991ded1fb63dc83168ed707243b544af81021f4c4f48fa7039e3a8425781070fd92bce040818f032200ac6c84489884e1222578cb7b040e2faa577c2cb1b4d1206267815b090200840aa8d2095d306bc03a8c7895c30b9c48d4adb84860b3248cc2db05e6246256bc2d302aa1cdc167415b82b6056430b4ad1983e2de41038be8959f10e41d64ac982262f8a3eec44f0fb92b164708e19157700541ca45858b0a3f7426f4ab78f9a2dc2285c4e70a152ac60138b66955f0e8c6754a938bae140a460c12311812a4619481bc950f16bc7dd4a858d2615d43398f60904f0604413831c950719bc340857495030ea47c14a7f8cd22ac253dc3b101b2111a536c4cd0729297618c831d04860b52520c2751481209e139882694af3e645bf820717dd295637183188a1739842854a2f80e2109c1e843818702008250bcc7300420ec40a14399873212ca505c43b07d927e629581fe93ef3e5c5be49ed823e177239cc73905e60bfc1738a1093d327a451782e9141527a617a82db142d27664ba88f511b60a8c47349bd8b2209f24cec24b062d25d673d82a1055a27da4b8c19911b925364748ea914712516291876291ef01bc75a48c9853a280a420c2a5055627023d8c7b110820aac4a6484190822322461c01b03f9230620f846091430d742234893918e3dac4da48858d0a29d2309c4ed1e6e316a307c2d50c1e184a434c4b90a22111a432c243063121562ed8d4690330eec40c48538cfa06dc232484f81f20082120c2410e7f1cfc726483d8ce220f23fbc7f702991dce33e81b70ee62b4a424c64509de211628f854890830a7c46148298a5620a241ec52f1005112672e844890731854762483198523bb461c482f8bca2fc227cc4fb09f2319a416c4ef146a1522415c5470a7e200a26cc4b91c19132e26c84cb0a911fe600a87f88a77186c1c985d30a7520a616281fe904f0b5418c482587821d8a406ca1313ea20344eb4823800a0e4a40fc1cf03152076401834284cf099c60c481b8ba237a229cc9cf0a7223a2290c5211033183c26f47258e4a175c26f481793b223dc14e89f88f331e6451c481590f20a8c4404009997632546438cb9001231aa408ceef074a2a223f0c7e1147d1fc64f687f1147120360cc8a4e8257165406c841d0255093e12782d50c27184c26f48079736178c5ce48058c360e42401c5d90baa137a161c21710120cb40fa82c318e606f2400cae510c11236213848c8fff135412c47fd887217da3fdc52509bd1fe600d812a896312c40bd81730fb91fde16181bc8fe718dc32083428fe30a9447447ef85fe23ba22ec0891e510106020845c87b7147c2a4808907b50276476809d00e91fa63f487658eca32d42f38cae8ecb17942f48cb287370e6c3b247ed81ea02723f4cc91191a178c64540098bca139400447e780ce32140fe47e580ca023a3f0c9f3054a23ba3efc7e10fbd0f6e1ed85488fc706c40d4818c8fa71f8c3e989348fc70bd417989448fc30bd443447df90ca0bfc442451380ce14b4695851307a11f7609581bc8fb716ac14043db9abe0f6a3ecc63909711f4e17f8a2e8f9f139c74a47cd89ce2d3442147c984da309a3e3cb630bee13bc6af47c396fa17945c047c19b2206f23dfc0d30041030606080b903790f260a485ff07911ef601c8ef08f772dfc2718b7c8f73073c0a8818a8f6f06c40da80e08f6b31fc32544118b6e10423d9cc7319e91ec64f1899d11811ebe21984608f330a7c4f6478b8546278a3b4c76910d51e0618e8ed304fd1df657389e28917109c245477b9bf21b9a3bcc495090d1dde1368c4e8e071c0c72e47699612260a3a7c74f1a551d9e51582a313e91d7e63884608eb7149477e406d80e201b425b474f9c7a3a4239bc4b504a91ca62028a748e3f10144a3471b93ae276c20289e08e2b072c4334097812e1c1e52f840711311c1606581650046130435a80ea8e0735b46aa46f596ee30ec1058be68dcf3c4c4c146e382b2055401046d98bea172c12a445d88ba374a36ac32b023a06f20d0c24306020682368ca0f0a4a0faa35dc41b150d1a9e08f81428d0702a4112467f89ca336233dc0c3037919d60b881bc8bf700ac2fd466d8c160c14327465d80de06f20cac1c5054e065232bc1d102a20c0c0c446358b9e17e2316c6790a02204c1c84005800a2d3a30dc0051b910576002815c8bf7001475845f1800a29b228fc0050a3d16d60028634829b00140a6458f800a1c6a09bc005026d02f600280bc8b0b00147ec457f800a2b3a28dc0051e911446002858e897300142c244b7800a33a225ac0051b6112c60028e2a895f001444940d9800a0362238c0051a0d11560028db2889f00143714413800a1dda1edc00519a90eee0028d028763001436a436f800a1e2a1a1c0050d0506f600281bc866300142c78eac8517357c2fa423b97fa0a145ec41dd800a05c475841ad800a2d3c1c840058b6a001202ec58913d1001602e800515b60f7c0d68ad68373298c2028a54835b06b402e83310cfe19b433d84b915c215d42f885e306ba3dc20d6c1ad00ba001456d83d31d320cc433f866d096e) (ReplayFast.packedGroup 6 0x1d8a73acec103152e4e03e84008a172e4c2854e7182f605cc2274c3580223b622cfc59f186a13946184e6f88462d0a735cdd1080139a64f0840b10e9399e1948250904b00846e888249b8714046e14e6184922d0a27fc4ff1cc939566e8841507f910ae2208e49085500160bc80049c933da42254107820e31c40ba4da59b4a29da0c4c1b103520622453c46f08d2229a42fc46f08d2217a721cccf0326110a518c409146138f643088f90812240271dc54f0eb937460538dd09bcf19ac6f34d8f8cd2363a71bc385152505d60be8175037938ae0ba8107037a01d603a8c709c1f31fc32745918b2221fa706c11f08c62a4633486710cf21c921fbc3e907ee196a51dc94f10ce10244a34a038ce219e433e872492db2a4412a48b191620a74155896c850f14ac16582870b1d1d9e3b38a4e930f261c5018a3b05fe24da501c2f505e6254a3ccc79913c6273c15189c092f725ec4ca82a312d51e663cc829b0552280a55dc8031b091976035865c952f02340438c729073146c6f0460d90721ae430647ef8fde2a5c45147ef85e61fba4f5ce3b1bc926fe1e68aba82031f4c08048e7802e02bc58e47398e72187246dc9bf11b6239c14e89ea8aa708cc009855293d327a42ba4e0b8ec632940558392846b1a2411a45f58bea28ea4dec9bd117537e635c83e8952f0bd445749bd92f60a844b548cf937a362242ec85d119e2a5c4f148b1916622f414f88b09bdf39d4515492380f60b7616e892311460a9449c485d90ba28b2574c2950526200c0da852315d1374e0da8ae88fc30bfc17987e09b9306a46df818a8f9f1f3c6044db386fe14843924a399b9228e46d988e894730aac1538a3885ef0bdc1f54dc993c6273c15688d09b670aa44814a3f91de0aac51f400581ee05c400280209b63070c4304dab85ce28a2498c2ff05d224c26d2c49314d50bde17b8e909b3f129c1f34ceb982e33ac6034d9d9c62364e70987f09b1b169c2dc84de9293096472e89489b1309f473782809aef16ac20e84469acf06d43aa4d5d963a095265accb51821356634d87a69aa7074c34d833e9a9b29fc6c24d259e2e3fca68ac43508c134462ab82331fca3782414c33b10520d0a686c7f31a71342e5928fba83f307e41124c7d90060a621c6ce13071a0e3c280829898ef38645684bab8ac6342a020c29500820a4a5c6cb8d175631f41038cb0975708341058c76971b2e345d5820917412fa65f48c4c9a1702b41124d0994fe2c9a683c88700f62502681c4a70216112a505ca0b07d533f61a1861b0bb92fc640182948e931d2423947d197021f445f84cf588620fa2675c20917c133a629989088bd717ac60b4ce7840e2f8266ccb1d04b117ae2f58c0699ab29dc2368a66973f14cc3438dfa89c31264270484f821a213a403c807173d0dbe1ae8dc4817302e41b7414f8442053a5f4cbe90412307a65ecacd102532ee21b8ce49973124c44840a181421e5265acc1f04d6313a657cb1d04ad329e0698444994b2b341fd4c9187520e8c6184c8d87520e8c65e4b6d89aa2db262ecc5d0725322e7c883a3194931be6268c6f16f1321e52b8ebc990b32c42b58cae990300a43414c7b94ea22642048a5e94f729ec25e4c6f841a307a635cc430b022ff252bcf8514ad1dd63ba857498cf1b040994c658ad630c262ecd210c3530ee31c862f0da130a61bd83bf09bd24660d78918849f0554127417f83c636420bbc17f02ee06f2601c32b163a381241ec67910792fbe2628d5297d7095c2b2857e963b035c58e4be788b20eb25f1c4ef0a3e18bc2a44bcb9eaa1624548c0db01ae2a441294bc78932382a5d6c42f0cb52e9e4f08fdf10e92436156890c9727034c7ba4b8b8c8620b22c2cd670b092e26348828a820304044bc481d8d22193a368c32b1039058e5d381631795131e26684c709aa1b42285cf11097912fe25f850a97070a04432827e956300945584b77860e075a2cac6790ce61654566471f92821c7c4a74aff8d222bfa5b6c4c90a912d962048a1a96c30d3c1f44483959a100223fc48308fe0fa23ebc68d0fad2d6e4018b26811302243f94b4f977e008c5bc4919834e0622485c3a50f991f5e15687d6817b018c05e44db8102136a442c90b05da246222ec23308b91aee34588848c23184435d49e782423622336c6950cd9052e5a6814a8247048c4f34b4d8466004a5a1c0510d8b012402a8013004113b60e186c4884313b42104873909a21ca05ec01501792d061818cfc966b3c8c6854b2f99ae140a596cd151aa90bf6035806f096d0bde24c83f0857f09fc15f828085e32cb417e82f105ee247a17ec9cf05fa24da596c95314760bbc4f24b2985260a640f18802964f3c8c6a64a97854e23d2426cf5f109925c648188e512e224123f8ca970fe114e629c8b2711a20a6c46e4b2785420a9c4e048db937e0a6c15388da8beb24141508a0486930d242fa4b1d81b606f20efc01b02b2077a438c11f1bf219f42c242cd84920b32102c871040906664db89a3136a267c0cc89a6901b20345284b199b82383258bcc7108c5081603782049627110c06c8a94961f25e44c282a912c12c264c28979054625a24becf03117a24344be4b0591762654156897a8e4b1c941a1461d92ee1872581c6930ca1261e4c3897a8ef71b9c3bd86710e492bfe6af828b0c5e0d0a44ec89d116d)) (q (ReplayFast.packedGroup 6 0x15ac10645f38be615d42e585cd029532a61de83e91bd63a841af84948107014c11989151e2a3dc438f871b1ea2020a63bcc7718dd32261f58bc98d723e1a2dac5b507d12d265a48d7c953f1bb454f43498d22051429f834894c3014c12d826f04ca291c2538e40854308cc48a805304663c5415084d114c227d25d0cf331d3122c612d88b096d33bd445d4afb8cd62bea444c88900f6250a057c039015d252e235894a92ff06c4654493b870a24ea05cc0530171257e5218daf135524f652289f5022e284a295c20103fa14ac4bf4163927a2da40b1493d97922e840b28cac925728ac1798940914b3e8c7518a06910b190431b853f0e4909061208c88859333b409482c9037911b64a1893d08da2292171c88512560b8c4af458b88ae14042c585dc9a1f03ec0a14caf8cd619cc3264c9b989615ac62643938c360e4a517ca2f07d52b2e77982808c27184c6874a078102326a49ac2750c1d0b2603782c9159632ba2b2cb1d0ac9244649a891105de25e249ac2ed05f224d24e1c29b0552281a3c5c78b138534b62d384829a3f327c75145659aba159439b439987321bd24b7cb830639243e1368e6c85c725bc171890e94db07f40ff801514d9339e11486b897c719c43338be2925724ac4af4cc598e603cc0a14c559a2e3a742eb8d2694cf17a466249fd924e0a6c64c4927940a249c24989fc8fff0af43ff8efc89d3299c62b84e918b1299e27284e318b5298e5008a61880a27ea106c20d16f927de4fb8c568b372c6c6d2846914ce166c5304881949a298c2348a7288cf119c62a81c7110132a60da80e11ba107060e08db0994314041ca4931926236ac4ab4c5588ce23a2175c913132e0bac4b9441f8036107c58b4b6589ce0d4a518c881146228da39bce670e6d2d360b9810e9623018c0574ae19efe306a564c53f1b1917662ec8136957f12646f84a9f80ea3ed24f9c29d13e52a665b28a228c471a143114a278396358405b4a118686140c24a491b9236278a17ec2fd01e5263e6af85f88f6f08943db868284d7304c610826b18a925de03a84608e0b32b46558ba119521c145e4448189a612020eec1b303b924ee5018f1e924b38a4137424f803e093a0a9cb4d02a51fee50889768fbf021c6b947c3860634b23dfc55f1c6d1dee3448fd283f302940fc4529860a24ea111c52904451d960f187be8ddb07843fd466d8ef638b2095c1b502550f6e11983da895f0b5c257453b8cd214ea04ec04b01390d1e272834689db0c942764481899a12021e4c493079107760d281dc833b13bc0ce432d86ba38c20bec2a11591041e4cb898f0926244a054c35d0152041c196828104fa034c3368b6d1f461104681810d02fa0f7469f8e8d0fca378403183ad0dda2a7c75f8a271bcd1bb674683dd19422afc1ca417d820e0cb468180a9050209f4069866d044e0fa435c817d0eca379a054c32d04fa0a0408380d30882340c0868e5f0b261bb41f482370152075c69f883917ce04343f28d1f19411bb62c98237015201245a18073078a08946aa86731c261e4a374c56306af0df4412432d820e004c19683271e6239241ab8f2b03a21bb21abce491e621ba426e432d846e0cb408380131e6239241ab8f2b02f21bb60b8808708e10d5e08383e90882392479887c309ba041c6648ccb0dda064c13283571ad22e9a376ce1319ce1bb23e1ca3918211bb61ab82650b262cb457a46e983a204240248eb0820f12941ef87df050209f40698239020e089c1f283d915c201240288b43075a0dac3e181ed1b4e06845888a990dd22a7c71a8c7b14760bfc3f446e991263d6440080931a361ba437686b30f06254449288a89623307c6088d3b1312254417f8a768f87004c75a8a990f8638d44128cfb0cd62c4254ccebd13262a7c54c4eb595a2304469dcc4f189617944ca4ae19c361f7e02884a5094e1f7c4f18d3b0fd11f7e1378a4704c9041e5708237094a09f414083d907fe0cb41f283df00263e8c5b68f3d020e384c3f88c0716e2379c51d807b0fbd2b8611b84a507b20ffc1ef8fa316da3cf47098ba715c209ba3f0c52110fd0b763f082dc86fb0df47354de793262a6654c886a924b1bec3a184531dc62492513c0131bce369451387e89bcf004c6108a279bce0bfc1738c7b104a19cc1698a269bcf004c51d88250ce60b4c49782e912a536966d289508ecb0a040be8c7b147638d417f8765180d19b669c81a70d2a0c9c3368de71b1e0a642c74af195e2308203ac1af036a01d2715cde71e51355e412839482fb03e41e08b42820f05f407a8e131aae096471581f5020d3ac66c8818e92570be444282e1125534ee48f8d3b12c52a760078a9c94230bb417082fb14213ab608480f7004135ae3518f2a9a770bfc4f24ce780e62d0a650c3dd0d463e0254fcd6b06f206a454f482f9ba21d8a3e1c76516e2339c60347658f8620bc1038764905f20bc5f64c9f8a4a34ec6d34287850e0d0a570ceb304c9257e44289c715c2257a111c2230f291f2634182368cff179433f426f84de327c3e48bb6993f09ac1348bc484df301c60c826f1769280e3348a029937148416945e39942326c2f18c9e8e731ce43f44ea98fd2278a48dc91b055a227a0ddc1bb0d021d8a750c37b0abe0fea74cc76307fa157c1c94e958b26037c7414e699cd2275a749c7bd00b13a0e6e88e7b959a) (ReplayFast.packedGroup 6 0x10ec21c84a508c223040d7873904fe04f40f1809c843308cc02a81350bb6174c2eb8e9d03720b640298f15122a07242e78f711ea219f419b870f0d7e0db410c867b1a2a0afa10cc11108b60864099436d8e1a1dfc387878900aa08cc38f81350bae3a742e78f710ce2170c01680531e2a165c21985bd0bda1184716884d08de3ba409382f30916294458d8e2285b3073c04584a70216062c67887af057d06e602a805304663c5448a81c9026a175c74e85cf1ee2176c33885c306ce1c6c04184a71aa206e416c839f0b9e3dc42eb86690b8620d45288a030a7e0ee42cb87b4837308cc04580531e2a24540e48f711ea238b42378ee905da0ccc52189f514921c3c2a681131bfe1afc509813301c61ee2041c2330e3624547b880531e2a1c7c041846f037227d2177c46308c214041c841b98226065209ac36d00aa08bc150823300a63c5448a82ad1ee20a9c38d881b0e52101438f81b9022a143c1778d7d0e1e1afc09a80e3103616dc5c1450f86da015411782a10466014c78a8915055a3dc42e882a70e36206c202871f14a20a5411c82431692284a202c055046616d41198055080a20d41b680531e2a06e408a832f03920a9c15682a10e363dc4394881b14a2010c02589830ef61c3c35f813501c637ca202c05500a608cc78a822f122a072402a82330372014c78a846b0116073c1b68115065e0a9c15682a10e363dc4699881b05de143c3bd870f0e161c3435f87010efe04d40718d990466346417a8689080a288c53482291dc1101668c808b039e10142998a190c52010c02584911b6d143e773823313250db6119805500a63c540dc822f122a143c0e4846b1afe1afc3878d4f046601540298f15037208bc48a850f039211ac6bf86bf0e1e1af43a0811514b619641b6433386662932287c0bf00aa014c1198f15045e24540e481b9022a27fc38f81cf13b61c6c466870f0d7e1bec2cf813301c617dc25387b919e2168c70082570a1e24f24edc05304663c540e489db037127fe02a8053046608bc48a8f15039206e408a81950e36276e3948d7f0d7e1c3c466cd4f149906e60dc8a448e532a6c71846c180a608cc78a82a70b6b08bc48a42ef8e52297a0cac1c905de1b040ca459f919a35fa269c1cd1b6d0e2634b898e86eb16cc2fb41bb8abe1d8c05381b503520fec1c488131d42134c0dd802d0042337c02c41bb86ea167c2af8763014e0fec28088130376133426289db1c2216d42a449db82a60dd426984cd0f8d167e2af83fb07123a844098763014e134c2cf887b00521ea607d87b28b3f157c1fd83890ec6029c0d481b109a61b321bac55f0ec6029c0da81a907f60e244098ea106ea21ec0a184d301e50dd6750855f10260fec1c487630352029c1ba41538abe1d8c05381b503520fec1c488131d42134c0a9837510f6343c708437589a60dd41f541538abe0fec1ff81bb10261d8c0d48501099a13140a985491a1a08da0a9c4d30abe0fec750881307121d8c0d480a702a60dd601689da82a7131426684cf09a6157c1fd81bb1d42204c1c48501070a1d8c0d480a7036a31f42a2815d0ae608c42b384f713fe21ec708802907ca04b407d80210fc603140a98c5d0f520b042e0859f06ea3bbc4088b5515110dd63cc8bb518120dd460c49ff8abe0fec75083850ec606a40da80a70462131426684d318fa13dc4ff8d011c6127fe2b38d010fe2325464e890b1735276e680805893ab0a04078c0f11c0d06263f183e50311272e2778548938f34a478b852e873f30541cf8c0a92cb09fc09e8e5c91ff2abc60448c990ea101c4ed4827836206a40c547fb8a862cbc0a542e185c220ca398c7fb11fd19de5188c7b05ea379a1a6c8411191059e743807715060d341f18166869b2a0c1198965069a0ca419586770e6224947dc46779cb6259433b81b3064e209c13e4965887e01dc15a47fb94e20a944ff40eb804e03ac6918cf88c3b1fec30e89d512ca0b6c4e5461d8c32187417482f5138d399e02681cd01fe050c6e685f71a5206d47338eb116c61734029801318e607ec1b24eb1809a03fc0e681431b9a17dc69481b51cce3ac45a8865700a60b0c11b4eb180a6004c54b4e6782a23ecc7334eaf80a6004c2384e7583ea08da111c3fb04460ff2733cbcb05a90d3633e834d1d012d360d781b30fed03460688b4c83ab1a540ea833e88ab020437184549c8f3c5c57f4ca18ad630522c6c1e3037a1b8c2c68e1319420a622c6ccd91cba133c2c684630729360e13789e29a7b09ec21f827c9a5f1b8c6974771821609fa2b7c0350a661a2c2a782e90c0215bc2f08d3c8c4b38a40fa82430cf219cc6c1456f8c021a2c72387710f2e15bc2f28624937726ec40141f989be27140fc47f98ff219725a5c6991695397e74e883095232a4422f4e37835206d40a148278a8a209a714c01b001e07d43414dd39ba620f414c45ad84be03242d64deb807a0eac02c4d6b8bd2293a5c9c01300562e4c61a8e6a817302e46b54aa78ba22a9a077c05301de1a8a6e5c18101723aba33dc0bb0cf536c6392839294a71a4c2ba438194a6107c1c04daf8c163b5a6d5ce750321066e4e2823682df0d746e540b3833602cc0b74d738056050a0afc30102bd1ce618c8d890e711e363c685e90bce31626b0cb1b1825357e7248b429abb0bc43f44d3b8322058c4894cad9f26))))) (q (q (q (ReplayFast.packedGroup 6 0x1c960d587f28e3f06ac39246ff83562bfa376c1ab0fed1b260d587dc8cdb06ac33646c18356285a35ec1ab10d11a060d5882289b306ac26c44b1835612c233ec1ab100903060d580c08bf706ac2fd433183560cc20d6c1ab0359186e0d5861a82bb06ac0ae45f1835617c228fc1ab0a3d05360d5814c8b1f06ac2c7457f835615fa28dc1ab0a3514460d58510897306ac25c467583561bfa25bc1ab096d12d60d584b481b306ac06c4471835611c2227c1ab089d19be0d58cd2876306ac1d8434383560d0a0dec1ab0379104e0d58233002633fc2098d8c8cb306ac5f5801b11cd192673383168c1b029c75645ed8ce220622ebc2211a3d174e2d485bb09bd16d60d5865d142d167e0d581cd0f8116360d5804d142d16166148e7a8abf0fe41f5453b926a0c62111ce330d72088a216c93b1d31028605089ca86570a9c4bc4329922225844e682f312390c9e0198a4684bb09741348bb2856b0c9471d41b78f1a262460841b3808a013437141ab864e06cc29d82b5036e19bc0d5867d0bf210b42318ad3028638c2193c55f036706cc72582b5036e0ca40d5832b064e050c21f810501fe2c1c2c289e28367392c29d82b5036e0ca40d9832b0cfa0c9c56987731c623ccc2318949086610d413f838d0efa02fc40f8585862a24922afc43b056914ee1ae82b4891701140268020856b2b7455c8aad09f62b0429d805309160ad229dcaad09f62b041958327056a009448583a50ace143c74085df00aa2762287c4e71bb512be57583a71341122e7408567121508265e18209176110162028c3288c30d746a1445b9ba20ff220fca03162d10362738932880b2f941048c1a87b712941be42058bde08121dcc20712250a5e5548296843b153c10e439f89be31fc28f865083f309d474740cf8c8a033a00ec01d03f10e460d88b4c83bb208455d41958022107a00cc0190329059e0d881dc817b059c05e438d805a37aa1bec3050d910b360aa82cc80b708cc02d436d805e023c199c17902ce19d205cc16701710b661948db285932b3470542bf8cfa14ea15bc0291ca90016017800484830ca456b4205864e20a20ecc8530b090656006837c82db078c74a412b82ce20e206ec7ef113902862778c3a811303fc353405b845e016c751816d03c21494029805501ba17dc0ca8e311406012c20f88ed00e6021472b80890086192431b88f70142030c114867b07d20b2477e812b00fe044a0cac5250bee014c0f082291b4e3bf41848bf11e9505b602d8ea3094a016c06e8e2b04521ae40ca405b81ba17dc2a384c509e2149402d88f7045e0b5c02a80a11cae014c0218dcf010a01cc1f480c30cf608a40888da71dfa0acc0ec87f9089a044c6e38fb70c1a05b4102825b1d3620420b6c49113b230444a684a7088e3374199894101c61c3c38886bf0d8e04cc0b688f0840b17dc10282198fe23042102c3a9074632dc1208cbe83b301547098e990225016e11780dd03b202fc02584f10a4a0784114820500b629844b141d989e20374681854701ba261c278805515aa1fa405f82291916016c4c241b99f963e320cac8130225037639084ef0a4a07842a08e571d4618bc31c80cf0dda186c2418112819f395c3ec85890442327a03fc4f107aa32f2037cae1074a04d202dc22f0086044c051805500a6033c70c86b91b8e3a64409862d0cd6016c70988ff0bf21fc202dc0cf1b4e386403781130d72204c33982d10cd601546e380430c5a028c74c801b00b6003c117808101ba01fc094824d095e151c741407f80aa014c05885f913b230545b88c111812139c03f82f312990376040805500a6384c60388db03b22762067c22f0086020408980a300aa014c5708135074a012c067882511da19e433586730d02157c1e087df1b8e0e4c03a81b911e62b0c603897511b63adc1ed40cf8096030c040805500a6300c0ca81b91a962bcc06e84ab019e12ba0dcc0810fa634bc4964195957a301c1d88b1d04f6236a09dc71716c904d65be8bed040e308a089c055013b04d40ca813b024e02fc089809d010608cc025822f04520a840dc8219125220d42fb809f081a13bc7d18b6d0f0e2a7a10cc391013e3e8a0dccc8911fe260a0cac11300aa0c9c1508ab8827702fc04e8083026a08cc02a867b0086012c7da8f3b0722133404f8fa3145d044e09a809d00aa04a41c68fb4813b04d402a809d071a368204ec05504663dc40298f150086012c1178229122a3d44150831f03920cdc387870b0d7e1bec04e813b0226298c4fa409d8dca08cc7b880531e2a00d4716884d1dd211bc4d5895f0a9e27d40f781ed0b8e3b8c50986d304721b8c15b4083818602fc04e8135046601540298f15043206e438d80830222049c11786c1122a06540e4871f094e2bcc67882d701c6319a041c055046604d404e821903721c6c23286c1045e00f479d802d08c610cc21a85f71be6020a10cc129071a11920dcc055046604d40168a9b1ee2014c78a81b9022206bc093822f045224541508f5103920cdc38787110d7e04ec099884d08de038c53e8a49148626ac6f98b0d02921c7a0dcc055046604d454d8f710176030c04e8465007a00b42318433086a09fc583858c813b015409a85db013a08bc150409d845e02720afc30d02bd027602a81350bae3a7411985cf1ee2174c2ed81b905b208641f0842d07a6) (q (ReplayFast.packedGroup 6 0x229c703803906d9134e1198013104911ae007801500da016220dc1410b690fde42f886308d6223a1e7c4b703ae17ea1e3c23300260c5c2f68dd88787219c65c889887773a9c014887b1d761cf422743999b2217c2198c8c913ad0bb6764887a859f17bc2bf801b05da1dea129c5eb19d6092e0338e108337182c18282cf04420d0a073cc6f1a75030632382750c8a030402a819b1c863d9c1258305057a16e407380050c7a18cc2c4825310120144341425380aa078c11b80511686060c6e98cd71c2620641e78a948183191c3228633150e162413a80c11d4a3b0432386450662390a060c5b904a616ec148858904ea3b0432280c1066319ec0cd40c184a6162413a85bb05223b0433d82530b7619140f1864704ea3d9c15e883d04960c1431e86330522030407381e30da22b0c1988399125225f40268045078e0082198c3311f063e1c6b589f686632c3c3738c1084a716e43228253033609d4323858903c6335c4e28d9b1ecd094e2c481e3022616e456640c184ea33942c480df1dd618f43198da10c36176c2dd81e30c8a04a476086470b72106c689843308262b3433e8015046e03041fb419b8c7a066c31982750776162412985bb09e6078c19883c30da20f461df8ca487870eac554433184ea066c31e8331000a0f0c11383148787196419c83148777162413a819b04ae094c33c80d705310dbe45688a30552227a198c275033600142a8419b89e616240f18331033616ec2c482751d82191c1dd80df19c6092c06b801700360c1427980e70b5e078c1f6836f0786370c2ee84cd119a0f421e1ca03077e0bba0cdc589060a13cc0f1819a8777162427980e70c8e18f40f183ed0776335c43b43bb8b120c1427981e303360c1415e83690f910cc666b8a5284ef176400e40e784ea18f431980050b12039c18286a304aa09dc11b85d9066213cc00e8f468663039c182858904ea0014351825504ee0af411b863d0c66176432381e30b723634689801d0b7614bc6f085db07862a5213bc0e70c7a078c53f85bb077615546c640e78b1209d400286a304ad00160028313061609dc3cd80e706620f5c5984331800a0c2c0738d2b0b120c4c12b801b04ee191c31f83111b5606a4198822514a608da198c58903c60fc429384f31599039e2c4800506260c2c129825702420a64002830b0b120c4c12b801b04a60484073817705da078c2dc883c85db087c0fe40e7800a1624189830b04ae004400b82770c8e078c26983ef186900162dc80050d2612a46d782ed01ce394a176c4a9000a1a4c6d7827715ee36e414c4005895236e42e480050322333c13b81091b7a38fc73a8764800b08dc00283d707fe1182002c3e7046e021c57d858903c60bb46de8daf043e283c0028e910a2639bc6a140059bda38cc1e58d55000a110a176c2771a561f8c112408b8c8618e4317864509de0b7c1a1815d01160644176858904ee20243e18d31046d0bb632286430116064421b82ed0c8a190c72080811a950bb6317863905be0d0c32284ef02ba175c321808b03220bb42d78ccb08c623c456888c085db1914317863905be057402a82ed154608da176c62f0c720b7c1a186450102344a045c62f0c720b7c1a1815d0c8a02040458e1d1a2608da16fc2df0c8619141768cc90a8a160c33c80810c5e1d4c3db83d508020cc23dbc6450c860bb40c8843f0c860bb41f442df8c86191417681911222160c33c80810c5e073c0c7853f0ea60dc455282de85db022c176843f07ba15142c186790c8a0204317875307f60cc61d68d4285db191432187e3122215142c18679010213bc31c853f1056022c0468a0309be0cc4176884b0fe62acc3db833f046d0bb633c85450c8619143f1808b0102160c41583dd0c5e1d4c20181cd03a216bc2de88cb174e379c48a82ed146124563228c06866335541988df703a22acc2b049118c8a190c6bd8cd1086e0f740c848f181fe38c2473c2330026335a466c3711051202610b8809138917be11085ee856b2bdc3f1859e806b00d415a47ad806a1eb2276c03509d90c8e01a83228d9f00d43674665806a19923aec0350eb91b4e01a86d28b7718f431983428b5316a42dd8acc8a6b182c29a48c190d6260c2058992914f00ec703489d8a8a350a442cb431cc921de1ea857490d3199c3498dd890a708cc00988498a7a1f1a422c2f5167506060c0808100091ea607980588ea713bc31c853f0c36137a199c03b00720cca24bca031c3d08163a98496829b07fc102814d099a135408e89ec809f013c02387a8907305146f448359eee33fa0c6c15106060632414ce33046d167e0298013009a01142cf43c983860f22411c11f039a35cc2cf482180da1b2a11ecb91173a2e645cb823d1709206e453846c90331b4439b4811924621da105cb6704162ec22b0c2370ac20892402c94b11591fe617c80e5176d1fde0dd8e6515d90e7e5e08027186106ae0d5839e8fe706ac66c47ef83563aba3efc1ab14f51f760d58e4680db06ac03647d9835639c23e9c1ab1b9519760d5865c8f8306ac6d8467b835619ea3dcc1ab15211ed60d58884872706ac1c945658356159217ec1ab05f91e260d58a10850f06ac1434005835600120bac1ab02e91e1e0d58e0c8eff06ac67e477b83562c723b9c1ab10891d060d58be282ef06ac0bb473983562122394c1ab1625) (ReplayFast.packedGroup 6 0x3aec22740b5846e08940d886590a7502760518e3f0096384c59383c11d31021634484850c4d020e042809d016a020c6928460813b0d7408f8085013a10fc3f4843b086a02d401680f30226381a08fc02d016a027421f843508761fa40798081002a00f4021875f03220db408f41918216278c4788cb4823f0214040802d013a10d401e80150ebe010c05a843f08761fa4079811f013a10fc3f480b518de2dcc2368889041a0fda08fc86d130a101c4c540f38ca6020409f810501fe011403680f305fa02f44f1848914ae09ac48989910926266a04ec085005a047c1d5803d080602742198c5500b1047e0428403087210cc27980b5005a0d740c8811f013a09240168059098e29fc118832d1c7e0862124c09d005a02d4042840309e610cc21c8191008a0ad4124411f805a02d4042840309e610cc21c835d023e0646040875f002a064208fc35d080610e42198085016a0fb460f874f023d09260168085016a02041eb8489098e3ddc5818ce10ed22fa42cd86548323020449082ef08be1ee40d386711b7228d42fd827a813b0274042c35d010903861fd845b01a61652042c08101c209240c88367005a0f5c1f08acd0f7a02142228425083a374474c408587ae1ef433c802d086a165404280d309fe0ada0c8c0e1010200b41eb87bd10260642124c0e1005a020421f843309e60f5c3de83fd0376399404286790c5a06463b186cf00b102166938b17010a0bb2070c36701c1039e13782811cd103862be83d3016a161c21f80e70b1a161c21f8081005a15f41e08c7319ee01140108053077e10cc20f83d3077a02d45ad85c91c6e03846e0848309be14040c886e716c623020c8c19114ae17ac6958ad904921e6473485af13fa30822c6c081005a15f41e083bf0b0e10cc20f843f07a602d42c680e7131a339c52b458d810200b42be83c1077e161c219841f00b20e3401c84830b460cb460f45878afa0204201806d0b0e08cc2ab838d172501b6022806c8b0f0204016857d07820efc2018435083e02d42fb87e90b0e295c11186b9007a08a43d44587930a26647898c848afb02d450583ed0872100a15cc6cf05721d8c74c8f33159902d62be808106ba02d41ef84f11e5238ac2d38acd098d15f6040835d016a0f542be8403098e1ef4409876300fa381a2bec35d07aa00b421f84c70f7a204c3b18e3700b1131e0898d42843f2e8465e40b5843e02041ae853d0f8e0f7c1f181910a8a08cc1ea84f10ae615c42018433097213640a5825b03761c143b4809716e608c459d80b5068f31541c640b58a7a1514119853101021ee43fd8af9110e19c405a807b090e24fc2cd8cee843f308c21f87e9010214f43e384350ace2d1c6598cab18d232d42be84fb068d05e60408d3f00ce05c40bc876500421f9c10f83b087fb32941fe85870b1225fa201c2810805119637f854888071fa42fb8d82871f3c5c41d420d80f62dca08fca570dcd03ee5db8c0704be2fd2037cc23041a315a035c04500d6074c029808101f604fc037812a81f701ac6a981d3067e19ac02980811c6e100c2c6406f810e03ea035c46503a60204035802b001e003471b858c80d701ac022806e80d72d4c035406f83a6354c029808100de047c66283cd1a85047e6a98e7f1c72074c19f866b1aa6014c0408a571a8615043b183c10d8101be0e9808100de20c42638541044e16d435c811f1d320e3a232cd5300a62302201cfe51a8501ae0358795183d01ae3ca81d3067e19a424d84031a4e047c2328143158e03540358e5d086e099413e8ea888071e540e9833f0cd2354c24d8e7f00a61b9c6c28403020a38dc2e48eab16b21f6c2df87f3114a094c52785e91845100e0e9833f0cd2020424d8d011b0a006c1138e7f101a01ac34084028f2b39fc3ca898290971b9c08286a68f2b250417f8a5080d7074c19f86670102050c0d984b708e201ac169440383a60cfc33586671aa6014c0d781b505a61ae42018d428d03212c0e9833f0cce19a46c28795035e04641688e970d011e5611381d3067e199c04081430366399425b82d3099a1e52425c1d3067e199c33480811a4e047c23281b3158e36a2375c08116a200a43d946cf80fa38da10dc6cf0dd6086a41ec7631ace0b22414c6450a8e004c4148d39035234b231ec62f0c7901b603680f2906f074c2c18e37179520be2ca882e9037014c009807d0765206600d8e2904ad201602987f082f71f1449b417382e605ec0de47ed8fda0642105c20b178511b640d880508d91646128859104a91f8e1398eb28f931d0431c84b90ea51ede13782811aba278a39fcfa316da2d82377cc09156e305233ec83d05291586042806700c6158233dc6a319c21a0a0b6c16d0889199639f865e8cb306c46e4463f8dde199231ec639068518ee15e8266831b07440c646318c920c722fdc4d5035e06d463887f303f60b4a2f7cced072a140414a45ed853622ca16fcb5f05bd17662d78d0a8baf004c4158b2686e30dc408942df8956175c2ec83131f620b7c71f8b35010e3db216fcdb905be363a2edc6310c760d0a2ecce1d1471175e70e88cb0b7a3de2172c14703de0b922e4c1a5106d16e601587d3017e130c75d8063096d160e0e98dcc8ab719ac33c855a8aa31104288842a86570cac45c4513811a021c2894527951e2d8a289c50107160654010436d9d4e))) (q (q (ReplayFast.packedGroup 6 0x1cec39583b507ea30f41d58346827731041f983b50e5a1a9430f40d584ca096c2a28e2701aa08cc13380ff071903561328267086a08cc17285450a7a004c27880d501fe0d743dc87e881ab096c71340cb8ae615c412d854509b1016e6008bf30fde032c29f854702762fdc1ea805b002605940cd8b89180a035426785e50c8218dc71a861b1949016e09d8bf707c62dbc06583d50a8e1fbc5f9805300b60b7c5ef82070c8a05a41dc8bf4840f015460285e503e208bc7b88aa7054107c6409867908ba3bdc14a8654833704ec5fb83e316de032c1ea85470a7e1fbc5f980130692059460280d50bca38d44ca83ff046e0c4446c416582762fdc1f18b6f01960f543f7808b0c8a05a45fa89131476081c1ff8c9f17bd04ee5f9819b02760e5c0b284f703e105960658165027601540098ac88277032c29f8bf3074a05943228bf50276066e2f48bfc82771914045862f0b5e250c4c282e705f20bcc50a89e3145a3a24666819a81ab0204602827d04ca2e2473640cb81aa032c3f784cb1f4604ec138816517ed09c65f98c050bca13c41ef83d5086a1de45ff8bf917f62ff42fb84770752292a0b2cc0517e60e94272816506a504ee065813a81ab03541ae8bf681ab032c6028bf3072e139406a8b6f004a0d640b2c7190d4219fc5e740d586a201541cb8c0509ca2fcc2f283dd07ca2fe45ff8b650e2e1c74391876f027603545fd8b45164609944e98bde81ab0f745fc805517e630142f287ef01aa17dc1d6883f1c6a2ccc5ef413b980a2fcc5d9827f0bee243a065c7ef17e613bc0658b6f07c60f741f28ea317ee2fe45ff8bdf074a04ec5918bfb086e2ecc138816482770e94391813a8197032c5d9843d08ea032c74f8bb288eb13bc3f785230a91032e0658bf7074a008c5f9816597fa17a4098847481970f7c1ea816517fe2fe4065843317f505a6321864517fe05a45fa47ef8466004c2a1853d17e62fc411887c717fa0ea43b380570fe105961f183df16de05945ff47ed84622cea08cc057005a014c00985f71e2e10fc0a1803b023220946a147eb80a60dc408987f110260f045548b348fd338c4608413d84fe04f446187fe8fcf335448247e38fda0c723f0cc6117b905e605f817885970d7458d42c585960b1413e442d971a34ea15cc97f1cf507ee15c86cf1baa1d1c0fd842c843f028c10f47db8bd617a403747d99c4a37e23eace63182d1f2600985a90f9220a23dac28104fe0c0472e45b5808a04fc0a0802b00a608dc6a18053002602b42da8baa8f5314943e38ea28647052419143f78fc638dc4b6436f92360dbc15583f68f171e2c47c47a59c6a38f41528a0113f6102443c479597d20ddc637478f97d2393c637478b9152239448288c70d5222ea3b2c3ed08720faa3afc209176d068e71a8ba7147638f407282ab176904d609a81a30f1e306a306c94d14a233bc52440ab8156183441347518dc60b4a287c4fb0a1d1d3e01e83928bf712646794197832e0a0a29ace1d0b5e1a442fd8d43095614d47de45fb895215142fd473d894e062c6bc8f248e4f00b4749470985563042382cb9f14d51bfe34c898e86870cf41a1424b817e092a37ec1930f36384c59642af84be0a140f586fd055d12761ae849c8983129c3e14205986a3a9c00980591a8e374401e87a48197032c23b84c104091ba6430840b12011b9e0a386010f59137661a8e070fb21372360c2850cc91a065068adb05e119660408e0e8cab014c11788ca8b0b0c1c37c43678b0a120a044c1cd01110d6e19c823684cf099c1b3835a8c77241c67488bc8c5b0524276447b9afa1d4423d449d89321272313c0df04f5112613a84488733004c1cc45fb8b5e20d22f9c4cd137d175675e83811c59154e34b88530aa62ad2172cef705c917360c98eb31a39168e1e987d104c21f522cdce031b09100e20182988b1b0f041f545878466004c34b885313d115fe71f8b3483371a540cd44d38aae134a242c5cd0bf10e46007848484332ac410c41a581822902002c08b000906560d28390803f007c0ca4019802e00620b3c02f02cd005611980148afb139c5aa42bf8ce20afa2acc081137503c600980f087130dd41c4453b872e397a059c1c3016514762a387b489ff02043f044e186ea263a17ec1e105f9132628e86e8898b090c14944c38c7609ba257c31d06320b0413f449586760c447cf8ddf0afe095c2b884c91e510d9e130826d17650d6e5e28c0504be099a141c3c31636102c64b41978026350c1de8727092a13141b383e9032e19cc1ad84871d1a0a0a0cbc3bd13e225740d88196892b0ef438487eb159a3a0c2708369092a3e8c1f344939942305a1e9cb7107a62e02081c4a50205122656681bb1079121600d80670d0511b623083e68667243448482a911ad05c61368bc281df021c3d981cd02e203bc3f741798052092c4e9833302f1117e67585e717d1107e27384ae883b149474481fe880f3b3448688d30552241a201cd450baa2bd21fec3fd13de274414f8a3c87fb270c3c543f7915a0a9c49c43d384c22dba177c79107590516348814506850bb609f88a680e3374401080710ec50b9634b85f284930bc418e808284332dd40118bb8841b1b9438082e483230c045bb411f8986004c70880290f660eea038c071037903ce2e88b26802b15642ab8efa801b0054006873d017e) (ReplayFast.packedGroup 6 0x261a020c02100810386122899d1c09010601e8a8d01f608cc009822b0082056c07084f107c60f541c6802d03f60d1a07dc23300260afc39240e18082056c7098b390ae62a34118803d0466004c2a1853d0f821e1c43d80e109b204e43f888fe808315cc118803d0ace0e4c68b8e650c6e34a43fb84f707aa0f741ec83bd1a420b0402080fb057605a40ae8c991b4a0a8c493415d985e2dec4858c5082b7115c2a284590466056c1f183df086a0e3421982bb19ee12bc0ae415b88ae056c118838b070a08cc0ae819b10f63a9c070847f1759066e22b815d0a8a056c118838b070a1164119801303361b2c05e81ad904233d20cdc5fd08b20b5c00985311c6e050c41181bf095e165c0b6cb3b046a04ea0b4c8ff1ac1056e54685730a22052a09cc6670ce612e40a584f70ace1bbc01085b713b1038607080210a8a08cc0098139063212bc0eb82c71d4e11c209cc23300423a9c010813902d2129c33986670cb6056c2a841698a8a008409c8615094211fc57e831682b7129c1198013070e3ab4225413984660eea070c021046630d2010c545072e0d74115823100ae04e427b853706fe15cc30d8d290042056c28084cf01c2150c3f88295048a069413984bc82b708cc2b38c11112620043f38ebd116a024c3448a2700f21f3c60a40218a6e04e402885730c3634a42fe837f0706015c07082310456151429880210902056c253827b15de05a20adc53d0ae604e429b861b0a8a133c010822b0462015c070837f1a52014424c8617070612042fe8531021610f41628168804308cc009854506ba08ac118805701c204e429b837b0ae6186c1c1837f1a52014401087d90bfa133c29e85310216213c0ad816982d2261c603416982d2307c34087f082d308cc233889310021f9c75e88b501261a2417a82351b02179c46c402184f6110c6aa80df0c2a00847048a0d180e307c5db81310f1504e61ae83ad0a8a0124118805701c215cc2b8853d0a8608cc00984df097212d413e805114aa08ac09c831905b2148456282d4827315cc2b8853d0a8608cc00984df096a015c07084b90ee1038629e85430466004c1c485730ae2151426c835d046208ac02880e1027205a440186d1164e2bbc37e8b37153a1eda0b4c5430a8a14f41ae85710ae608c411980130712136407081390326232c6038b3705e104e625a823300260c7418b82c10da21732070c35d00a2012429e85430466004c1c485730ae21514118822b17e2232c09c84df01c20c740b483c681c311540704139827214f42a1823300260e241188bf1119615cc2b885450456140c338816d083a0904070416d8ae204e4281867106ba08c41158545063a37640b4c4a70fb104e629e85430466004c1c4823117e2232c1ae83970ace04e427b8c090afa305209cc051009214f42a18233002615cc2b88545046208ac26f80e108aa0b6456283c681c30c5c30e8c06812f1ba4479403380660d741b483d507be227400984f1012e329441483fb08b63cfc2128ca6812f00cc1ae8369113a0f541ff83e3002613c41c687bd03f500ce1ea84f11e520d747d18d4312ba0da45b680131d06048c1ef8097032e230475183e300662bc421f80ab834a02d204bc3e307aa004c2788f2907be11840558762806713c41ea8b6d07be025c019836902da1182019c0130066034c7418460812f0d7407080cd01960f5404b8e690662206c393409789e203341ea843501c2004c21d803301c634f407c810b020a20bc16b83d50a62118444e82e5012e3854118868508ce2cec18c83351ada1c3c67986bf19de0b2c73982ad0271038606584f1046601541ea80e108ba204c26340e180a608cc38d88130cf23bdc14a877d0caa3042066c0e102c609fc06584f10a7e03344f1880f171103360b480e106ba03342ef80cb02c609fc2a2822f00a62b9c0cd8509080e30420cdc85d182105a607083d5019a0d742a2816304fe032c278871b03e23052066c0e106ba151406640e186ba03840b2c3d50466058c13f80cb06622bb41d98e37071903861ea816304fe032c27884cb16da0d74070835d019b058c13f80cc82c70d7405a413b8e0e294205ac0b50c8a0f5403f85730ae212e416b8233002610e41f1859709e214c429e814b0f8e06ec21983471526140c5f88671090e03ec15d8231012e33cc59d85ff046a071438a40fb8fd208c43f840b580fe08cc009827b0ae215cc2a2884909b101fe03f80cb016a3e6c73440b589e23a8c219807f002610e41f180fb1f463ca44168d3d016a34f4278801307aa2db41b482b91f463a8c1f1833b06721dcc09d81ad12ee2ba42ee413b802606bc2e48293071a25dc2ee40fb80fe16dc066c0cb1cd101fe06580cd1f3616ac265807f098d033621c805307c60334322808b0b5e07543be8c1102c60dba066c4f107aa03340408b6d01c332f438d40cd88720f8c09d40cb84b6038413380cd01f619141f18439019604ee11787e28197004c070826704b6032c06680fb0c8a0d7421983d509e21ab45b684891a85038621f835d0bee099412d84350066032c27883e307aa131c0708053102616540f8884d182103863de83ff002613740fd80e081ab03ec066c25d176a098c5f940cb8466004c0668849019503361198267087610d458083d507c60f4c06a805b04c2311c6208581019a11dc02f813b0832)) (q (ReplayFast.packedGroup 6 0x2be32e80af0dd903ee13a80fa81d303a400a805d04622a6c11984110a6a1922074c231003e023c3cc8015046209e40108153189a008e00a827504b60034047805d025a008c0a98bbf169e2de45fe823b019203a435a86b70de21c7432f8341188610cc616402398022f045ed8b7d01920a1401180e90d6a1adc378871d0cbe0d0462284331861054e0478a9b075201020a6c13d0f3103f60e9814c81f70af436d806d857a0b3a00ac05d1aa60034047802100de154c02083a918dd003600a800d0106023c11980bd0042017400f806d041209a46a98a85033603ec14085571fca10e407e8f4680db00a41198ce107c20ad2006c00d003f01740108d4c801b08cc118800d0052023c00f86a309a6154c70a81531656205200fc05d0052003411582331d76065400a83d70042134c53f801f0fed005602e80211a9a08c41198029002a384474686a300d2134c119808f00ba008453f83e716762d8c0368e151062345c693842f036d00561188029011e01740108233002a003475d8187045606542ab81911fe601020cac1cd0466004c54b85f0832300a441881cd0466004c0108a9707ce06f41fc8398802b01740e68231032208cc05e808f032a005406a819b804208cc3cc8ff50661005601085910ef600547f98798832b023c1188587015600840c8840507462fa20c8c23300520084670806715b214b46cf408f811e04ee34980211eee29fc2ba8555094a104a047c08f005208cc0c8805d008a08c4009802101de3844351822b09a63ddc18e858700ee08cc0ca83e111fe2cec09d89410dee17ea0cacdf118260f0c64c8da51ec6220c513419180ba023c11980bd0042094c25382b4811f08c4047416d80423fca047c05d011e129c15d408f811e05b4010822b0d7217ac1f683eb094a10e43c0416d846602f402e804505fa023e0108f8680bb00841198ea70aa601740158e07007a06b42a98231011e2c14608408f8466017405e80211f0608cc02e80bd05da154c11582311d4e00840fe8c1118de137426287f080bb154c11982311d4e008404783bb00ba01043f88e1302da38c45828f8315b21334732883082db08cc118855300ba1fc47538021005a342202ecc1100ba08cc04783bb0aa608ac75380210efa38b47c381fd0d7206540c8844f1d960faa02ec233011e0eec2a9822b046230d4753802104b601740cd8e2d02da3e1a0cdc2330aa6008461a8231011e0eec02e8c1082db053c56c81fd0986294c51a405d84b6232c4be8e131c623e0c5df877704be01745fe408f8aa608cc1158231186a3a9c010816d0336096c1378f551c2638c43f4897d18de1e54014808f05be28d20cdc553046206ec6ce82330462154c0dd80411d4e30d40b6819b050208ac009802114fe1fc46a386f9053200a401681fd123220c4645842d151a176c50641bb8aa606ec0dfce2d182106ee2a98233186a3a9c0108ceb0bd620fc0148c11035b29fc439419b8462008451c87e912c6384c675825509aa2b620b6c553046209ec06a8a39046608ac753802112c6094c2958cea81bb0b5c50682f101ba2c2c16e8e5882d300ac20d416580421e9a0aec9f71f060e8437a413d827a0a020adc4b313ee3e0c20f87e0817b0db407f82ed017a38420a5c2751d09050e27981a4827319ac47385f906be010209ac3250435049e20084c6815728ac036c7671bde04740298041149e0aa473484c51bde01040298fbd1a8501066f7876700823532010c021008301b40a5823300823044009853d0f8e38540a989f50a8608c455d8dee80db01040a581428083150c11980130a7a1f1c2b98571008201b420081b50d9e0764718406d8466004c02085710ae614f43e385430cda052c2a285311c2a04ec34280ab024e0f741ec81350576221c4a08dfb19e60f140368bc7091504d60938233002614f43e380410a8638c424b8ea71f5d049e0558233002614f43e380410ae6150c0a585450a6204d47188231092e076407d84670c1a06bc0d381b5024e124458d8d950cde021c1f4413581561514119813b002614f43e38e150d0a01042b885730a8619b40a5853110e2221c09a88f1039a04e209ac013128237ec679849907d200a4746848d0ce21e22055c3df07c608cc009853d0f8e38542b98543008215c4336814b0a8a00b409a89f502a608c407d808302ba0aec0ad8249100e0414055415d802638c47538c7103b1056e15d8d0682a708cc15187ec829701040a5839d075230e20a5c0410a8a20c41ea8aed07be150c11980130a7a1f1c2b98571182200b409a82310fe203ec3cc8871020a020c0b28703034a11120a1c0410ae2100411980130d9e304411980130a7a1f1c1188dee8273046c0a1413580262aec7538b5a81f704e409d40f19c6e208a020c021008208cc00985710ae608ac07d85450a7a1f1c09a8e65007a345c3a784cf11c21fdc1e083d9077a348421584d901e20b3454a41358466004c29e87c701f615c41ea8fa102a6345a07dc543007a08cc00980fb05da381c0a080ff025614f43c38435035903ee2b885730466004c29e871f0bfa280c020823101f615140208e13167215cc2b882310466004c2b386bd02960e140ad87b7130e165c26c827b180e0a1c0ae8219191604d4584415d807a14c443d86a7037e05b20adc5131e4904e6422876881f70f8c2a280831e4a) (ReplayFast.packedGroup 6 0x10c14140a1802602821c5c0130ba50d6e021835a8713010c2364387808619da077c01301dd05160098144823f010c08f43858026355a1c1c01309110e0600983d08207004c08140e78086039a1bfc01308c905ee021817a8517004c1454371808619ea1b6c0130cf90da6021882884a7010c1294367808611aa1b2c043079d02f602180bc86c7010c1dd435f80862c421abc0430bad0bb602182ec86a3010c408434f80261d4a1a4c01310710d1e00985a8809f004c02743418086230219bc01306cd06ce00981b28357004c0d5433580861182198c0130dc50ca60218e0685fb010c00989d485e7004c3ee42dd80860e3216cc0130f810b3e0098b888597004c65442c9802614720e0c04303810b1e0098eac8587010c51842bf8026215215cc01309c10ade009848c856b004c1ab42af80262fc2054c04301510aa60218e688547010c61a419f8086067a150c0131cd50a1e00982b684fb004c741427180263742131c0431c7909860098a0284bb004c427424180861a8a095c043025508f60098c28846f004c307423580260b22119c04311b108be0218e8c845b010c63d422980862e9a10fc0130da1086e0218a3a8413004c38f4207802620aa0fdc043100107c602187e48133004c04c407d802601f20f1c0430f8907860218de683b3004c1b2419d802606720ebc013082907560098426839f004c1a741cd802636fa0e4c0431f7907160218ae4837b010c42c41bb8086216a0d6c0431d4d06960218b5c8337004c3664195802629f20c8c0431c69061e009847082ff004c680417d808634fa0bbc04319c1054e0098c78829b010c11b41418086075a09ec04310e9016602180588267010c435411b808621f2089c01309bd03ee021886e81e3010c44540e98086225a06cc043110d033e021888c819b010c44a40c3808621e205fc04310c102ee02188668163010c44d40af80862262051c0431121004e0218012813b010c00985cb151e120a042ca51145602145244081980e01fe6118bb70106306c013841f17a501d63a080cf0ea5014e0298a4c80ab073408d84a71aea146c08f4053801a260a002cdf706160014329404b8ad612ec271839a808b06946f28f548087010c2fb8113008a204c1df804300aa0dc454780bf0466012c1ea850d10ae18f4040873e8097044c02a8043008a0dc4547809d0452204c35c83c10146030c05f822f009601d447683b101b217e40298691162e01fc4c685b70e7a0c7452b407f80a63e0c4de8c1080eb0154021804506e22a3c11780810b7601c43338a9b108d01c654785f8808b3c5c021c1130086011403840438086011405f8c1507e6015411980b1149a293c20785070e661c645b8884318110116117804300aa02ac4188113008a2012038c04311fd0116554809c808701c4117804500a628e4022822f0226010c01680550fd619e404e4071845e2014022c22f008a011e60a83a91821011602380bf0089011e021805300aa02ac023894d1821011e60880550466135c029843f008e1e3447a404781c6072419b870f0d7e04cc08880bb01860ec4016805500a610d43f48113109a118c33c8070808b010c02a802d008a073c02387f51bad011e023802d039e01540558f8703c2375a023c02d019a0f7c0bf881e808b014c02a80ab008a020c0238229176a1fa40898e13095a0154119807504ea10e403f8bc907d901d6016805504fe04f40f18f8707aa13c403a821e808f014c02a88b912f226143eb89811c2625a4716817c808b010c06182d7005a015426d81011f3a0ca2019c021006501060798a34806f004c0148ce10ea1007e01b8233009a01140208013003d010601b8057001a08cc3b48557009a03fc0098fe50f6500fe119800d0ed100de02e80370042154c01f8a7f0462232c0288b27010e2d5a01fc231182200dc02e85530466004c0108b57094e1f2c1ae808707ce08ac35c8a7f075a01245a18381164e17543ba8e4919d6390c4344037807e01740108a7f0466004c5ab87cb06ba386c04385bf070200da01fc057039a00fc54d884b182200fc1198a9b19261da42ab8013004225ec1228ac70f9639aa01fc047192608cc01f8e131536004c00680410fe1011e608803f001a08cc00980411c262a6c64987f104560034024803f004201841198047162200340288049007e08cc0098021010e29fc5a188bf18e22c5c0bb8626808f042c60a800d072e159c02383ab1812023e2068bd0808f08ac0108f870bd60c1c0ff803f1c2604f40fe801b09aa096460a800d072e159c27c8047085e10e411e87cd1811011e00683970ace33c43d78ab71811010607f804701e100fe006835d001a00845ab802106c600de0858233002600842538e1b010e0eb41f384430b5600f4614879108461052011c10b050209fc1838448803f364476a401598223e1c75e400d80460104006802113ee007c34b8165002a017411980ff00560bb40a085f7007e054c05781f7045a0c52011c021001a007c293804118722f6c27e803713ee1a5c2ef8015011e01740968bc1055e300407d85f6803f007c02e80450082003401089f705fa0084006804113ee08ac04782310f3204f40118c56808301040c380e9011e017411880450456007c17e814c8083061c047800d046201040108a80830f03a42fb41538cba02bc2a082c30405)))) (q (q (q (ReplayFast.packedGroup 6 0x8646048c150a1e2f42020c011008200841ae8b8b1c850106069801103262282008c0130082010c022804d0022006c06b80df01a6036c0798b191141013600980210082010c0228fa300ae384c02684ef09e22d2c0548f3d00a2125419c810f04e21f7a026c04300260104010804504ae01346f280571d462d04794805103060ad40d1404d80423a8c7d181af0522281c19d8772808b151c29f8b29034e035c5d440438026010402b802116da16242c984a51c3a010a020c0130082015c02240418042053427785891012014440c80a106ae0102022c0211c2605342fb80a9008a01345b6831702b60384160807d09e20d84794868280fb129c2858109085607340b98df102a50136252830b05be1e6c608832d0881011618a831d049a182c2a3853f040e190409b811280871104193844480270084009812716da053c02182a3071a011418e833900fa01347608255089e384c1cd850a80fb010c0d68013029e049c022831d044e386418d82a300423e8c5b684ef0d5a198412a82370362027426340458026053c021838d06c60a8c010807d09de1ab4390850d10a2129c4138cf102ea011419c828f016a173c394407d8026010c151814f0042049c026815b092a0aec0a6404d8042010c009814f071a0a4a021c013009a03fc2e48042809b004c0a78021024e3e8c5b6831d0636057c356833906d201340d9816907ee0aa4133807d096d05a64f382710da9057e19c80210bee34a433084ef0e42077c1fb824f0739053e0d5803302be05a40a7844682d3057c0bf8c110042049c7d181ab0bee2db415181691cca384c56587f082d317dc0198831036e293a0afc17f182200840d585f7098e004c0158105054606b4194820504e205a401e87f106b631d40af818682ff00840da8097020a00840da8097029e06ac0198446829f06ac01084c7024e004c082814f02fd06d60108127035617dc2638033025a38c46818ebf1c260a0c0da817f086232340fe8a4e836b111c545803d065106ae01084c70066096c0938fa316da004c27782750a1a09e40e7806107020f341ff8235036a38dc14b811f029a113404b821906761ce4547858b035630246168131177106ae019805b0356393433286a50e3a0d5447f83a3047506ae6218bbd0262303a0b4c2ed1c6602b45d5803d02d20ca20bfc0210f6a2594170414f9c6e160c08e859f12dd049e01084c7024e004c31b86410a7e151c7198563007a0b62093c1270026191429f84a50a8e00841ad814d06d234d46da81dd0066053c00d83c104a20fa405e82a0829f0084093801306b605fa093c127002600840a6830f071a129432280330895049e00982a3035a049c01082ba824f18dc320853f0a8e150447b8e1904422a8411382c9043e0c2c073c1410d91004e0108127029e05341b48bab1c6600f400980e70b6a0ca20a7c021098e049c29f806b035a089c1008e1d1c8a34e40d3854700420e8434a84a5029e2b441a0414f9c6209843df8f3303550276010809d0d321dca093c021029e13bc17e814f09de00845b6826b0b823e8c0e78127036200e471b88a508fa0e6c151839304ae10bc06a83830a76275a135c26b029e13bc093802116da09ec1a881b1035206d401c8e37114a0e6c1518259053237945618f0f0cd220c460f833f02010d46010814f09de0bf603084c684d700840a784ef1e523a8c0938fa3031213fc135827b05fa08940a642fd80422db40358f9f03a219a43f98f651c7e11f2135c1270312008427785491d462db42e0866302eb15740a6414f824e0084073412780422db4176802b017a09ac01980ff035a0ca401c803d02ea0e4c2fb81270cf219ac339814f10e60a64551887f1b123d2a135c02106a20e3c2fb80bd00660fa41b384c706820ef4141826b15e20bf401e8222871f00841ec836907fe1ef40a6806b06510da601084c686a302f4010843f087a0e4a188c38f03b109ae13581fd13c50b865d5814c85772eac26342a180423e6c149c267055107f62f18a67198e179c66141f983220ab41314023894e008a0adc75b044e3a12030c0210a923ca44a2401980421684317834f06d1005602b802100c2356453f855714a600647fa8015075a007c1bd815b182206ec0fe858d03f107f6608801f00423e0c6378781063a09d414a835116f107e6247897d048a22120ddcfe51c89056e00a85570042056c7f2858c82b700847fa80611d7a005400f80191c8a0fac1df815a816702cc3c1415b843200841158ad902b6322200ac02100c2356453f855714a63fd4016801f0756092415082410446006c00a857f0fe10596631841718d900661ae805702ca1a6c2ab801900420eb400f802b02823444269855f0761062e5e0841f175d00960128b7e817714c400f830303a20c4416b84a70576380405d81f9044e0e340d6818b19e2209c0fe8ec31f0e0cec14989f7037616cc263809d0bf106ee3d88ed1037614cc39888171066142451441cb93ee17a47c140bb8a62358a03ac1cb0175015646388fd05c22392009c01300e9010e009804300a9001602180048067010c0194037808600da04bc043012d05a600981688773004c3d443b580861f221d9c0430f49065e02181968347010c0d14205808608121d0c0130dfd0e76009848a8737010c7654399808614d21c9c0130e7d0e3602184dc8507) (ReplayFast.packedGroup 6 0x272c3088e13003a124400c8011004214c410d822d03c2064413181c105fe1d6431582c30f421e8c11386c70d6602cc07880c301f6028c04d8322803b00440108fa300260d74004800300362db40e78537139618442778f290e8200641f48e4500520dc40a68023088609e400e8c071826041c10d82ff0459008e5f384570686146a00ec0031536004c010800900ae384c1d9401b80062a6c01080408033004400180090042006418381511df2229427884ef00450066008802116da000c0048019029a074418684a702163d946dd8fb1010e0afc12c827a8033129c004800300220064009802100363ca42a4852302160d744758c8107d1006e277800909e2000c70980228033008475184f103710046010801b00120044305853f0a8e000c7098261029a006431b88ce8037000c29f80090a8e09840108011029a006400d864100fa004a00dc0030a7e00242a38261004200440a68019094a082432780130022000c010814d0a8e2024004801b04e63c7200dc35d000635dc00440198c7218bc09b838a8023000c2de8003061e34e40d48021069234d434a8547094a002432c80a90796131a004c003002600640108fa306ba006c07c810d001213bc79482b51e79002600e8011002600640108fa300ae006c02d8e21021a042c07c835d072e096c215849100fa0c041398227009217dc1d683850a96010c6088009189e312c63584208087006402d80210a623af43f381fb1eb2224c3438b1f143e37ec497401b80260d7400d850b0085006e009802100b600647d1804900a20d742778f2900be006c54a82b5072a2b3a02fc019004213bc75180131396016c00e80111f46015c1138a9b06ba2d0c12285dd0a3e0cec19e827b059a35543bd844303120f9402f8ebd0fce020417f82e9125d017e60f8c7705d5004600c8010803b00840a68a9b0032008434e8013003a2db47d184ef0e821dcc2ee824504ee2d0a00ec02100323e8c5b6869d00ea00745a182450bba1dcc2788d8900460c6200ec05f004200647d18b6d0116007203ac05f00ea006c0ac8e29014a07d431286731f66015c0734075804200647d18b6d0d3a01d42ee8773011713c479e4075803216142628b83024a097202fc02100323e8c5b6869d015a158c7198763078207245d582c5110a09143bf4019803201d4001830f061200840e4401980ea008400c8003076a017c00940198a8e14fc00c82ce80eb01d40108057098d01d629f8547000601d40458021012a02a426340958b7a000a045c5b1059d01d6001802105ae0c3c1898349009a022c4c982c3004201d4010894f14b6033403d80951b0101360f1804c8117000c187802105860b5c001834901160c2402d831f0d1e3594388870b0d8e1c0404e854d0812046c07480a3019e180c745409d80060c4c18482d7128e286c0788a59028e01ec682816b0472038c7cd408b8042078203ac68d14e5016e009805b00ea01f601080570bee02a203ac4990026016c03a80211f462db43a0819d1be2055c5a14075800616f43048021103a017e02b80a880b7004c24c805b00bd018654c811a80bf0d741d6800300423e8c02f86730c2a23140e489f105960c340538e4480bf00847d188c500a201241de82b680b7004c01086090c82000c187814d1ae2016c30d835d1e79016e1d683d5005a01240ea880a809b01d40bd404384fe000a005ca7714e61c1407440038006002c0268265009a010c00980030016015c13380cb00b6002c001804d0026015c13387d300a2034402483d304ce17dc01081b70322265467d82c70465016e29282010fb2061454e404d800617dc0db89e28087004c001800b0042010c292854100660eb401e804d045217bc132826711ee12dc1138365166e12c45f38172809b000c01983ff07820f646af40438042000c2fb81b717560642020c1b70321000e02082270016017c02683ad00be01040218021009201443228fa3001601341cb86ad06761ce42e786610bbe1434291851709de3ca419c8721072a01842f9838507e606c4127831b058e066c03b805b000630245da8713004e1c5c60a8c0d0e46143c20b8c5e80b730b402d8027177d016e1aa87170e4605942878a65082e3302001c00300b62f545dc828504be2702001c00309ce0e7c03e400386a61c5c391807d0006009c1db8bba80fb016c2d6818a80bf0104021833b00421ab439c85cf09de191428684c70a4600845b68fa30469010e009800b009a010401084ef008620b47d18b6d0d3218d419f81a9066e3cf2021c0210e82169c1a783ac808313bc005804101161914009853f05e6010c1718057055e232c603404d887e058a021c041002600840a6862f0c8a002c6a482d103ea05545a14041804220b4010814d09de00847518f171f46004c1ae80510d062eac0918f3c802300845b6400b8026004400582551eaa064c0108b6d094a362a005c01301b6034c06b80c50022064c01083970082177c3aa85f709de394c3a08f17056605141bf8fa307720d7445285170a46110c1f284a71e7a0c741f9832f0016010a022c29d12d5002e10c800b16ea0d5438b8723008a2e3c20b8ba4808b143c5b5400b843201146168c2b068a017c73e872f0d561b745dc8bd517ca04c40ed81f305620794005404586aa1c5c391804517da143c5e64045882e2f5c2878c3e8087)) (q (ReplayFast.packedGroup 6 0x8bc01b41038342003207cc3bd06f2371c39a8429168503162de8528811f365c006405b82060422027c49d021100d625480c4801b023c09e80f9006a00344f1810f00122d7c1ae849d13ca0f9c4ef84a702f6247a01ac00d13c600d434c80f9077e0ae201ac0f9021e002400689e306ba00d425387cb01960f9c2648e33077e39241bd81d8806b002408780f9093a277c00689e316be27944e7868f123e11ec0a483af009d003609e8009021e03e424e80f9021e05bc006803513b9013e1ae832f00120f9c6c38b15092201dc178876c806b043c19780f9019638cc1b5805b00ae2342006c9df021e00244e7835d02e2003401a84a716ae013c1f34035821e277c1ae8009123e258c5cf89e5162a37142528069167e090454a400d93ba23440e38115001a247c4b1814900122e7c11389e5133e12942a78093026a0df40f789c8801b04540e385c5021e0024345800d12c6279429985ff044e267c192854f012600d436987ad0e8a1e5c22884790c4505c6087835d139e27742e289df00121a2c2cb8171001a129c5ab89e500ee17fc0bf88d1038e089c4cf809303d200d20bfc0ff089505c62cb810f139e277c004891f02e227940bdcb9f12c505c61ae8695094a2aac2a8400d895600346d14025804a30ca062cd451b0a03046a040b3813614e442081830d32031405980f8818b026c14e80c4818f026c14e8109053e14e40c18699016717dc78b84b900a2002405940c58136002429c88dd01860d34204869913f601442fb8f17097202ce1ba835d0a6e0ae411e80b3138e361c2538176816708f41f340278bee06dc1ae802704b6099c223850b03263e3c066402786ba0eb41b58009036e17dc04d839713c609fc0138c2d177205ec09880570165009e0628027178a2f0c2b584bf0841009e06284e9004e0d6438e874d018e313c098817f08e5031e01383590e321a8438e874d0ede2d142ce81710af215ec64d856b0ad215b42d2813115c61d74063828d08e503162748c4b18622f0462c839f0b4a1eac0988749018a15dc22684bc8137026c0c884eb00120e5c1a987190d422f4460a8493093d06460048c1683170cc416a418982822cf40754185933e231c14e89a28307278c1a6890283030c3c28a417f889a142a0bdcc65186505ce0a28963132a124c15588ba809f01a4027400d9c3a05d40b9800d00122d5a0bac4ab000a34aa0b9cbab019505c61368e770bca3fc20b6c10d05fe057a0b5c2790fa505a6253844280fb22bc299807c82cb2944299805282af055c089414d94120a740a64163842e032a0afc0af0816006a0adc40b01d1005e6168c4b19360e94029400d801a005a050c00d01410276006809c801700340054159801a05d2030c00d00c1055e00681f880e700340394097801a025a08cc00d0231055600683b2829f00340cb414d801a18ea0a2c00d1325017e006805e82830034203413b801a0ff209cc00d0ac104de0068340824f003419a4125801a1592091c00d1101044e00682c2821f0034154410d801a067a084c00d04c5041e006822c81f3003411440f1801a086a077c00d0d7503ae00688de81cf00340f040e3801a072206fc00d09a103760068f5881b7003477440d7801a3b3a069c00d1da1034600681a4819f003426340cd801a0642065c00d029902d60068a5a8167003448340b1801a253a054c00d14d1029e0068a00814b003448040a3801a0332047c00d13c102360068a3680fb0034455405d801a26e2024c00d016100fe0068a22806700344d94021801a29ba00fc00d14e5007600689548037003453a4015801a29e2009c17118b50036118800d0276007400d801f00ae2d8c009803304921fc406e829510ca020a009c01b16c6003402b8049003e005409d801d004208ac1d6803f002602343f88a3901ba17bc1218a6d0632321c60f4013801a0e5c009856700b900fe0068057072e004c2b3803f011a0176047809a807f007c006801500920084115835f00a207c4120824b00ae050400d8b63072e04ec00e80130ace3cf436484f714ba1a042be8ca3080a3af2006c03f0aae05b4009856700a60e9400d800d0135004e02e8397003600741188c15003e015c00987f1052a28e4123824300fa385c09c80a280fb037403e40a38042385c27a88e680270b9454d85af0025023659c8d9280bb00fc2ab823102da006c60a800d80ba00346c2897a802f131c043808d0d8a129c00b80f7098e0d7402f88eb178e0bba050c0a3001202740f080a1098e015c13180a70d7202946c340a797d21d7c0988cea814b019c7308e4e8147096c0f084c70012015c1318227014e0cd405180a5026217aa051c4c700ae029c00481e104c6028c052c2c31822029460f40a7858602745da8bb7014b07e42d78386814726941d6813119d6094c604883f02c2031407540a184f60276263843f087a017c00483f100d20eb40c08e4481373024019cc11006602561d48c1480670d74019849300a5022e12d8f5480fb0c6461140738ac602b411283ff039201cc4f38b42809714640254075823a166a02fc0090711016e156876a80870234077404181fe1baa011c0210d5900160048004803b00847bb401b804229fa001c25b00050066173820c80270bc418e8c228023250403d80d880130024009816f0012000c00980570022008454d801b0b2e) (ReplayFast.packedGroup 6 0x194203bc00903fe33ac15285e9134601dc2ac829881572d7c4db4095934e256417480330d0e18040968321012a177c34c801306e617dc33085f9135e165c4d185c306961e743cb86fb0da615344d680ab122e3f240068185022d02ae07d85330d0e00246fd849d1361025607d8959006614cc3438009012a245c6fd8409136226b424e809f881626aa04ac619136a269c4ac82e9006614cc004812d012a0c346588c8f11260a9470989a2812b26d4006809505563dac608409581da0662043c32f0195021618680778e120032034c30d0019019e54d800c80cb04dc02ec0050195016602c811480b701cc24740599f4a008a024c967116d010600487d1041609b47c3402180120084007805c807b241417380bf014a20cc02d88fc806b153c19286870c0218fc6fa4017819600140ab80730fe1001601e82270026177c0028217001201040248f831896142460881b7006a005c0c48d450275005e00985df00123e0c6258509182206dc01a825b04f22ff40048bbf0192004c6258c11036e14145ec823b03ce1b5c379823f18d610cc00b403584ea00240a0813b1d0a00d473c4049800a0254009800508d200f40248c90809b03040a54049802617a42f38c590bbe10fc0a184331782300412f8bdb0d823112020c03d023e033c0338baa807b004c01c80290082016401e8e33019d01060098039008601da01cc0090fb631ba002c22700090046187800c800b004451582f514a20b6c4958a1309560012008ca2b0026036402985df0156394438686e1002208440f680488023059401c84a50022001407180ce8073033c51580130bbe02ac5d583ff00a605940ba804d14661c3437081ed1256083a009c06900ca002401c8041010a18c42ec87fd0b5e2c94348809f00261d3c418408595360192034c06500d216dc0208039010e019403485af01960c5c0fb808505ba0c42042c0851922004a042c04100ca004c04282a3035a021c06880bd057a080c26684d504b2384c2e88e3f1cca0e6c41840d180ca010413c85f6817b019456f8085801a021404380bd18222efc12f8bfc817b00e402080651d0a0e6473c40878072032c0098bab01a102161c6804080e302bc29980a280770c04006403980820ce403280710232004c004839b05ba0d8c01d8039044e1bb40ae407180ca1a640388831002501a62fb8064808301a405e8065004600a42fb8f170b12021406580770722010407982a315360952042c6990936002c33082a30b1d01f6085800c80ef02f401181150b1200a47228241045e0dc40d686790ce636143c94069801231bc004806f0752004a032c01302b6007a02fc00d0b7a060200ac00b0cad004e00a8a4f00262a6c065839902ca00240068fa900be1f546128e850091017e00482ed017a03fc6f2838d11b617aa009c6991bbe3f24331839902ca002402f800d071a0a8c0098e8f0fa9017e00680091f7e03fc0098e530fa9005652780091ff2165c2d78f17019e06ec3b28015077e2c6c02f804d0202021202fc699090a076202ec5a31f0d004e0098c1680932eac06740378922053a017c1ef0426006436f402384f60354006402184fe099c0064015877a033a007c00f002a02e407b8015001e02e40e88167010e061a00ac0ff03a604fc095400f801e09e4017810b0d3e01a40048177002a1a642ad8ad5164a14bc14540158216003c139810500120d8c04d8015020a00bc34f806902ee2da476f836c802b003c082810b048200bc34f806904f209cc18782d700c600240bb81f1001601dc19c822702563b7c088836d0d9206540db8da5002a29dc3438a210a660194314400f953604140858009045e002c007833f034e00841ae839a80430414017869f00d2018c0bb825b07ce2c54218843d0042039c09b8d690ec63af433c829916d23042010c61317d210141d183530e3a1dbc010893108be34dc62d4021984e307422f8b44801f00bc085869f00d2018c00481770cd61a54007843d0ec603c406680e7020e117c17f8c26801f042c017869f00c601a4335800f003b00241f3400f87c21d8c02f400b801e0c0c1808241045e002c34c8d29003a092c16a86611eaa1b6200ec0290661002e00783010b72002a00ac01d00420052005c02303a6002c0078301001a0c0c117824100ae06cc72281d704ce018c2c18227067619d474c81248047002c007802706c50086024805d0c5a0082005c00f0606391400583390a35002e007830306020c1401b883706c60b047228abf04823d540a1802305ae01dc0948a950922026c2cb800d02e6002c05282ab003d002e005807d0fce313203ece2300cb08543cf400b8a66002a01bc00f06020c145f78303045e090401b81d300ae1a9c7328287019d00de0078305060228d4181822f006e089c1bb8064801701f4155800b12ad01f6087807c80cb00a414a8671031500de0078301001a008c3ea8305006e0d8c04d80d30a660534155829f11c500de0078301001a0c0c48988b1176a039445d400f801e05446ef866705a605e4007818d022a10e42178168801f003c120817d167e01941698667067e074c79581a11a5219cc117802f0652026c15a8154801f04541138241006e19c4333867319060cfc62981a703a639140078135035a0ad4050413584820a6439b411584de0a04006410f817e24145cf88fc806f))) (q (q (ReplayFast.packedGroup 6 0x5c03e8e1300d2005415180588043000c0038021005d00ae0018069021a2502010c0030012008c034800b800601bc0058c6e800f04cc0018067005e04dc01e8007025a265400481b70042265c006802b087a00c45b4802c801b01ec04d40078006019c0178137007a30440018995038e00bc0048c4d18962624003808f010a265c60f8621094e3122003c0210006244c4ca85e5025a2da408181450d160bac003812f001900a60a2840b1305008e00c80179282102c0584007800605142a783250266265c4ca8b690126178408186e712e5000e001805700c9000e00b8003004600cc014803f013601040318049008e0b7c0038060808f01b451f403f802e000c0a28053092500ce00b805d00a606fa011c017000617dc5af8f17004600a4019809b009e00fc02380498a660bec612403382c62cf46f2858900b601440a940238046005c001805d09260512011c05d1e2e17dc0b18017065600fc59e8de5006601341768121035a008a01fc049007e17b200bc06700ca026c3f8806700ca026c70980170012051475e8c9a808f011c15389f2808f23bc14d88e2805b301c6098621182d008e02385f7004601fc045826901e62efc5e0802d074e2ee203fcc0700fe307a03dc1310bd22f02019c9eb006500160028032807b085c01e4035842e00d203ac25b00e901de12d80b280e7096c05d406f842e1e3a036c25b0665018e12d814080c3096c1b7405b84b620640194055842e03f2029c25b12f900363c2800c809f096c075404b9f3e0032020c25b037900fe12d895a806f03d4006402b84f20032014c09b0196015c028803700522d7c78b83171c5200aa01bca9b0053015c014403199763af2015c0f30a7100a604d80170196016c0ab402780161f0a012c227009d00761138034803300a4013801d0012006408382ff004a0184005803100560c0404182f714ad00c60148019004a01840058027020e01ec004853316fd00960138019020e00a4012802f844e00ca012c601028e0bfc3548de30169006603d81c3004a0acc71780330126006405b4025803a0584014807b004e00bc29b837907560dac1cb80090386089c01a80330136024c05b86b10d5e1d0c3728d1b043a07b4012800b0376287478b8453144900964fb84b31f0617a42b580250a1d00be00d803f05fe002c015830116e500ae006802b003e089c05e803480571984053800d00ae031a014c0cb003a01440b080570136005c78b83710bee009c03d81c3130e00a408988e9011a02b45d580e300e61d5c05981f7013100a678b809b00a2015c06580291aca1a3c3868d810dc2024411281ed042614cc65685f5020e038415a40298bee029406f82a7167a01cc00682750141009e00e8029004e015c04d85f7002d001e0138029003a01ec0048161195e194c0658217072e014404d811506e200e43dd806f08762dac6378007083e2dd2013c029003a01ec00481610d2a14a4013864d022a003c0174027801214a4013830f001a0ce434a800f00560f4c0368dfd00ea291a017ca57044e27e2014c5af003a026c0148057002d00a600e807b005200243dd802f0c8e0df418780311a560fba018c00d01360e5c4fb87e11f061d2c27d876119b6089c01e80e5053a082c0f5843f0002107c2594029805e030430c801d072e00240b08241045e00c40b581d7013600a4113830f007a003407282ab0faa2f040258bba805318cc014822f0182092c0c58e4500c60c5409c8159071500c602b801c805f007402b802f001205840188109014a00dc00680b905f20204642403182c200c401b800d01721fe201bc347037500c6050809d0ff20032017c01d0012295c01783ad0446049a017c00907563712010c5bd0019006600c86ae803b00bc02e80050012058406783db0e8e007425286950ca6192c1878605001a008457a804104ad007625280cf00120584018801d07e2090411781d68063001402e83db0e8e004c0b0803107ae072c7c3403189e60fb412080310b4e09f2017c0050066024c03d80cf006e014c528816505fe2e7c0178a131ade292201bc03700aa01da01bc15f02c205b420580cf002603bc002803300ba01ec0058d6f006e02a40a483c909da1664006830103422e545c38289014d01de509840b007d01560028033012601ec0e1816100321b0c01b8d5a809f032c01ec057006a029445d804f007a22a2027c0bf0012365c25184ab001a0df402a403d8c320024019803d07b6239201ac05700ee22ec01980a5017e2414481804f1c2623742e3803511ca002c26088a9173e042407c88fc809f02944828533017e002447d85c5006a2394005804f010e1304454408780f636b2027c0090606013a03bc03300ae029405f80090d3222ec2fc85c3120a00d44728ddf009f22a4027810e8067021c4d4807701f600cc4ac809506060c1448b89b7173e10244d88d6f1359025604f8087135201dc005895901f6002404a891700f62e8c17c82ff001a03144db409f92b2021c4d480770066002429983db136d025604389a900ee002c0e88151094e063a03bc077118e015c04a4075801a351408e807508060304020c24100810256019809f01f501de04a89b712b200cc07d809f012a02ac4da8077061e003405ec2ab013501de4d38e1d122e0b9c04a80ab136a002434a833f1846069c03b8607094a) (ReplayFast.packedGroup 4 0x3400e83970012001c60b8bdd02622f0c007807716fe315c3308e1300f2143c1968c32802b000c011801f002a387400d40238006007c00a8e1d0816294200fc00b0032004c2ef8023002e007c09180890161007e001800b002e008c03580070026166400c8009189a313c058804300e5005e00580130a66007c0048017182d008e00580130bbe001c01180a501b61c22011c003002a186400580130bbe001c299801f1c62384c01184a7004e25c2011c00b0026008600480070556305a00fc00b0a6600760048c4c802b008c005c133000600a4017803d002a002c5af89968017000c09b8619005e00d40058015800e026c1558994802304b4006c01d0005002e00181370c321984001802f006a001c022809a800f000c01780070016000c004805f00060024038806701d2003406c803d189a071470980c3054a305a006c0a30012142462b400b8006001c0178067002a000c004805f0006002c01e80190136014409880110042012c335801f001a003c01c401f8012007c53b8533019a2f0c01b82b480430024058895312a214cc00bc5e918ad00460018069007602c44a989510ade24ba005c0190006002400b80110015005e0018009189a002c03489530a6602c200ac067000e00840018019002a00ac0358096802b000c00c812d11aa)) (q (ReplayFast.packedGroup 3 0x5405f8ddd00d6177c02a811b03de2f8200ac46f01b100460008017015d003e001800b0026177c0028001000e0aac14f80bf1cfe377402a80750185000600080150013001c05e8008801b04b4004c025000500060018015000e00bc01e800d0006002c00c8001001229dc70e89508013000c000866116be2812000c619002a00240008011000e02f405240018c3200540088009002a0294003809b053a000400780dd1c26035a007c0030cc2029a000c39717b2312c25d84fb0ec2336c0f58b21000230dc28783ab1859003614e809a8013186400a8011001614cc30c80150012008400640098006002c00a85330c32) (ReplayFast.packedGroup 1 0x28009000a026c002800d0002001c05f829d0006000407486610185001600080a30006000400580050026004470e800f1822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25993 : (runProg 6 (evenMask 217) (s25993,get4 s25993 0) p25993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h68 h84 h86 h88 h102 h104 h106 h108 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4302 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R (R Z5647 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),(R (R (R Z7224 u18 18) u82 82) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z270 u38 38),(R (R Z4855 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1340 u82 82) u92 92),Z6043,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2331,(R (R Z7573 u92 92) u108 108),Z2331,Z2331⟩,(R u127 Z3261 127)⟩,⟨⟨Z499,(R (R Z5051 u48 48) u112 112),Z499,Z499⟩,⟨Z1527,Z6343,Z1527,Z1527⟩,(R u113 Z2634 113),Z3589⟩,⟨⟨Z714,(R Z5376 u86 86),Z714,Z714⟩,⟨Z1800,(R (R Z6916 u18 18) u82 82),Z1800,Z1800⟩,(R u49 Z2932 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4466,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z5700,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),(R (R Z7244 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3197⟩,⟨⟨(R u79 Z334 79),Z4908,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1400,Z6140,Z1400,Z1400⟩,⟨(R u102 Z2383 102),(R Z7684 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),Z5114,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6556,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R u15 Z738 15),Z5432,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1826,(R Z6987 u108 108),Z1826,Z1826⟩,Z2992,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4694 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z5763,Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7271 u18 18) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3218⟩,⟨⟨(R u88 Z393 88),Z4952,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,(R (R Z6194 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R (R Z7809 u108 108) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437⟩,⟨⟨(R u68 Z602 68),(R (R Z5153 u48 48) u112 112),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6628,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2790,Z3716⟩,⟨⟨(R u15 Z759 15),(R (R Z5517 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3013,Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4747 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R (R Z5853 u48 48) u112 112),Z1292,Z1292⟩,⟨(R Z2237 u108 108),(R Z7296 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3242 63)⟩,⟨⟨Z455,Z4989,Z455,Z455⟩,⟨Z1505,(R (R (R Z6224 u18 18) u82 82) u116 116),Z1505,Z1505⟩,Z2541,Z3528⟩,⟨⟨Z671,(R Z5330 u86 86),Z671,Z671⟩,⟨(R u102 Z1751 102),Z6700,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 Z2850 127),Z3793⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5581 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),(R (R (R Z7190 u18 18) u82 82) u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3080,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4354 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1085,Z5652,Z1085,Z1085⟩,⟨(R u40 Z2040 40),(R (R (R Z7228 u18 18) u82 82) u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u102 Z286 102),Z4866,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1349,(R Z6083 u108 108),Z1349,Z1349⟩,⟨Z2343,(R Z7594 u116 116),Z2343,Z2343⟩,(R u63 Z3268 63)⟩,⟨⟨(R u106 Z503 106),Z5056,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1533,(R (R Z6476 u92 92) u108 108),Z1533,Z1533⟩,Z2664,Z3613⟩,⟨⟨Z718,(R (R (R Z5393 u48 48) u86 86) u112 112),Z718,Z718⟩,⟨Z1810,Z6933,Z1810,Z1810⟩,(R u113 Z2947 113),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4502,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5707,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2122,(R (R Z7248 u18 18) u82 82),Z2122,Z2122⟩,Z3201⟩,⟨⟨(R u79 Z343 79),(R (R Z4917 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,Z6163,Z1407,Z1407⟩,⟨(R u106 Z2393 106),(R Z7707 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3327⟩,⟨⟨(R u79 Z557 79),Z5125,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6568,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R u79 Z744 79),(R (R Z5460 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1835 40),(R (R Z7028 u108 108) u116 116),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2998,Z3882⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4710 u48 48) u112 112),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1267,(R (R Z5779 u48 48) u112 112),Z1267,Z1267⟩,⟨(R u106 Z2187 106),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3223⟩,⟨⟨(R u1 Z414 1),Z4964,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R (R Z6200 u18 18) u82 82),Z1490,Z1490⟩,(R u113 Z2527 113),Z3458⟩,⟨⟨(R u15 Z622 15),(R (R Z5179 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2801 u86 86),Z3726⟩,⟨⟨(R u15 Z764 15),(R (R Z5528 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z7123 u108 108),Z1911,Z1911⟩,(R u63 Z3037 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1300,(R (R Z5863 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2250,(R (R Z7348 u83 83) u108 108),Z2250,Z2250⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5008 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1509,(R (R Z6228 u18 18) u82 82),Z1509,Z1509⟩,(R u49 Z2546 49),Z3539⟩,⟨⟨Z691,(R Z5342 u86 86),Z691,Z691⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6896 u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u40 Z2865 40),Z3799⟩,⟨⟨(R Z940 u20 20),Z5596,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z7197 u18 18) u82 82) u108 108),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3091,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5662,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2083,(R (R (R (R Z7233 u18 18) u82 82) u92 92) u108 108),Z2083,Z2083⟩,(R u127 Z3164 127)⟩,⟨⟨Z300,(R (R Z4894 u48 48) u112 112),Z300,Z300⟩,⟨Z1383,(R (R Z6104 u18 18) u82 82),Z1383,Z1383⟩,⟨Z2348,(R Z7642 u92 92),Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨Z512,(R Z5078 u86 86),Z512,Z512⟩,⟨Z1542,Z6535,Z1542,Z1542⟩,(R Z2671 u20 20),Z3618⟩,⟨⟨Z722,(R Z5410 u86 86),Z722,Z722⟩,⟨Z1814,(R Z6959 u92 92),Z1814,Z1814⟩,(R u113 Z2956 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4538 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5728 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2169 106),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3209⟩,⟨⟨Z353,(R Z4938 u86 86),Z353,Z353⟩,⟨(R Z1419 u20 20),(R (R Z6174 u18 18) u82 82),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7725 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3394⟩,⟨⟨Z581,Z5136,Z581,Z581⟩,⟨(R Z1627 u24 24),Z6588,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2753,Z3689⟩,⟨⟨(R u79 Z748 79),(R (R Z5499 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R (R Z7038 u18 18) u82 82),Z1885,Z1885⟩,Z3004,Z3974⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4716 u48 48) u112 112),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1282,(R (R Z5785 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2212,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2212,Z2212⟩,Z3227⟩,⟨⟨(R u65 Z437 65),(R (R Z4975 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R (R Z6212 u18 18) u82 82),Z1496,Z1496⟩,(R u113 Z2532 113),Z3465⟩,⟨⟨(R u79 Z647 79),(R (R Z5188 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z6675 u108 108),Z1712,Z1712⟩,(R u63 Z2826 63),Z3735⟩,⟨⟨(R u79 Z787 79),Z5539,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R (R (R (R Z7176 u18 18) u82 82) u83 83) u92 92),Z1923,Z1923⟩,(R u127 Z3051 127),Z4070⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1310 u18 18),Z5868,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2263 u42 42) u48 48),Z7412,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u127 Z3253 127)⟩,⟨⟨Z488,Z5016,Z488,Z488⟩,⟨Z1513,(R Z6235 u83 83),Z1513,Z1513⟩,(R u113 Z2573 113),Z3553⟩,⟨⟨Z702,(R Z5353 u86 86),Z702,Z702⟩,⟨Z1786,(R (R (R Z6905 u18 18) u82 82) u92 92),Z1786,Z1786⟩,(R u88 Z2889 88),Z3826⟩,⟨⟨Z1048,Z5606,Z1048,Z1048⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z7201 u18 18) u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R (R Z3118 u108 108) u116 116),(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z5682,Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R (R (R Z7237 u18 18) u82 82) u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3177⟩,⟨⟨(R u15 Z317 15),(R (R Z4900 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6124 u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7657 u92 92) u116 116),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z539 79),Z5103,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1550 u86 86),Z6548,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨(R u15 Z731 15),(R Z5415 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1819 40),(R Z6976 u92 92),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2978,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4634 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R (R Z5748 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2179 106),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3214⟩,⟨⟨(R u88 Z382 88),(R Z4942 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1470,(R (R (R Z6186 u18 18) u82 82) u92 92),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7760 u108 108) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R Z589 u4 4),Z5146,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u88 Z1646 88),(R Z6611 u108 108),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2778 u38 38),Z3699⟩,⟨⟨(R u79 Z753 79),Z5506,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),(R (R Z7043 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u106 Z3008 106),Z3998⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4737,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1287,(R (R Z5828 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2230,(R (R (R Z7291 u18 18) u82 82) u116 116),Z2230,Z2230⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z447 65),Z4980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,(R (R Z6218 u18 18) u82 82),Z1501,Z1501⟩,(R u113 Z2536 113),Z3505⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),(R Z6683 u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z2841 127),Z3756⟩,⟨⟨Z811,Z5550,Z811,Z811⟩,⟨(R u102 Z1958 102),(R (R (R (R Z7183 u18 18) u82 82) u83 83) u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3062 127),Z4118⟩⟩,⟨⟨⟨Z259,(R (R Z4834 u48 48) u112 112),Z259,Z259⟩,⟨Z1333,Z5872,Z1333,Z1333⟩,⟨Z2302,Z7442,Z2302,Z2302⟩,(R u127 Z3257 127)⟩,⟨⟨(R u106 Z495 106),(R (R Z5032 u48 48) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1517,Z6299,Z1517,Z1517⟩,(R u49 Z2597 49),Z3572⟩,⟨⟨Z708,(R Z5363 u86 86),Z708,Z708⟩,⟨Z1796,(R (R (R Z6912 u18 18) u82 82) u108 108),Z1796,Z1796⟩,(R u49 Z2914 49),Z3842⟩,⟨⟨Z1065,Z5616,Z1065,Z1065⟩,⟨Z2016,(R (R Z7219 u18 18) u82 82),Z2016,Z2016⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z4290 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R (R Z5648 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,(R (R Z7225 u18 18) u82 82),Z2029,Z2029⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z272 u38 38),Z4857,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1341,Z6052,Z1341,Z1341⟩,⟨Z2338,(R (R Z7575 u92 92) u116 116),Z2338,Z2338⟩,(R u127 Z3263 127)⟩,⟨⟨(R u106 Z500 106),(R (R Z5052 u48 48) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1529,Z6412,Z1529,Z1529⟩,(R (R Z2645 u83 83) u116 116),Z3591⟩,⟨⟨Z715,(R (R (R Z5378 u48 48) u86 86) u112 112),Z715,Z715⟩,⟨Z1801,(R Z6917 u83 83),Z1801,Z1801⟩,(R u113 Z2940 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4470,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,(R (R Z5702 u48 48) u112 112),Z1171,Z1171⟩,⟨(R u106 Z2116 106),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3198⟩,⟨⟨(R u79 Z335 79),Z4910,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,Z6148,Z1401,Z1401⟩,⟨Z2384,(R Z7692 u108 108),Z2384,Z2384⟩,Z3322⟩,⟨⟨(R u79 Z551 79),Z5116,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2732 113),Z3642⟩,⟨⟨(R u15 Z741 15),(R (R Z5439 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1829 40),Z6990,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u106 Z2994 106),Z3879⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4696 u48 48) u112 112),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1262,(R (R Z5764 u48 48) u112 112),Z1262,Z1262⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z7278 u18 18) u82 82) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3220⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4953,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1481,(R (R Z6195 u18 18) u82 82),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R Z7843 u108 108) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5155,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6655 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2791 102),Z3719⟩,⟨⟨(R u15 Z760 15),Z5518,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R (R Z7051 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3018,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4749,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,(R (R Z5857 u48 48) u112 112),Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R (R Z7302 u83 83) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3244 63)⟩,⟨⟨Z459,Z4990,Z459,Z459⟩,⟨Z1506,(R (R Z6225 u18 18) u82 82),Z1506,Z1506⟩,(R u49 Z2542 49),Z3531⟩,⟨⟨Z688,(R (R (R Z5336 u48 48) u86 86) u112 112),Z688,Z688⟩,⟨(R u106 Z1752 106),(R Z6706 u116 116),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u127 Z2852 127),Z3794⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5582 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),(R (R Z7191 u18 18) u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3085,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,Z5653,Z1086,Z1086⟩,⟨(R u40 Z2049 40),(R (R (R Z7229 u18 18) u82 82) u92 92),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u102 Z288 102),(R (R Z4879 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1355,Z6087,Z1355,Z1355⟩,⟨Z2344,(R (R Z7638 u92 92) u108 108),Z2344,Z2344⟩,(R u63 Z3269 63)⟩,⟨⟨(R u106 Z504 106),(R Z5074 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1536,(R (R Z6482 u92 92) u116 116),Z1536,Z1536⟩,Z2668,Z3614⟩,⟨⟨Z719,(R Z5395 u86 86),Z719,Z719⟩,⟨Z1811,Z6935,Z1811,Z1811⟩,(R u113 Z2952 113),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4506,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5713 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R (R Z7249 u18 18) u82 82),Z2135,Z2135⟩,Z3202⟩,⟨⟨(R u79 Z344 79),Z4918,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,Z6168,Z1410,Z1410⟩,⟨(R u102 Z2394 102),(R Z7718 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3328⟩,⟨⟨Z562,Z5127,Z562,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6580,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2744 113),Z3665⟩,⟨⟨(R u79 Z745 79),(R (R Z5469 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1848 68),(R Z7029 u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u106 Z3001 106),Z3885⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4712 u48 48) u112 112),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1273,Z5781,Z1273,Z1273⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R (R (R Z7284 u18 18) u82 82) u108 108) u116 116),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3224⟩,⟨⟨(R u1 Z415 1),Z4966,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R (R Z6202 u18 18) u82 82),Z1491,Z1491⟩,(R u113 Z2529 113),Z3460⟩,⟨⟨(R u15 Z634 15),Z5181,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6667,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2806,Z3727⟩,⟨⟨(R u15 Z766 15),Z5531,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R Z7163 u108 108),Z1912,Z1912⟩,(R u127 Z3045 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1301,(R (R Z5864 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2251,(R (R Z7357 u83 83) u108 108),Z2251,Z2251⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z484 u42 42),Z5009,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1510,(R (R Z6230 u18 18) u82 82),Z1510,Z1510⟩,(R u49 Z2547 49),Z3540⟩,⟨⟨Z692,(R (R (R Z5348 u48 48) u86 86) u112 112),Z692,Z692⟩,⟨Z1765,(R (R (R Z6901 u18 18) u82 82) u83 83),Z1765,Z1765⟩,(R u40 Z2871 40),Z3813⟩,⟨⟨(R Z941 u20 20),Z5598,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7198 u18 18) u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3093,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u24 24),(R (R Z5668 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2104 u42 42),(R (R (R Z7234 u18 18) u82 82) u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z308 15),Z4896,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6108 u83 83),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2358,(R Z7643 u92 92),Z2358,Z2358⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1545,Z6536,Z1545,Z1545⟩,(R Z2672 u20 20),Z3619⟩,⟨⟨Z723,(R (R (R Z5412 u48 48) u86 86) u112 112),Z723,Z723⟩,⟨Z1815,Z6970,Z1815,Z1815⟩,(R u113 Z2958 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5739 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2170 106),(R (R Z7255 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3210⟩,⟨⟨(R u40 Z357 40),(R Z4939 u86 86),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1447,(R (R Z6176 u18 18) u82 82),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7726 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨(R Z586 u4 4),Z5137,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1629,(R Z6591 u116 116),Z1629,Z1629⟩,Z2768,Z3690⟩,⟨⟨(R u79 Z749 79),(R (R Z5503 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),(R (R Z7040 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3005 106),Z3978⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z4718 u48 48) u112 112),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1283,Z5786,Z1283,Z1283⟩,⟨Z2214,(R (R Z7288 u18 18) u82 82),Z2214,Z2214⟩,Z3228⟩,⟨⟨(R u65 Z440 65),Z4976,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R (R (R Z6214 u18 18) u82 82) u108 108),Z1497,Z1497⟩,(R u113 Z2533 113),Z3467⟩,⟨⟨(R u79 Z648 79),(R (R Z5189 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6676 u108 108),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u127 Z2834 127),Z3742⟩,⟨⟨(R u79 Z790 79),Z5540,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1955 102),(R (R (R Z7177 u18 18) u82 82) u83 83),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3056 127),Z4074⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4815,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1320,(R (R Z5869 u48 48) u112 112),Z1320,Z1320⟩,⟨(R Z2266 u42 42),(R Z7423 u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z5017 u48 48) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1514,(R Z6256 u83 83),Z1514,Z1514⟩,(R u113 Z2575 113),Z3559⟩,⟨⟨Z703,(R (R (R Z5359 u48 48) u86 86) u112 112),Z703,Z703⟩,⟨Z1787,(R (R Z6906 u18 18) u82 82),Z1787,Z1787⟩,(R u88 Z2900 88),Z3828⟩,⟨⟨Z1049,Z5607,Z1049,Z1049⟩,⟨Z1977,(R (R (R Z7215 u18 18) u82 82) u92 92),Z1977,Z1977⟩,(R (R Z3119 u92 92) u116 116),(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4454 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R Z5683 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),(R (R Z7238 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3194⟩,⟨⟨(R u15 Z320 15),Z4901,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,Z6132,Z1395,Z1395⟩,⟨(R u106 Z2380 106),(R (R Z7678 u92 92) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z543 79),Z5104,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1551 u86 86),(R Z6551 u108 108),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨(R u15 Z732 15),(R Z5417 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R (R Z6977 u92 92) u108 108),Z1821,Z1821⟩,(R Z2986 u42 42),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4636 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1236,(R (R Z5749 u48 48) u112 112),Z1236,Z1236⟩,⟨(R u106 Z2180 106),(R (R Z7263 u18 18) u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3215⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1471,(R (R (R Z6188 u18 18) u82 82) u92 92),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z7762 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420⟩,⟨⟨(R Z590 u4 4),Z5147,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u88 Z1647 88),(R Z6612 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2781,Z3701⟩,⟨⟨(R u79 Z754 79),Z5509,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R (R Z7045 u18 18) u82 82),Z1897,Z1897⟩,Z3009,Z4002⟩⟩,⟨⟨⟨Z194,Z4738,Z194,Z194⟩,⟨Z1288,(R (R Z5832 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2231,(R (R Z7292 u18 18) u82 82),Z2231,Z2231⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4981,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1502,(R (R Z6220 u18 18) u82 82),Z1502,Z1502⟩,(R u113 Z2537 113),Z3517⟩,⟨⟨(R u79 Z659 79),(R Z5327 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6686 u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z2846 127),Z3763⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5562 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),(R (R (R (R Z7185 u18 18) u82 82) u83 83) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3063 127),(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z261,Z4836,Z261,Z261⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z6034 u18 18) u82 82),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2319,(R (R Z7480 u108 108) u116 116),Z2319,Z2319⟩,(R u127 Z3258 127)⟩,⟨⟨Z496,(R (R Z5043 u48 48) u112 112),Z496,Z496⟩,⟨Z1518,(R Z6303 u92 92),Z1518,Z1518⟩,(R u49 Z2598 49),Z3575⟩,⟨⟨Z709,(R (R (R Z5369 u48 48) u86 86) u112 112),Z709,Z709⟩,⟨Z1797,(R (R Z6913 u18 18) u82 82),Z1797,Z1797⟩,(R u49 Z2917 49),Z3843⟩,⟨⟨Z1069,(R (R Z5628 u48 48) u112 112),Z1069,Z1069⟩,⟨(R Z2024 u104 104),(R (R Z7221 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z4294 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4308 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R (R Z5649 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u40 Z2036 40),(R (R Z7226 u18 18) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u102 Z277 102),Z4858,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1343,Z6064,Z1343,Z1343⟩,⟨Z2339,(R Z7577 u92 92),Z2339,Z2339⟩,(R u63 Z3265 63)⟩,⟨⟨(R u106 Z501 106),(R (R Z5053 u48 48) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1530,(R Z6456 u92 92),Z1530,Z1530⟩,Z2655,Z3594⟩,⟨⟨Z716,(R Z5380 u86 86),Z716,Z716⟩,⟨Z1808,(R (R Z6920 u83 83) u92 92),Z1808,Z1808⟩,(R u113 Z2943 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4474,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1181 u83 83),(R (R Z5703 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2119 106),(R (R Z7246 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3199⟩,⟨⟨(R u79 Z340 79),Z4911,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z6151 u108 108),Z1404,Z1404⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7694 u116 116),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3324⟩,⟨⟨(R u79 Z555 79),Z5121,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6563,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2733 113),Z3644⟩,⟨⟨(R u79 Z742 79),Z5441,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1830 40),(R Z7013 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2995,Z3880⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4702,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1264,(R (R Z5775 u48 48) u112 112),Z1264,Z1264⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R (R Z7280 u18 18) u82 82) u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3221⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨Z1482,(R (R Z6196 u18 18) u82 82),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z7845 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨Z618,Z5156,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6656 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2793 102),Z3722⟩,⟨⟨(R u15 Z761 15),Z5519,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R (R Z7052 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3024 63),(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4757,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1295,(R (R Z5858 u48 48) u112 112),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R (R Z7332 u83 83) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨Z471,(R (R Z4998 u48 48) u112 112),Z471,Z471⟩,⟨Z1507,(R (R Z6226 u18 18) u82 82),Z1507,Z1507⟩,(R u49 Z2543 49),Z3536⟩,⟨⟨Z689,(R Z5339 u86 86),Z689,Z689⟩,⟨(R u106 Z1753 106),Z6712,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2855,Z3795⟩,⟨⟨Z934,(R (R Z5583 u48 48) u112 112),Z934,Z934⟩,⟨(R u102 Z1970 102),(R (R Z7192 u18 18) u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3086,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4402,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5659 u48 48) u112 112),Z1096,Z1096⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R (R Z7230 u18 18) u82 82) u92 92),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z4890 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1361,Z6095,Z1361,Z1361⟩,⟨Z2345,(R (R Z7640 u92 92) u116 116),Z2345,Z2345⟩,(R u63 Z3271 63)⟩,⟨⟨(R u106 Z505 106),(R Z5076 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1538,(R Z6490 u92 92),Z1538,Z1538⟩,(R Z2669 u20 20),Z3615⟩,⟨⟨Z720,(R (R (R Z5404 u48 48) u86 86) u112 112),Z720,Z720⟩,⟨Z1812,(R Z6941 u108 108),Z1812,Z1812⟩,(R u113 Z2953 113),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4510,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1217 88),Z5715,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2167 106),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3203⟩,⟨⟨(R u79 Z346 79),Z4919,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R (R (R Z6170 u18 18) u82 82) u83 83),Z1413,Z1413⟩,⟨Z2401,(R Z7723 u108 108),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z565,Z5128,Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2745 113),Z3666⟩,⟨⟨(R u79 Z746 79),(R (R Z5484 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z7036,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z3002,Z3886⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4714 u48 48) u112 112),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1274,(R (R Z5783 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2189,(R (R (R Z7285 u18 18) u82 82) u108 108),Z2189,Z2189⟩,Z3225⟩,⟨⟨(R u1 Z426 1),Z4968,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R (R Z6204 u18 18) u82 82),Z1494,Z1494⟩,(R u113 Z2530 113),Z3462⟩,⟨⟨(R u79 Z645 79),(R (R Z5183 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6670,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2814 63),Z3729⟩,⟨⟨(R u79 Z785 79),Z5532,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1913,(R (R (R Z7173 u18 18) u82 82) u83 83),Z1913,Z1913⟩,(R u127 Z3049 127),Z4046⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4797 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5865 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2252,(R (R Z7372 u83 83) u108 108),Z2252,Z2252⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z485 u42 42),Z5010,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1511,(R (R Z6231 u18 18) u82 82),Z1511,Z1511⟩,(R u49 Z2549 49),Z3542⟩,⟨⟨Z694,(R Z5350 u86 86),Z694,Z694⟩,⟨Z1770,(R (R Z6902 u18 18) u82 82),Z1770,Z1770⟩,(R u40 Z2876 40),Z3814⟩,⟨⟨Z1023,(R (R Z5604 u48 48) u112 112),Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z7199 u18 18) u82 82) u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3094,(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5670,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2105 u42 42),(R (R (R (R Z7235 u18 18) u82 82) u92 92) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4898 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z6112,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z7647 u92 92) u108 108),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z519 15),(R Z5086 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1547 u86 86),Z6539,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R Z2673 u20 20),Z3620⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z6971 u92 92),Z1817,Z1817⟩,Z2961,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4574 u48 48) u112 112),Z88,Z88⟩,⟨(R u88 Z1228 88),(R (R Z5743 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2171 106),(R (R Z7256 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3211⟩,⟨⟨(R u40 Z368 40),(R Z4940 u86 86),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1452,(R (R Z6182 u18 18) u82 82),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7731 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R Z587 u4 4),Z5138,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1630 u24 24),Z6600,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2774 u38 38),Z3691⟩,⟨⟨(R u79 Z751 79),(R (R Z5504 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z7041 u18 18) u82 82) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3006,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4722,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1285,(R (R Z5824 u48 48) u112 112),Z1285,Z1285⟩,⟨Z2215,(R (R Z7289 u18 18) u82 82),Z2215,Z2215⟩,Z3229⟩,⟨⟨(R u65 Z441 65),Z4977,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1499,Z1499⟩,(R u113 Z2534 113),Z3498⟩,⟨⟨(R u79 Z656 79),Z5190,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6678 u108 108) u116 116),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u127 Z2837 127),Z3745⟩,⟨⟨(R u79 Z792 79),Z5541,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1956 102),(R (R (R Z7178 u18 18) u82 82) u83 83),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3057 127),Z4078⟩⟩,⟨⟨⟨Z244,(R (R Z4822 u48 48) u112 112),Z244,Z244⟩,⟨Z1321,(R (R Z5870 u48 48) u112 112),Z1321,Z1321⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z7429 u92 92) u108 108),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u127 Z3255 127)⟩,⟨⟨Z491,Z5019,Z491,Z491⟩,⟨Z1515,(R Z6280 u83 83),Z1515,Z1515⟩,(R (R Z2593 u82 82) u116 116),Z3560⟩,⟨⟨Z704,(R Z5361 u86 86),Z704,Z704⟩,⟨Z1788,(R (R Z6907 u18 18) u82 82),Z1788,Z1788⟩,(R (R Z2906 u104 104) u116 116),Z3829⟩,⟨⟨Z1063,(R (R Z5613 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u40 Z1978 40),(R (R Z7216 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R (R Z3120 u92 92) u108 108),(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R (R Z5694 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z7242 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3195⟩,⟨⟨(R u79 Z328 79),(R Z4905 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1397,Z6136,Z1397,Z1397⟩,⟨(R u106 Z2381 106),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z544 79),Z5105,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1552 u86 86),(R Z6552 u108 108),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u49 Z2719 49),Z3637⟩,⟨⟨(R u15 Z734 15),Z5418,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1823 40),(R (R Z6979 u92 92) u116 116),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2989 u42 42),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4678 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1247,Z5750,Z1247,Z1247⟩,⟨(R u106 Z2181 106),(R (R Z7264 u18 18) u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3216⟩,⟨⟨(R u68 Z390 68),(R Z4950 u86 86),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1478,(R (R Z6190 u18 18) u82 82),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z7763 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3432⟩,⟨⟨(R Z591 u4 4),Z5151,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u88 Z1652 88),Z6615,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u102 Z2782 102),Z3703⟩,⟨⟨(R u79 Z757 79),Z5510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R (R Z7047 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u106 Z3010 106),Z4006⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4740,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1289,(R (R Z5833 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2235,(R Z7294 u83 83),Z2235,Z2235⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4987 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R (R (R Z6222 u18 18) u82 82) u116 116),Z1503,Z1503⟩,(R u113 Z2538 113),Z3525⟩,⟨⟨(R u79 Z660 79),(R Z5328 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6688 u108 108),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u127 Z2847 127),Z3765⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5573 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),(R (R (R Z7186 u18 18) u82 82) u83 83),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3068,Z4134⟩⟩,⟨⟨⟨Z264,(R (R Z4845 u48 48) u112 112),Z264,Z264⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z6035 u18 18) u82 82),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2326,(R Z7481 u108 108),Z2326,Z2326⟩,(R u127 Z3259 127)⟩,⟨⟨Z497,(R (R Z5047 u48 48) u112 112),Z497,Z497⟩,⟨Z1519,Z6311,Z1519,Z1519⟩,(R u49 Z2610 49),Z3581⟩,⟨⟨Z710,(R Z5371 u86 86),Z710,Z710⟩,⟨Z1798,(R (R (R Z6914 u18 18) u82 82) u116 116),Z1798,Z1798⟩,(R u49 Z2920 49),Z3845⟩,⟨⟨(R Z1070 u86 86),(R (R Z5643 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3124,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4310 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1084,Z5650,Z1084,Z1084⟩,⟨(R u40 Z2037 40),(R (R (R Z7227 u18 18) u82 82) u92 92),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u102 Z282 102),(R (R Z4864 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1344,Z6071,Z1344,Z1344⟩,⟨Z2342,(R Z7592 u108 108),Z2342,Z2342⟩,(R u63 Z3266 63)⟩,⟨⟨Z502,Z5054,Z502,Z502⟩,⟨Z1532,(R (R Z6474 u92 92) u108 108),Z1532,Z1532⟩,Z2658,Z3595⟩,⟨⟨Z717,(R Z5381 u86 86),Z717,Z717⟩,⟨Z1809,(R Z6921 u83 83),Z1809,Z1809⟩,(R u113 Z2946 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4498 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5704 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2121,(R (R Z7247 u18 18) u82 82),Z2121,Z2121⟩,Z3200⟩,⟨⟨(R u79 Z341 79),Z4915,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1406,(R Z6152 u108 108),Z1406,Z1406⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7702 u116 116),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3325⟩,⟨⟨(R u79 Z556 79),(R (R Z5123 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6564,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2738 113),Z3647⟩,⟨⟨(R u79 Z743 79),(R (R Z5450 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1832,(R Z7027 u108 108),Z1832,Z1832⟩,(R u106 Z2997 106),Z3881⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4706,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1265,Z5777,Z1265,Z1265⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7282 u18 18) u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3222⟩,⟨⟨(R u1 Z408 1),(R (R Z4962 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1483,(R (R Z6199 u18 18) u82 82),Z1483,Z1483⟩,⟨(R u113 Z2526 113),(R Z7850 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R u15 Z621 15),(R (R Z5168 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u102 Z2796 102),Z3725⟩,⟨⟨(R u15 Z763 15),Z5521,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1907 102),Z7069,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u63 Z3025 63),Z4038⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4764 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,(R (R Z5859 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2241,(R (R Z7334 u83 83) u92 92),Z2241,Z2241⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z482 u42 42),Z5002,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1508,(R (R Z6227 u18 18) u82 82),Z1508,Z1508⟩,(R u49 Z2544 49),Z3538⟩,⟨⟨Z690,(R Z5341 u86 86),Z690,Z690⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6884 u18 18) u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2859,Z3797⟩,⟨⟨(R Z939 u20 20),Z5587,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7193 u18 18) u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3087,(R (R Z4174 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4406 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5661,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R (R Z7232 u18 18) u82 82) u92 92),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z294 u86 86),Z4892,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1364,(R (R Z6102 u18 18) u82 82),Z1364,Z1364⟩,⟨Z2347,(R Z7641 u92 92),Z2347,Z2347⟩,(R u63 Z3273 63)⟩,⟨⟨Z506,(R Z5077 u86 86),Z506,Z506⟩,⟨Z1539,(R Z6492 u92 92),Z1539,Z1539⟩,(R Z2670 u20 20),Z3616⟩,⟨⟨Z721,(R (R (R Z5408 u48 48) u86 86) u112 112),Z721,Z721⟩,⟨Z1813,(R Z6943 u116 116),Z1813,Z1813⟩,(R u113 Z2955 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5716,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2168 106),(R (R Z7253 u18 18) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3208⟩,⟨⟨Z349,Z4920,Z349,Z349⟩,⟨(R Z1418 u20 20),(R (R (R Z6172 u18 18) u82 82) u83 83),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7724 u108 108) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3392⟩,⟨⟨Z568,(R (R Z5134 u48 48) u112 112),Z568,Z568⟩,⟨Z1606,(R Z6584 u108 108),Z1606,Z1606⟩,Z2750,Z3670⟩,⟨⟨(R u79 Z747 79),(R (R Z5495 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R (R Z7037 u18 18) u82 82) u83 83),Z1871,Z1871⟩,(R u106 Z3003 106),Z3895⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4715 u48 48) u112 112),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1280,(R (R Z5784 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2191,(R (R (R Z7286 u18 18) u82 82) u108 108),Z2191,Z2191⟩,Z3226⟩,⟨⟨(R u65 Z434 65),Z4969,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,(R (R Z6210 u18 18) u82 82),Z1495,Z1495⟩,(R u113 Z2531 113),Z3464⟩,⟨⟨(R u79 Z646 79),(R (R Z5187 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6672,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2815 63),Z3730⟩,⟨⟨(R u79 Z786 79),(R (R Z5538 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R (R (R Z7175 u18 18) u82 82) u83 83),Z1917,Z1917⟩,(R u127 Z3050 127),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4809 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,Z5866,Z1307,Z1307⟩,⟨Z2262,(R Z7411 u92 92),Z2262,Z2262⟩,(R u127 Z3252 127)⟩,⟨⟨Z486,Z5011,Z486,Z486⟩,⟨Z1512,(R (R Z6232 u18 18) u82 82),Z1512,Z1512⟩,(R u113 Z2572 113),Z3543⟩,⟨⟨Z695,(R Z5352 u86 86),Z695,Z695⟩,⟨Z1782,(R (R Z6904 u18 18) u82 82),Z1782,Z1782⟩,(R Z2881 u24 24),Z3823⟩,⟨⟨Z1025,Z5605,Z1025,Z1025⟩,⟨(R u102 Z1975 102),(R (R Z7200 u18 18) u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3096,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5671,Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R (R (R Z7236 u18 18) u82 82) u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3175⟩,⟨⟨(R u15 Z314 15),(R (R Z4899 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1390 u92 92),Z6120,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z7649 u92 92) u116 116),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5098 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1548 u86 86),Z6540,(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2700,Z3632⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,(R Z6973 u92 92),Z1818,Z1818⟩,Z2965,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4576 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5747 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2172 106),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3212⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4941 u86 86),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1469,(R (R Z6184 u18 18) u82 82),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7756 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨Z588,(R (R Z5144 u48 48) u112 112),Z588,Z588⟩,⟨(R Z1631 u24 24),Z6607,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2776 u38 38),Z3697⟩,⟨⟨(R u79 Z752 79),(R (R Z5505 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),(R (R Z7042 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u106 Z3007 106),Z3994⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4730,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1286,Z5825,Z1286,Z1286⟩,⟨Z2229,(R (R (R Z7290 u18 18) u82 82) u116 116),Z2229,Z2229⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z446 65),Z4978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1500,Z1500⟩,(R u113 Z2535 113),Z3503⟩,⟨⟨(R u79 Z657 79),Z5192,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1735 u38 38),(R (R Z6679 u108 108) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z2840 127),Z3746⟩,⟨⟨(R Z810 u112 112),(R (R Z5547 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1957 102),(R (R (R Z7180 u18 18) u82 82) u83 83),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3061 127),(R (R Z4106 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,Z4827,Z247,Z247⟩,⟨Z1324,(R (R Z5871 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2300,(R Z7439 u108 108),Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨(R u106 Z492 106),Z5020,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1516,(R (R Z6283 u83 83) u116 116),Z1516,Z1516⟩,Z2594,Z3563⟩,⟨⟨Z705,(R Z5362 u86 86),Z705,Z705⟩,⟨Z1789,(R (R Z6908 u18 18) u82 82),Z1789,Z1789⟩,Z2912,Z3830⟩,⟨⟨Z1064,Z5615,Z1064,Z1064⟩,⟨Z2015,(R (R Z7217 u18 18) u82 82),Z2015,Z2015⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),(R (R Z5698 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3196⟩,⟨⟨(R u79 Z331 79),Z4907,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1398,Z6139,Z1398,Z1398⟩,⟨(R u102 Z2382 102),(R (R Z7682 u92 92) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3318⟩,⟨⟨(R u79 Z545 79),(R (R Z5111 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6555,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨(R u15 Z737 15),(R (R Z5427 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1824 40),(R Z6981 u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2990 u42 42),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4680 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1259,Z5752,Z1259,Z1259⟩,⟨(R u106 Z2182 106),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3217⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4951 u86 86),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1479,(R (R Z6192 u18 18) u82 82),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z7767 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u68 Z593 68),Z5152,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1655 u92 92),Z6623,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u102 Z2787 102),Z3704⟩,⟨⟨Z758,Z5511,Z758,Z758⟩,⟨(R u102 Z1900 102),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u106 Z3011 106),Z4026⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1291,(R (R Z5834 u48 48) u112 112),Z1291,Z1291⟩,⟨(R Z2236 u108 108),(R (R Z7295 u83 83) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z452 65),Z4988,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,(R (R (R Z6223 u18 18) u82 82) u116 116),Z1504,Z1504⟩,(R u113 Z2540 113),Z3527⟩,⟨⟨Z669,(R Z5329 u86 86),Z669,Z669⟩,⟨(R u102 Z1750 102),Z6695,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 Z2849 127),Z3767⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5577 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),(R (R Z7189 u18 18) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3071,Z4138⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4847,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z6036 u18 18) u82 82),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2327,(R Z7567 u92 92),Z2327,Z2327⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z498 106),Z5050,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1520,Z6312,Z1520,Z1520⟩,(R u113 Z2632 113),Z3587⟩,⟨⟨Z711,(R Z5372 u86 86),Z711,Z711⟩,⟨Z1799,(R (R Z6915 u18 18) u82 82),Z1799,Z1799⟩,(R u49 Z2921 49),Z3847⟩,⟨⟨(R Z1071 u86 86),Z5646,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z7223 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3127 63),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25993 ok25993)
