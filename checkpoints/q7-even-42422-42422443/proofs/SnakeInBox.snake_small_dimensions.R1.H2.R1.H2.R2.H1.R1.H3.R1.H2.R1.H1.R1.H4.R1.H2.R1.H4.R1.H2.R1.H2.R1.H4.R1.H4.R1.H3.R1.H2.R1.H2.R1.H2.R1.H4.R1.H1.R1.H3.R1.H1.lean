import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s27972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 9150593952646429409308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843434513) (lf 120952655151160) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990184) (lf 11408965674) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2885787659) (lf 1116999919636250640) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 7600896323561772761134) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950553) (lf 9126969352) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950812216) (lf 118761349382226) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79724123619464) (lf 1008913531800387648) (lf 79724123619464) (lf 79724123619464)) (node (lf 102816351084699) (lf 122604673466376) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 118756651761676) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 1044956066809086012) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575436) (lf 9298023783451228373008) (lf 87971467575436) (lf 87971467575436)) (node (lf 7047159879) (lf 909832139095752740) (lf 7047159879) (lf 7047159879)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8264961092519480180776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 972885278027612228) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 491576) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 1116999920441557020) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7600923351756606799930) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057693) (lf 115457848393736) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 108856349261880) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891726479364) (lf 1008926176385433690) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723839311901) (lf 1004393985764278284) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 9002920912068589207564) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 9003074065242245660740) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 6346436651858344083484) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 1004410480183771174) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 972867685371543588) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9150593959243499175976) (lf 128104447385737) (lf 128104447385737)) (node (lf 134154915823812) (lf 1062958370959122502) (lf 134154915823812) (lf 134154915823812)) (node (lf 139104933028069) (lf 14496235580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 927836092177694764) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 8855446067257749012544) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353181) (lf 7453376393276635529224) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 111056043720760) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 8855139796094808195088) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922720) (lf 1062972117002059788) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 11140382740) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 972892974139195472) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 8264916049926136627228) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 1564732) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 8117459195324550135844) (lf 15906676909) (lf 15906676909)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9150449846254446313516) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 118760544075846) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 878307492667850806) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 9150566962934502342742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106390194929471083827036192) (lf 1044912086343385100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1139548161054703836) (lf 1099005860212703288) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361547) (lf 9297933711458680799248) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 122609640030228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161833) (lf 5369167892) (lf 7584161833) (lf 7584161833)) (lf 3277077)) (node (node (lf 417827) (lf 8043645193033766928412) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 15570821224) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 9003074047650059616292) (lf 16040943791) (lf 16040943791)) (lf 3227987)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 9298275991627431346204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192721) (lf 107764957872188) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 111062083518506) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 774708756574732316) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 8265069182209072152622) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825608357357961242) (lf 7453223270889304653832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 134154512400466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 963883583041880142) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 12818907144) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 891820483728162884) (lf 1958111) (lf 1958111))) (node (node (lf 120956816408716) (lf 8855364976076177129488) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436383241) (lf 945860936114782244) (lf 5436383241) (lf 5436383241)) (node (lf 16040960235) (lf 11006345252) (lf 16040960235) (lf 16040960235)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 9297996775047603634216) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564352197) (lf 1044942872669577284) (lf 14564352197) (lf 14564352197)) (node (lf 68727597867109) (lf 655416) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997286160605188) (lf 878301994170105896) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 9298023806540972556346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305051) (lf 129751499767816) (lf 15101305051) (lf 15101305051)) (node (lf 8255332443) (lf 127550328635448) (lf 8255332443) (lf 8255332443))) (node (node (lf 1243008891726479364) (lf 1117015863829921888) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516151) (lf 122604942196748) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1098955282677628940) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 1044943972181082182) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 7600815248872875294748) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 1099000915765919782) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 891802890870947876) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 7084369473998944649260) (lf 127554691563656) (lf 127554691563656)) (node (lf 48934106587207) (lf 1004418179181199434) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114405) (lf 16375513148) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 1458340) (lf 9298239982621621616704) (lf 1458340) (lf 1458340)) (node (lf 778327) (lf 8560181037701221892104) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 127550328799288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563942537) (lf 7600815242275805528080) (lf 14563942537) (lf 14563942537)) (node (lf 614467) (lf 122606686879764) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 491540) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 990910671452045392) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 7600842270470639566876) (lf 10805813393) (lf 10805813393)) (node (lf 15906611397) (lf 13289119814) (lf 15906611397) (lf 15906611397)) (node (lf 7584211051) (lf 7969903257133114802212) (lf 7584211051) (lf 7584211051)) (lf 3490121))) (node (node (node (lf 1140924423) (lf 107214597963811) (lf 1140924423) (lf 1140924423)) (node (lf 8633859947400709554314) (lf 8265105209906579554348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8120901719) (lf 1044953867785855064) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 1008913531129298998) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 9150666042126304673878) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 7453223273088327909388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 108857020432444) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 9297942718657935556624) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575865442498) (lf 129749620613140) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 107757508788244) (lf 132506789404841) (lf 132506789404841)) (lf 3490077)) (node (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 16376127604) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 11140726822) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 7084324435803647606824) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668770955282) (lf 118753631862844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 129753781469226) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 878301993364799516) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 7896071254737473241142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191345281055680184474) (lf 91268592222216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283609) (lf 134154915053656) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570207763) (lf 1117005970372755534) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026797) (lf 972852292678778888) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 945832893065134092) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 9002902928456405270596) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 9298122862643030704144) (lf 270351) (lf 270351)) (node (lf 7047159889) (lf 1044940127917113380) (lf 7047159889) (lf 7047159889)) (node (lf 16040943787) (lf 11006509092) (lf 16040943787) (lf 16040943787)) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 8855301938875533361192) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443400389) (lf 909835982755938374) (lf 16443400389) (lf 16443400389)) (node (lf 1675407238955417700) (lf 15570108472) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 95118293049483) (lf 981891932425502760) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550856883) (lf 9298239979323086733370) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 1044909887320424456) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 107757508788280) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 1135039060579942512) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 8560280119092047478796) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 8707854103567829532742) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 9297915703657241051164) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 1004410480452206634) (lf 14698504331) (lf 14698504331)) (node (lf 15906726061) (lf 7969876235535350530084) (lf 15906726061) (lf 15906726061)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 7600896322462261133356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215052822) (lf 1062972121162809418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072821) (lf 115461874925636) (lf 2072821) (lf 2072821))) (node (node (lf 5301723143) (lf 1135014320024813612) (lf 5301723143) (lf 5301723143)) (node (lf 1999012) (lf 8265123242996786741326) (lf 1999012) (lf 1999012)) (node (lf 1827031) (lf 738667307118788620) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 1062964968028782648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14496743560) (lf 9297915697060171284496) (lf 14496743560) (lf 14496743560)) (node (lf 1663171) (lf 14965735444) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 655380) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8707854110164899299410) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 9297978754052024352796) (lf 1581217) (lf 1581217)) (node (lf 129757137682628) (lf 1564752) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449960527) (lf 990882084149657636) (lf 7449960527) (lf 7449960527)) (lf 3293515))) (node (node (node (lf 9731907719) (lf 878294295977984016) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 8855419034664868462636) (lf 33538124898341) (lf 33538124898341)) (node (lf 16711885015) (lf 1099000919389798492) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 129755928952906) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907356971112272592904) (lf 878307492936286266) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1405189058262908968) (lf 9298167939321234718810) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 827459) (lf 8560027917512914272268) (lf 827459) (lf 827459)) (node (lf 115457138689183988937637950) (lf 115454224498748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 9150404794865009737744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1004396186398179364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1044946171204288532) (lf 136904835899561) (lf 136904835899561)) (lf 3522847)) (node (node (lf 88255274378863047984037892) (lf 9298086840443081441308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978770998050958) (lf 1004411580500721714) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312605488510992464) (lf 129753513033766) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3293529)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 8855211866882985787432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309248211) (lf 1004411581708681284) (lf 16309248211) (lf 16309248211)) (node (lf 16577880275) (lf 107764085456946) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 8265069186607118663734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284696) (lf 129757942218856) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013756563) (lf 1117010366271782998) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 76972189450252) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 1098955282677432332) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 8560262135479863541828) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 9150593946049359642640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098593296452) (lf 1099000915631702052) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 9224444023324234301610) (lf 127554355527716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 9298086847040151207976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443482309) (lf 972886377539240006) (lf 16443482309) (lf 16443482309)) (node (lf 16712114419) (lf 13288128572) (lf 16712114419) (lf 16712114419))) (node (node (lf 95117487743109) (lf 878297596391964716) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308986035) (lf 8043744292016778559552) (lf 16308986035) (lf 16308986035)) (node (lf 16980386013) (lf 7305793433487435923464) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 990900775847247928) (lf 16846250203) (lf 16846250203))) (node (node (lf 1499287) (lf 7084252365015470014480) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705601568) (lf 1004418175020449804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676901) (lf 882795691481792532) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 8560235117180634153034) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 12819251250) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517101) (lf 7453376408669798318116) (lf 16980517101) (lf 16980517101)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 9297996777246626889772) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571270) (lf 134155384815696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 129755526299716) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 927848737299611694) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 9298167932724164952142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537232) (lf 909804095509004300) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345131228) (lf 1044956066809086008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 7895981161854204739600) (lf 3959660571) (lf 3959660571)) (node (lf 1876165) (lf 111057050353684) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266164902) (lf 15570108436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 9003074076237361938520) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 8855274910680699322396) (lf 15101075617) (lf 15101075617)) (node (lf 1062970471896088716) (lf 14497079384) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 8560235096289913225252) (lf 16175194343) (lf 16175194343)) (lf 3457359))) (node (node (node (lf 11342585993) (lf 878304191582781456) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723179) (lf 9298167914032467279916) (lf 59927477723179) (lf 59927477723179)) (node (lf 16711885015) (lf 76974940848136) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 14764703824) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512712200) (lf 1116999922454822970) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 94905178124558541550665770) (lf 9298240000213807661152) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 9395732492) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 990907372917112892) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 7896071233846752313360) (lf 51131384569877) (lf 51131384569877)) (node (lf 4765294601) (lf 1004410480049553444) (lf 4765294601) (lf 4765294601)) (node (lf 1080992019110461608) (lf 129749620490260) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260709)) (node (node (lf 11342749829) (lf 8855419025868775440412) (lf 11342749829) (lf 11342749829)) (node (lf 7583965263) (lf 122608700391480) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 91264834306086) (lf 132507192107241) (lf 132507192107241)) (lf 3277149))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 129749620613176) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 11408998442) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 7600923345159537033262) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 909801896485748744) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 120960372670546) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87970662170764) (lf 1080971125838446656) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001260109995) (lf 738665112055087112) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 120955675049996) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 1098999263142838332) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084556) (lf 7896134284241535614992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047012361) (lf 1004413778584485924) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 747687703466000420) (lf 7315742795) (lf 7315742795)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3342701) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8855256902879259574312) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 1004421477313478724) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 13153894456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 1135014318951071772) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 8265006138411358617658) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846489067610) (lf 118756383326216) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615731) (lf 5369200696) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891726479364) (lf 1117012567442522202) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570745373) (lf 1004396184787566604) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 945832893065330700) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 7748542346939895201862) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 6715371533333206204444) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 1004411579695415334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 990882084149461028) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 9150666016837537234984) (lf 92919873962120) (lf 92919873962120)) (node (lf 134155184259268) (lf 1062972120894373958) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980582645) (lf 14764703804) (lf 16980582645) (lf 16980582645))) (node (node (lf 11610988677) (lf 927848737165393964) (lf 11610988677) (lf 11610988677)) (node (lf 133603213598867) (lf 9150593972437638709312) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 891787498379329544) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 972888576092618808) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 9297861653864642740240) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 1099000914021089292) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 11408850964) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 990907372917112912) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 8855211860285916020764) (lf 6509830161) (lf 6509830161)) (node (lf 15906611403) (lf 13154902084) (lf 15906611403) (lf 15906611403)) (node (lf 16980484269) (lf 8560181053094384680996) (lf 16980484269) (lf 16980484269)) (lf 3375433))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 9298023798844391161900) (lf 129205167022219) (lf 129205167022219)) (node (lf 1777753) (lf 1098993770618060882) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 120959567364166) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 927848737836482614) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161174) (lf 9298140915524447191126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564942040) (lf 90169349013516) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1153060609204256988) (lf 1099008059235991608) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550643867) (lf 7084333429808762830864) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 118753631862804) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 120952453529620) (lf 8121032745) (lf 8121032745)) (lf 3293461)) (node (node (lf 1351843) (lf 8265006121918684200988) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 15571083368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 11140530214) (lf 16040911055) (lf 16040911055)) (lf 3277139)))) (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 6420241649148895789096) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026216531) (lf 122608700391484) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 11409162282) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 774704902311346204) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 8265105211006091182126) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825608357357895706) (lf 738665111048454152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 120960775323736) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1543675923) (lf 981897981551394894) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078618) (lf 882780300131205128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 76969840934924) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 7969885260326791331908) (lf 1958079) (lf 1958079))) (node (node (lf 120957017759884) (lf 9150512881256066826256) (lf 120957017759884) (lf 120957017759884)) (node (lf 7047159877) (lf 1004418176631062564) (lf 7047159877) (lf 7047159877)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7600923341861002149928) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443449555) (lf 1062957277017636932) (lf 16443449555) (lf 16443449555)) (node (lf 13724936103172250681444) (lf 14093533240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720907) (lf 878307491728326696) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 8043744288718243676218) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 134149546344456) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 129749620326456) (lf 8255135803) (lf 8255135803))) (node (node (lf 151734483853316) (lf 1117015865977405536) (lf 151734483853316) (lf 151734483853316)) (node (lf 516143) (lf 76972189777932) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 8117513225325939146764) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 9002956972751445442630) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 7895963154052764991516) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 12819185706) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 90165322678308) (lf 16175177963) (lf 16175177963)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8855256905078282829868) (lf 1400875) (lf 1400875)) (node (lf 65426915254355) (lf 972888576562495562) (lf 65426915254355) (lf 65426915254355)) (node (lf 2040053) (lf 108864805060676) (lf 2040053) (lf 2040053))) (node (node (lf 3154255887) (lf 1008913530458210348) (lf 3154255887) (lf 3154255887)) (node (lf 1999026) (lf 9298276011418640646208) (lf 1999026) (lf 1999026)) (node (lf 778319) (lf 7748542312855034740744) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 129749620490296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10738647176) (lf 8264898028930557345808) (lf 10738647176) (lf 10738647176)) (node (lf 680003) (lf 122606955347988) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 13153894420) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 1098999263142838352) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 6863008536317934354460) (lf 12953329821) (lf 12953329821)) (node (lf 14832672909) (lf 14966898758) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 8560199067492894195748) (lf 7584211047) (lf 7584211047)) (lf 3162443))) (node (node (node (lf 1140924421) (lf 107215269134371) (lf 1140924421) (lf 1140924421)) (node (lf 8633913990596238000266) (lf 8855401020266358947884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8120967257) (lf 1062968266563772504) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 13556645962) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898509) (lf 1080971125167358006) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023607) (lf 9298276023513268551766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564909216) (lf 738667310071709708) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007711) (lf 945864778902454332) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 963883583311200390) (lf 129757338238996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 909835981346619412) (lf 136904835915945) (lf 136904835915945)) (lf 3522845)) (node (node (lf 1351717) (lf 8043708243428550230044) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 16375513183) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 7600833269868454576168) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698602707) (lf 129757338239036) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303820) (lf 8265006136212335362102) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675162) (lf 93467615510536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 127558113624156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 990866691188293640) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 972854491232010252) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 945863679390908484) (lf 8658067569) (lf 8658067569))) (node (node (lf 516129) (lf 8265123208911926280208) (lf 516129) (lf 516129)) (node (lf 5973352457) (lf 1062954526426628132) (lf 5973352457) (lf 5973352457)) (node (lf 16846250187) (lf 115459727441956) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 9298023796645367906344) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832836805) (lf 122608834707526) (lf 14832836805) (lf 14832836805)) (node (lf 1675407239156768868) (lf 15838576696) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10537246859) (lf 1008913530189774888) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 9298276008120105762874) (lf 12282388627) (lf 12282388627)) (node (lf 16980353243) (lf 882780298319200264) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 1044942872669356088) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1004413776973873164) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 9003001976861882023948) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 945866977925791818) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 6420241642551826022428) (lf 1564815) (lf 1564815)) (node (lf 15772246155) (lf 1044928579018416170) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 8560172045895129923620) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 8264979109117012951084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748167) (lf 1099000918181838922) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 118760409858116) (lf 2007269) (lf 2007269))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 9298140911126400680014) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 9395404812) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1098993765584617528) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118757994446984) (lf 6715389541134645952528) (lf 118757994446984) (lf 118757994446984)) (node (lf 1728707) (lf 107764957872148) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 14093533204) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 9003002015344788996178) (lf 3375377) (lf 3375377))) (node (node (lf 1843361) (lf 7084387479601361141788) (lf 1843361) (lf 1843361)) (node (lf 120959836651660) (lf 1826896) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927759) (lf 1044925280483409956) (lf 7449927759) (lf 7449927759)) (lf 3342667))) (node (node (node (lf 11342520455) (lf 878296495001272336) (lf 11342520455) (lf 11342520455)) (node (lf 24741897609229) (lf 9298140892434703007788) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777879) (lf 1099008066416705644) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 134153975529546) (lf 2039929) (lf 2039929))) (node (node (lf 10035389073414974177288) (lf 927848738104918074) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 9002749775282748817420) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 120952453726268) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 5436399685) (lf 12819136548) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803241) (lf 115454224498708) (lf 136905372803241) (lf 136905372803241)) (lf 3178789)) (node (node (lf 10773348921001831055364) (lf 8043744272225569259548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 1004418177570586674) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 891803990382542886) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 9150359772062875484200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698569875) (lf 909834883244310596) (lf 14698569875) (lf 14698569875)) (node (lf 16577880243) (lf 11946033202) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 8043744286519220420662) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057755) (lf 108860778528776) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933528) (lf 134155988795496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161240211) (lf 1117010368419266646) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 122604941901836) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 76971183144972) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 8560280149878373056580) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 9298167898639304491024) (lf 1319067) (lf 1319067)) (node (lf 12101532535098593296392) (lf 12819152934) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 8265105207707556298792) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269854691524) (lf 1004421477447696454) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549875) (lf 13556596796) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537279629) (lf 878301994438541356) (lf 10537279629) (lf 10537279629)) (node (lf 16308920467) (lf 8265105220901695832128) (lf 16308920467) (lf 16308920467)) (node (lf 15101304989) (lf 882780299124572168) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 1044943972181000248) (lf 16846250171) (lf 16846250171))) (node (node (lf 1761431) (lf 7600761199080276983824) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705568800) (lf 972854491702034444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 891802890870751252) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 9002956974950468698186) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 7600833263271384809500) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 516152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 891802891542118436) (lf 139104396091565) (lf 139104396091565)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 7600923344060025405484) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191327264458147414166) (lf 990907373118521426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896951) (lf 134153572876356) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 1008913530592428078) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 9150666037728258162766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106389051217826615441096736) (lf 76971182817292) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606975724) (lf 1062970465587003448) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107144219) (lf 8264916043329066860560) (lf 6107144219) (lf 6107144219)) (node (lf 1613957) (lf 122609103093780) (lf 1613957) (lf 1613957)) (node (lf 1908841) (lf 15838576660) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 9003056064037875679324) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 9150422815860589019164) (lf 303139) (lf 303139)) (node (lf 129757137633420) (lf 14496292952) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 8560280132286187012132) (lf 16175194319) (lf 16175194319)) (lf 3490127))) (node (node (node (lf 756683911430455428) (lf 878307490117713936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 9150666019036560490540) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711950553) (lf 7748263089678137262088) (lf 16711950553) (lf 16711950553)) (node (lf 66528305946681) (lf 15570108496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 79724190736521) (lf 927848738507571264) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 9298276029010826690656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 990910671452045372) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 8265006115321614434320) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973352519) (lf 891817740586237988) (lf 5973352519) (lf 5973352519)) (node (lf 1117020816129425576) (lf 1044950569250865172) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309861)) (node (node (lf 15369314469) (lf 9150566931048665137180) (lf 15369314469) (lf 15369314469)) (node (lf 5436465169) (lf 122608834625592) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 990883183661121574) (lf 141303419347177) (lf 141303419347177)) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 9150666010240467468316) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223377) (lf 129757338239032) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541480) (lf 107763548586026) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 878294296783290396) (lf 5033517067) (lf 5033517067)) (node (lf 95119232770189) (lf 7896071250339426730030) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398278219) (lf 74772159561736) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 127557442535506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87970662170760) (lf 1116999922857476160) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001260109979) (lf 1004392885984198664) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 1099005860212703292) (lf 2023647) (lf 2023647))) (node (node (lf 120957017759898) (lf 8043708236831480463376) (lf 120957017759898) (lf 120957017759898)) (node (lf 5973352517) (lf 105014366961700) (lf 5973352517) (lf 5973352517)) (node (lf 7315742763) (lf 93469494558756) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 9297978760649094119464) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 990899676335603775) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 13288128568) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605194) (lf 774711505823563816) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 8855301948771138011194) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567305453124927516) (lf 120955406614536) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615707) (lf 118753161871416) (lf 8389615707) (lf 8389615707))) (node (node (lf 151734483853330) (lf 1135026965952036954) (lf 151734483853330) (lf 151734483853330)) (node (lf 532543) (lf 12818939916) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 972854491232206860) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 8560199086184591867974) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 6862945485923151052828) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1004418176765280294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 1044925280483213348) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 9298275998224501112872) (lf 127554691580068) (lf 127554691580068)) (node (lf 134155184308420) (lf 1099000917913403462) (lf 134155184308420) (lf 134155184308420)) (node (lf 16980582645) (lf 15570108476) (lf 16980582645) (lf 16980582645))) (node (node (lf 11611119757) (lf 963877534184423468) (lf 11611119757) (lf 11611119757)) (node (lf 8929061901273685835922) (lf 9298167925027583557696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 7748524298456525225992) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 115454224498744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 6715371526736136437776) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 105014366601236) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 11945787412) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 1062964968028782672) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 9150359765465805717532) (lf 6510092321) (lf 6510092321)) (node (lf 14832722061) (lf 13154115652) (lf 14832722061) (lf 14832722061)) (node (lf 9298240007368016167084) (lf 9002902910864219226148) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 8265069181109560524844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510288983) (lf 1099000918718709842) (lf 6510288983) (lf 6510288983)) (node (lf 16712130775) (lf 127556637229126) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 963877534855512118) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220062870) (lf 8855446079352376918102) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1013431976714764448) (lf 738667308461096972) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056887) (lf 891820483057057852) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 7600842263873569800208) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 122610042732564) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 108856349261844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326229)) (node (node (lf 1368227) (lf 8855301932278463594524) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 15839256684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 11140562982) (lf 16040911023) (lf 16040911023)) (lf 3293523)))) (node (node (node (node (lf 286739) (lf 3162467) (lf 286739) (lf 286739)) (node (lf 96218610196615) (lf 6715389554328785485864) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512453668972421186) (lf 122609103093820) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 120957688315946) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 878296495806578716) (lf 13624254603) (lf 13624254603)) (node (lf 95119165653132) (lf 9297996782744185028662) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410684874907) (lf 7748371176069194350600) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456473) (lf 127557845188696) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 1008919577168183374) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998013082) (lf 1004411577682149384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 891789696731381772) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 8117459212916736180292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 9298086833846011674640) (lf 270363) (lf 270363)) (node (lf 5973254153) (lf 972867685841567780) (lf 5973254153) (lf 5973254153)) (node (lf 15906726091) (lf 108862657576996) (lf 15906726091) (lf 15906726091)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 7896071247040891846696) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832787653) (lf 1062972120760156228) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768882) (lf 14496235576) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 95117487743115) (lf 927848736896958504) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289668611578869858322) (lf 8265105217603160948794) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810651) (lf 882780298319167496) (lf 1810651) (lf 1810651)) (node (lf 16980599027) (lf 134148203708472) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1135030264486920288) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 122604942229516) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 8560235083095773691916) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 8560262136579375169606) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 8855193845887406506012) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 14966669354) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 7305793448880598712356) (lf 132507057873069) (lf 132507057873069)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 9150404810258172526636) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426781003799) (lf 990902975072010314) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 111063828348996) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 1116987276527599660) (lf 5301739535) (lf 5301739535)) (node (lf 16376021156) (lf 8265105228598277226574) (lf 16376021156) (lf 16376021156)) (node (lf 1843423) (lf 945830694042075144) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 134148203872312) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118757994446984) (lf 8855193839290336739344) (lf 118757994446984) (lf 118757994446984)) (node (lf 1614019) (lf 1564692) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 13288128532) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 1099008059235991632) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 7084369465202851627036) (lf 15100813469) (lf 15100813469)) (node (lf 15906414733) (lf 13557555274) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 945846087204864036) (lf 7584211023) (lf 7584211023)) (lf 3244363))) (node (node (node (lf 2751602697) (lf 138551552344099) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695749628042) (lf 9150548925446248644652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956297302) (lf 1099000919121363032) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781975) (lf 120959835799626) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 1116999922186387510) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136297) (lf 8855446081551400173658) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 7748371178268217606156) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1062958370958917692) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 7600878292670588829712) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 134155384815636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 1044943972181000212) (lf 136905372803301) (lf 136905372803301)) (lf 3359007)) (node (node (lf 10773096719422698307588) (lf 8265069172313467502620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1071978770998051014) (lf 122607492366386) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 120957419880486) (lf 62129722695761) (lf 62129722695761)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7895981175048344272936) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 134155384815676) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 909820588586516522) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 878307490923020316) (lf 13624369291) (lf 13624369291)) (node (lf 129753983254668) (lf 8855301946572114755638) (lf 129753983254668) (lf 129753983254668)) (node (lf 9224371956933029609626) (lf 9127264264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 129757136912476) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 1008923975214694486) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 1044909887320743944) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 990868890009927692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 1044942872669454404) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 9298140877041540218896) (lf 778273) (lf 778273)) (node (lf 7047094281) (lf 1062939679261450276) (lf 7047094281) (lf 7047094281)) (node (lf 16846250155) (lf 118758262374436) (lf 16846250155) (lf 16846250155)) (lf 3227955))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 8265069178910537269288) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443482329) (lf 945864779774967878) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028083) (lf 16375513144) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11610988683) (lf 1116999921246863400) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 8265069192104676802624) (lf 16308953267) (lf 16308953267)) (node (lf 14832853149) (lf 891787497708158984) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 909835981346619448) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 6346382602065745772560) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 122604942393356) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 9003056020057410568204) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 972888576092667978) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 6715389547731715719196) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 1062972119015325738) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 8707745998485074772004) (lf 16175177957) (lf 16175177957)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 8855274919476792344620) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415303) (lf 122609640030288) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 120959433146436) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 878304193596047406) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 8855446074954330406990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 76969572204556) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1044953867785797688) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14496825480) (lf 7084324422609508073488) (lf 14496825480) (lf 14496825480)) (node (lf 1613893) (lf 122608700391444) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 14496235540) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 9003056058540317540434) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 7600896313666168111132) (lf 12953329809) (lf 12953329809)) (node (lf 129755929673868) (lf 14094426194) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 1062939679261327396) (lf 7449731119) (lf 7449731119)) (lf 3359055))) (node (node (node (lf 9731907717) (lf 878297594512916496) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964965) (lf 8855446056262632734764) (lf 59926403964965) (lf 59926403964965)) (node (lf 136904298930391) (lf 630578715964833800) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440295481) (lf 14093533264) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10035389081661512728588) (lf 963877535123947578) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33539064487979) (lf 9298276025712291807322) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 93467883945996) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 129749620490300) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 9297996761853464100880) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973270597) (lf 14966620196) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465828) (lf 120952453726228) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 8265105201110486532124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 1062972119552196658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 91264834273318) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9297933724652820332584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309182611) (lf 945863680263340100) (lf 16309182611) (lf 16309182611)) (node (lf 16846315731) (lf 127555295051826) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 1008913529384468508) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 9150548930943806783542) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555816989) (lf 111059801817096) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186392) (lf 134156257230956) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 35738221912093) (lf 860277698176778252) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 882782498147827724) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 8707854102468317904964) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 12101532535098593280008) (lf 1004400584578973734) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 68727060930605) (lf 134151425392676) (lf 68727060930605) (lf 68727060930605)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 9150548923247225389096) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960776290500) (lf 990900776048754758) (lf 120960776290500) (lf 120960776290500)) (node (lf 16980549875) (lf 655420) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611021453) (lf 878304193461829676) (lf 11611021453) (lf 11611021453)) (node (lf 102816619585683) (lf 9150548936441364922432) (lf 102816619585683) (lf 102816619585683)) (node (lf 2072797) (lf 8117450172732132589576) (lf 2072797) (lf 2072797)) (node (lf 16846119099) (lf 1062958370958917688) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 8043483056850111528976) (lf 12282159251) (lf 12282159251)) (node (lf 12953567392) (lf 990868890211549196) (lf 12953567392) (lf 12953567392)) (node (lf 16443547813) (lf 90165322481684) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9003002010946742485066) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 7895981168451274506268) (lf 4362346525) (lf 4362346525)) (node (lf 14832722117) (lf 1564728) (lf 14832722117) (lf 14832722117)) (node (lf 16175177901) (lf 7748524313849688014884) (lf 16175177901) (lf 16175177901)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 8265006130714777223212) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061571222) (lf 1044950569250971730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 13288210502) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 1116999921649516590) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 9298239990318203011150) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 945832893064839180) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975708) (lf 1098999263142838328) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 8855211853688846254096) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 14965932052) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 16375513108) (lf 8121098345) (lf 8121098345)) (node (lf 3195157) (lf 9003074078436385194076) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 14765514844) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 8707854084876131860516) (lf 16175194287) (lf 16175194287)) (lf 3539279))) (node (node (node (lf 1138699) (lf 981891930814890000) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 9298239971626505338924) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843417) (lf 9002641686692668473352) (lf 1843417) (lf 1843417)) (node (lf 66527500640313) (lf 15838576720) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88520417976457) (lf 963877535526600768) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550600218) (lf 9298276037806919712880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 9395896332) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 1044953867785797692) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 8855301925681393827856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047094343) (lf 891802892548751396) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465768) (lf 1044956066809085972) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326245)) (node (node (lf 11611185285) (lf 9298140883638609985564) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192783) (lf 14965932088) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 990883183661285414) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 9298239962830412316700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965201) (lf 134155384815672) (lf 7583965201) (lf 7583965201)) (node (lf 140753663525096) (lf 108863060230186) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9597722763) (lf 774704900767768604) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 8265006131814288850990) (lf 130303739125925) (lf 130303739125925)) (node (lf 67626072694859) (lf 90169080578056) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 129756465823826) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970662154376) (lf 1135014321366990912) (lf 87970662154376) (lf 87970662154376)) (node (lf 855786745484361882) (lf 1004393985495842824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 7453376426261984362564) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 8265069165716397735952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047094341) (lf 122606553006116) (lf 7047094341) (lf 7047094341)) (node (lf 7181262891) (lf 11006312484) (lf 7181262891) (lf 7181262891)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 7084387486198430908456) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832836819) (lf 990899676537126980) (lf 14832836819) (lf 14832836819)) (node (lf 68727597867123) (lf 13556596792) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652997285959254020) (lf 878297596123529256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 9150449853951027707962) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846287716380) (lf 127552476479496) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615675) (lf 120952453562424) (lf 8389615675) (lf 8389615675))) (node (node (lf 151734014066692) (lf 1080987068958376032) (lf 151734014066692) (lf 151734014066692)) (node (lf 516155) (lf 14966423564) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 990868890010124300) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 972886377069412422) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 7084306414808068325404) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 1062972118746890278) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 1062939679261130788) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 6863008545114027376684) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 15838576700) (lf 16712114405) (lf 16712114405))) (node (node (lf 6346382602072256233604) (lf 981891932693938220) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443138213) (lf 9150666030031676768320) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 8117459179931387346952) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 120952453726264) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14563860617) (lf 7084306408210998558736) (lf 14563860617) (lf 14563860617)) (node (lf 581699) (lf 122606552645652) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 458772) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1098993765584617552) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 9297933718055750565916) (lf 1319069) (lf 1319069)) (node (lf 15906463885) (lf 14966882372) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 909817290051633188) (lf 1957999) (lf 1957999)) (lf 3457353))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 8855364991469339918380) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 66526963769431) (lf 990910671653404760) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 129755660517446) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 981891933365026870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 9298167937122211463254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191840) (lf 7231862344203410636812) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056879) (lf 107757508788284) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 12550627475) (lf 12550627475)) (node (lf 127007486173319) (lf 127550328922132) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803303) (lf 5369200660) (lf 136905372803303) (lf 136905372803303)) (lf 3391773)) (node (node (lf 1400995) (lf 9150449837458353291292) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 15839518828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 107763280150566) (lf 16040714415) (lf 16040714415)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 6862963506918730334248) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512451469747699730) (lf 122609640030268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 127554758180906) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303844) (lf 7600923349557583544374) (lf 129753983303844) (lf 129753983303844)) (node (lf 9224371956933029675210) (lf 8117306057544056471560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 129756868477016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 1008919579315667022) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 945830694914506760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 76971183112204) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 8560181070686570725444) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 8265105194513416765456) (lf 270359) (lf 270359)) (node (lf 7046995977) (lf 1004423674189283364) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 111061680865316) (lf 15906726059) (lf 15906726059)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482323) (lf 1098986074036666436) (lf 16443482323) (lf 16443482323)) (node (lf 1675405039932162148) (lf 14764703800) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731940491) (lf 963877533915988008) (lf 9731940491) (lf 9731940491)) (node (lf 11289920813158002606098) (lf 9298167921729048674362) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 891787497708126216) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 891820483057057848) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 1117024662070427760) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 882810539720867852) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 9002956940865608237068) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 9002983994349209714758) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 882810541734133802) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 882795692287361060) (lf 16980484331) (lf 16980484331)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 25841543503883) (lf 7084387488397454164012) (lf 25841543503883) (lf 25841543503883)) (node (lf 103367511432038939215151174) (lf 1062960569982378058) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 13153992772) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 1116999921515298860) (lf 5301723147) (lf 5301723147)) (node (lf 16376021156) (lf 8855401038958056620110) (lf 16376021156) (lf 16376021156)) (node (lf 1827035) (lf 1044909887320621064) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 990907372917112888) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14496825494) (lf 9150341744470226436112) (lf 14496825494) (lf 14496825494)) (node (lf 1630403) (lf 1826836) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 13556596756) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 8560280157574954451026) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 9150404801462079504412) (lf 1319057) (lf 1319057)) (node (lf 15906611341) (lf 14966931530) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 972867685371740196) (lf 7584210991) (lf 7584210991)) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 15101272279) (lf 1062970465587028060) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 127556905664586) (lf 16577781943) (lf 16577781943))) (node (node (lf 44532435656717) (lf 1135014320695902262) (lf 44532435656717) (lf 44532435656717)) (node (lf 66524816023593) (lf 9150593986731289870426) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 8117306059743079727116) (lf 942181) (lf 942181)) (node (lf 974943) (lf 1062960569982206012) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 8264961079325340647440) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 860280998322323492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 111056043720724) (lf 132506789388457) (lf 132506789388457)) (lf 3440927)) (node (node (lf 10773348923201055662114) (lf 8855364982673246896156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 999912930287337614) (lf 1004410480989077554) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 127554489745446) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 8264916056523206393896) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430134419) (lf 891820484734795844) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 990885382684540970) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 927848736091652124) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 9298023804341949300790) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 9127297032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 134155183489116) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 14161207443) (lf 14161207443)) (node (lf 33539064438813) (lf 1062924286098661384) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1044912086343680012) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 8117513256112264724548) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 8855446040869469945872) (lf 188431) (lf 188431)) (node (lf 7047159817) (lf 1062972118612672548) (lf 7047159817) (lf 7047159817)) (node (lf 15772246187) (lf 120957285662756) (lf 15772246187) (lf 15772246187)) (lf 3309875))) (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 8855364989270316662824) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443449541) (lf 1004418178912763974) (lf 16443449541) (lf 16443449541)) (node (lf 16712114419) (lf 13153894460) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720901) (lf 1135014319756378152) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550824083) (lf 9298086860234290741312) (lf 12550824083) (lf 12550824083)) (node (lf 1843421) (lf 74772159889416) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 108857020432440) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 6862891436130552741904) (lf 1237127) (lf 1237127)) (node (lf 96718788228421268288241696) (lf 945832893937762316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 11006148628) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 990902974870585418) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 6862963500321660567580) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1099000916034355242) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057823917) (lf 9002893903664964468772) (lf 132507057823917) (lf 132507057823917)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 9150422824656682041388) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441649815) (lf 122610042732624) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 127556503011396) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 878307492130979886) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 9150593980134220103758) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555800657) (lf 882782497342128140) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664527069) (lf 1062968266563715128) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 7600833256674315042832) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 122608834625556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 14764703764) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 9003074072938827055186) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 129757137682572) (lf 14966997074) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194347) (lf 1098968476817162276) (lf 16175194347) (lf 16175194347)) (lf 3440975))) (node (node (node (lf 11342520453) (lf 878301992559493136) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898317) (lf 9150593961442522431532) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101272279) (lf 6051162634893771505672) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 14496235600) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728584) (lf 1008913531397734458) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 67624059232299) (lf 9150666047623862812768) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 9395699724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 134148203872316) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 7600923328666862616592) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047012421) (lf 882810541331480612) (lf 7047012421) (lf 7047012421)) (node (lf 9150666052579048063144) (lf 127550328799252) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227941)) (node (node (lf 11611218085) (lf 9298122869240100470812) (lf 11611218085) (lf 11611218085)) (node (lf 6510223439) (lf 107764957872184) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132188991568) (lf 1062940778772758566) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 7600842277067709333544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 1004418178778546244) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 129754318340146) (lf 16846315699) (lf 16846315699))) (node (node (lf 80999653353768227677749252) (lf 1080971123422527516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 9150593966940080570422) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 9127460872) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968664) (lf 972875381953134642) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 945853788618670227) (lf 1008926174237950042) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723839311917) (lf 1004392886252634124) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 7748542315054057996300) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 8707908145663846449220) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 9298275985030361579536) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 122606687027238) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 891802890870915108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 8855446054063609479208) (lf 128104447402121) (lf 128104447402121)) (node (lf 134155184308434) (lf 1044943972181205062) (lf 134155184308434) (lf 134155184308434)) (node (lf 2007283) (lf 14093533244) (lf 2007283) (lf 2007283))) (node (node (lf 95118293049477) (lf 878307491996762156) (lf 95118293049477) (lf 95118293049477)) (node (lf 133603213631667) (lf 9298140903429819285568) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810589) (lf 8560172030501967134728) (lf 1810589) (lf 1810589)) (node (lf 9298289549712696230074) (lf 1098987168514752568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 8264843985735028801552) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922720) (lf 1062926485121916940) (lf 140750441922720) (lf 140750441922720)) (node (lf 15369543845) (lf 1044925280483049492) (lf 15369543845) (lf 15369543845)) (node (lf 3260675) (lf 9003056054142271029322) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 8043555121041219354652) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 1826872) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 7969885242734605287460) (lf 16980484325) (lf 16980484325)) (lf 3260743))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 129204227498123) (lf 8855301941074556616748) (lf 129204227498123) (lf 129204227498123)) (node (lf 9076798002144061472918) (lf 1062964968028889170) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 115462009143366) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 1135014320159031342) (lf 13892706443) (lf 13892706443)) (node (lf 855784546461073558) (lf 8265123247394833252438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106390194929471084095471648) (lf 990868890009632780) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606910172) (lf 1062977062656868408) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361555) (lf 9150359758868735950864) (lf 10537361555) (lf 10537361555)) (node (lf 5839118407) (lf 115455096930324) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642281) (lf 4026990612) (lf 66528037642281) (lf 66528037642281)) (lf 3227925)) (node (node (lf 352291) (lf 7600923335263932383260) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 14967079004) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 8707908128071660404772) (lf 16040943823) (lf 16040943823)) (lf 3162451))) (node (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 9298276000423524368428) (lf 59927477723173) (lf 59927477723173)) (node (lf 2040025) (lf 738665108095533064) (lf 2040025) (lf 2040025)) (node (lf 113643749955258445950943320) (lf 16375513168) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 720655664502898824) (lf 981891934036115520) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124557991190806554) (lf 74773166194696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 1098997064119550012) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 9150449830861283524624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436399625) (lf 1004411579561197604) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621449384) (lf 1062970465587003412) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162407)) (node (node (lf 15369347237) (lf 8855446047466539712540) (lf 15369347237) (lf 15369347237)) (node (lf 53331750412305) (lf 122609640030264) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837160) (lf 1062940778772955174) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p27972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137626284dc89b3131426c44db898a136a81ec1c5207940c61979030a01f07948074ff789a23fda804c1e72011401619790049fe3070c7f84fd38e463f4a7d5c5871f553fb63108fec9f630d147d84fb58a4a3ed27ecc4cf1fb13e661998f98854b0ccc15243f589a60fd2132c1e704c909a60f3826884cf079c133448f899e123a1ddc35107750fbe26983ee87db134c1f643f389a60fca170c33105c10b9619882e485cf0cc4173430f865e0c3a184c32f06110c1e1978306843f079410f421b83ca086a110c1e5044109ae0f3826a884b0d4c212421983ca08621b7c34f06dd1186268846088bf134422f445d89a2117216fc33105bd0b8e19882e2858b07a4162426d83ce09b21b6c34f06d90da61a7836886d70d3c1b5445989a2116222dc4d108b50cf6196833c89cf133427350198bb63dca24bc4cf092d124e26784928923133c2484495899e1252272c4cd09c9138e26684e289d313342744371869e0dc280bc53920313fee0f38ffa8a27144c80b4fa989a23ea27d9c3311f6541462ee8604a09f041402d821ca09b3dec0a747638ffa1d8c0934785908e1e123f7c8090fdd1e6e423879aa09717742ff5049839e0412823c781107541162d485b30a290dc6031855706e1410e07080dd00514106283801f043940fe198866702720b8a81ec4c50e46137281dcd571c8605d46815039866603647cc503782da03540db50358a5a15ea0bec1bf101605f43b5c7b30ed540760e2901ca067073c0a550318d660c22270c4c509c140be2a6857aa05b17642eb8514a0570cc409c82dea053200c422c8471089409e2a685768eab14fc3aa50258dea1bf436c501ba0362282811ca5713ce276c18889c4a04305840588180a03f1c9c2dd86daa03b131439184dd1fae3dc280dc905062623e2804c3510b2e145252bd00914c20c4c52b5019808e0a2c10050178a0e007c10f430b865e0c2a3c6c19b034a052a128c585010213dc12888150f4e1e3280ac1a30362052a809d00b2023071c0d28184a01f015c10f500d8aaa154438642af83c20aba805c1c70295402618b831d154d401e1418ce2a00b1acc185418b8e4e062a801c13905c940061a7854b06d9209e0f2854d04350cfe19681d1067d1e3e413878e9fff032c14e430d865e0c327fec32f0d660c327fdc597012e09aa154c33305513fe619681cb06793cb667a8cf904f2341a78cc2a50bcb17942f085149e173cb478c83831e153cb61c783791e593fde09d845c9f57077c04282529eeb148c1ab47bb8ffa1eea0a9c19b034a054a3c5c11100763eac3c4cfa1024d1e063fe87628ecb1e9c3b2475580960802179c5030a0a1afa097c5571ee900b620481c30e3e13142e7832b01960bcc3ff880510be20b43b6878f10ba1d54415829b053a03d407b85f30bea092c2a1804f010200b42c2851904a61e2c3c487fd107e1d0c4078781001e13dc104812f0cb6066437881570d420c327fac73703b20d0214dc5cf0656032c14d4ff38e560d0219cc715064a071418f83389fe3131438f840909bd3fbe0ea83409f1714847c54f218a4a16140ef80811f6a09443c387729b6f041c3ad47939fbe1c9438644eb8e6e13aa083c84f0f250406083819f020113ae26681d909d505560aa85290a4a3c820aacdb50a4236da0a8c151033a05527f6c11d08490b6619482d89fd714cc1004fd3864a3f4a7f4c0291efa0b041714fe78a660a147f2c04704013f8e42f878e8ecf215c3b34fe18276054a7efc6af0d5a14527eecd911bd2089c64f420183c6080210ec1e504393dd60f28f748917056c2454fdb8b9e17d21f8c4d301ca0fc27ecc6b50832124a7ebc7af100f20244034fd586520ba47e9c1c506753f4619786bb0317175c38641898312066c0c54fc589ee3f142d248518a3e07ca3a3c8510e8d3f3e2ee86028d3f09fc0fa469b8d3e1bd434d4fcd8e4e1b627e5c81d0eed3f262cf84f50c613f1e27b8fc59036213c4064fc38d8618c27dac1db006e3ed27e0c5830b413efe0e8814e9f7b071c0a74fbb8b4a3ee63db881d907e20727dbc6c50c611d063a088390c613ed614081f49f6719c40a282e29f63149c01e83569f5f17ec2fc870c9f5b04440944fab8a5207d27d4c671028a11727d3c1bf033213743b6885f0ffd3e961a5860b022210427d1c1291f431de43b0c8250ec11f2e3e5884f0e913e7e344868f0e193e762ed86029f37067c0ce82a90e060b927ccc5dd0551181e04580c68b4f133427545a38d1a1a5438644ed8b4e13b42d146018c021bdc3034f898b061692371c793109e20ca1f8c5e707e10a9e19982a68dc31b8437986e2800f001c0018f889f2f04e40a54f9589a60fc27c9c6f10bea2174413c85f104d3e464198f8f909e1f2a7c6c3cd1ba91e1e42787869f171b142d24817827606da3f1c7410fc51cf639e88169f13160c1d24f878b4a1f463e5884f10350a8e19982a28e8b1d143e8477f909e1dfa7c2c83f0f113e0e4028f81905a1d527bfc13f028600a27bec141027a00a27bdc137026a00a21a0c32d06813de606580f69eef180c29686049eeb018c10f4f73899e0ea41f84f71864a0ce27b7ccf5050238427b6cce31b3609ec6c24f6b850234220f8c1db03e13da637d86f302c60c2a7b3ce470bda39127b2c05b00be06da7b1c28304f233d27b0c27904fe36127afc1c5066d) (ReplayFast.packedGroup 6 0x12744e349bf893612844df50618abe4182575c46b08ca2b8424d8aeaa287051423051418d4a3f527b5cd9d1ed63a7208bc11b022e06da89fcca906f2399a89ec163030144ee1978163036d2b6e0b1830c9317262c1fd840715b5262e4ce83f9131544e637986b70d763ddc28a50eb84d2177c87551378bce03941f9513584e62dca899cd8919f209cc7015131811644be2c78268a0e70714839512d8afe2b5e4cc83fb15ad15fe20283f7131515f62be84f90afd44ae7c180f4a2530104063512788261172892c04f0411445e2f39116a2471a9436851218fb2201288fc13b08bd447626e8fc30d9d3f5638a8fd4a237410c1545115a22a104c37e8492a2330d4c1a88490a22f039415450af82c606127afc4bf034a04dc09a9081215e3d7a88ac413092211741d88f7ea2270fc47fd9054a2230ec40b68494a09b054403b904ca1af17343a987570faa20bc86b510f8752441a859d0b30fad44360b481b6a2171cdc274510988e6117a883c6f30dee441624a9103834e3e5287cc3410dea1bdc87c476b8ed605fa880c4b709d143fe12b82a6a1fb0c9c3d1874305f604b415582e2a1f7069c24a50f784160a94151870321ed43e610582a921ef06b417250f588263ea2879c55700c60dba878c41306dd41560729054a19f0cbc86750ef9f861372876c1a7020943ae2cb8f94a1d316ec30150e78272053a837c1c520dd439606a8102a1c73dc40bf87690f5d438606680f4a1bf1c9c2dd8fcea1bb04ec2304fef8e6a3fba85dc1592175436e0af8161005143660b381b6a1770c6c85d50d787ce0e042fa4ff383aa3fca86ac56100da400a869c1631ff9432e2e780cb0ffe20147f18f8110560a6c86580f48dbf1bd437e86de8ea31d4441150d18cd21c32867c6b70616186e30d870ca19b1cd41a050cb84f617ca864c7af100e1382849c1632125431e35d830ca18b104c24986fd08b9430e19087171ee10e6e3e2839aa183032c07a50bf89421c5426f472b8e560cfa85ec80510563e043ff8fe30196173c7ed8847045e03da849c25521261bfc18650bb8d4e0bf285cc58f04cd205e26888169f4f1ccc7d350b78e6a18123d4c8390f5142d620d8028a1671fac228508582ca4212858d0650be542be0608182a15b1ca425c9066a1570a8c15485e104d542a67c184e0a14f06b40a550a59efa0b92851c0d307cd428635e8496817316dc28a40ad817202b4014509f88ca0d7c32f813308a142762de860081ff01e40e780fea13704e417150978d6e425a84cc0d70209425e0b382c3061d425606c909384aa0a9a3b5c76b10b5424602b821ca11f176c06d8f9d02060f1c7ca4fd59faa137a846c54d0439422e83b8f70a11312e42744fa7839a3e9a843c54b07d9401e2ed80db0c0a3ddc80383f2a10b0ea424a50838a4a0a047da8fcb0b4942060e38182a0ff02ec081507d82de1af424a45f78e06117a2f8c5f70dce17c283dc1bd0e423dc283cc0db020541de3ab87aea0eb036415350738e463dc2838c0d920ad41be3918f711fae137a836c52f0af541ae41585f4a0d317341af83e6a0cf075c2745065a0ba1382831c35f07353e6e7cd807aa0c317342fa505f89be4176403882ea0b720c407b505981b2095482bc5dd054d41562f382a6a0a7074c27450378a62401e2a5857aa00703dc41885f49fff14cc8174fe98fc61ee27eac6d11f8720e44004fa7897613a20e5c1cb06813e6e0298055036d003e007876e90631d644184f758bb60fca7afc0b300513c8606680f69e33362c2938d9c90cf1c5425084dc90cb177415247a58f4a202a128c6cf0a421b42016c32f0059077e0ef825090c70cc47f44861898a3e9a42fc3312005215e1998f1890ab14847e14851899e40da0c5c6af0315213e13f9006908f0cac7ff478b83b61e2a1a2c3451ee920fe1408f20905b1cd4301448b898e122a404c1a11f351ff60ed88508feb1c8c7ea42ad83c20ab20f6c1db03d90cee192833a84a7077c12947b383823de226fc4c509bd0b6e19482da84130774104420783ba081a14ec32b05390a661958298874b0d241d242f9864e0be20f9c1db03e507be0ed81ee83eb076c0fa440f864a3d7a19bc325066d0d5e1a2835686970d2c2074361868e0d82206c34b08190f9626583e483331ecc0cc47b18f661ec23d2c7b30f491e463d987908eb31ecc3ac476990121da23edc8090fb51f2640487f48eaf20243ab47a790121f223bec7a70ef91d463d38750801f1ff400747fb8ffa1fea3f8c7fd0fe11d3e3fe874e8fcb1ff43f2482b905a20aa3ecc82d0fb11f1e41687c68fd7211c3f547c5908e1f1241cc85710a9204642f88108e87217c3a147f390be1fca3f4c85f0fd11f5642f87d48f47217c3d1479990be1e62412c82510711fe641287f88f3f20943cf47f7907e1fda3e6c83f0f991d2e41f874a901b213c406473b909e1cea3efc84f0fbd1bc643186f090bb219c378481590ca1bc2409c8610de1204642e86f089ef204427b480f901e13da406c80d09ed1dc640a84f68edf204c27b41998ee206623b6c76f03311d0e3b68198801f1d0c007473f8e7e003a39dc73b001d1a7e0ed85210d3d0bfe19382fe85f70c9c17d42fd864e0bf2244c4c70911113e264844e88a3132422843e389960f8a1f3c4cb07cd0e8e1a483a2874f0d241d343a186920e82208c34b0821)) (q (ReplayFast.packedGroup 6 0x10dc0a6521b97962c1c1c7920f89a2134c9074b9d8222043c90f921b0c422e72910cfa12341487e26884cf02120444212921a9fdb1344267860b0c1a486c7f68b9d89a2134c5ce521d82f21b1c8a25181a30207ca5cecbf106e22e7290dc4d109a62e941b88c36960f13442698b0d06e22c1a5cfc4d109a62fec1b88b9e98e3022c13448198c5e20642b24b23964647fc5994c1598e631c43648c14a43331442428c6095e72bcc503521795f20fdc56e521584ee05ec053462b8d8618aa909c60b0c5d2bce579849d15f12eb68ff8bac976b0a041398bb49797481c5e552118b1e09aa854c1c50e460cec7eb903c96032f8c5ae837d16ae481c1ca8b008edf0df462b474587fe03340e190a901ed00362428349238e1f3c3a287e30ede0034208520f97420dc460c473f869230ac089873ea41b13442698ba906e23112905c49b0c6547e62c785c49857121461548138cfe211440951458c1647e47d64af1a28a2bc24f5c4cf09a60f7c24289ea8e7f1f8c39f5209a0521a12903c4d109a647b2902c7410f71480e053874d0ec204aa900c50b084947fe26784d323fb025c2cb83ba963b00f458e40d18032031a067c0cf01a21cea8fdc4d1099e47ba8eac03f23a947e68238630a3ef0b8c17282b523eb084c28a51f3a3de110a8f8c7ad067541ae38f84091fe2417682e85f48f5b41ac3d64819904a20628f7c3531fd947b602c836aa3d71af40b7830ca3d3160c2d0c5230b41479e0f281e304894796396869c840f014410351e389ea10428d5cfb50106160c8d551db84fa476a8f0c12908221f7c3ad51df81420e8c1ff84a4a3bb05d47d646b18d62123a8edc1751f4607d28ecc2690a0608728ebc0830b060e928e9cfb702ea20ec3c08fac96df2dbc3f351d18f123ed28e5c6fd0dea193e32786daa28719c48a14f878106160c7c383a4a353096c0b58306a34b1dec3dd803f0a560d5a7dccbc316e614ac01f91a50a563ee2871c337175e1a02631c5290c1a07cc15781070ee530be0de90e29857044c6154c098a5600fc6044c2b8c1e1042604d1a503e92fde2c285a4975f1ec44264b93904a207a52cc32114b12e4609487610f720d5a5c4c527007a2e243de83569713043c5b74b81890a10423b1c10f007a1d8a5bdc54b23512cbe27982ae89e32cbc2788b7296ef1ef45b7c765024d295e8eb88210b4913c65b78a5709e2467c5e18b4d17aa2f047db91d710752dbe1638be894af0b1c5f48bc317ca13c452b8b2496a71dfc1034a57a33e295a5a2c03d02222c7609387610f723ec252bcbbd17820a2c80b8625065e1bec383832d169a2f5401e860b0222465c120869717c219e452b862f208e04a2278c4f10a4e2f0a278cb2f233e0cbc1988b5317d2185c16282c702122e245a2803d0a3a148c27784f11736077419783310c2e0b1400d82c717222c745c991cb16de049c3ad87df0696111c1e38b81010a1cec028918316f52d4e5bb82c7185d2cbe5cd91d10a5614a42928b2f1856472c5fb8c0916a62ebc112803b18c609c43c491769f7300fc7dc81f2a39f00fc8e74fb9a3a62e6a2d0c3571f7216828e8cbbd17862e6c01f91d098c7042463151d78f763ec28ead1a503e13eae2c285a506363eaa7dbc60b1f6d474e1128bbca3a308948e7d1a503e5473633c862ea34b46943bd51cb865e0ccc2c791b8a3930a040f851c7810612141d351c183de46c67e585a097372e6c8e091b117920df45e851c5821e049a8e0d1c117c1470e0888126a3830cc45cd8333104e08fc8cb51ad8d8646b28dfc50b04d946f6349857498c704441978331233e0b1430b8c62a3770a1c8ca51b9811609b28dbc597012e09b28dac587074946260879188a3671f943bd51b186620ccc8d7c55700c608828d6c52503ea3f2c7c451ab8ee61dec3bb8f8f0e9e20741d280a3080216828d4c453234f01641b751a58f760d5a8d1c77b0e9e029a8d0c03b024d467e1978331233b047431082c4a33707b48c780a2a3331e4442e5197835e06840a5518d865e0ccc8c65195865e0ccc85c4797a08e049a3b1c2af0ec61e5a8c9c127208e18ba8c8c081014d463e3a58776a31b022c132518b807646260938fa10ff9461e0888529230b00ec0938fa103e5460e2a5836ea30320943bc517f9f06455a485c3310666015c10c4327864e1a9c40848f383ce079415242ff91e6242c355815d05fd45f639a833ea2f71cb42b985fe8c37187c30d46d18d4e1b428bcc2bb023e185416650ff8052410c87f5177807607b2833c73320cd45d615382a904b2083c28a517383a604ec27386f508bd45c632b84690cfd45be2e784070be945b60eb916b8e66169a8b4c19f1f291fb639d875b024d1fa637a87030bfd1f66048808707a9061e05d81c9030d1b9e06687ed0fd21f643ff83e70dce455a8b3c1d1067945960b786bd0925458e39286430d31447638a911ca2c3035406b8028a2bf05840af915d80ea01c4014508983a61ca48445077a0ee0cea885c1590d4e0bea0ecc1d92215456e38a849b09bd456639785a6a1c3070c1ff90e0a2af070c20284e0a2ab12840bf47718efa1dc2378c82b0de1454e1188d98a2a3366c1198e98a29f325471882351b0d45367be802905660b8a8a5c2b706154526215846083ab075419e514788060fdc4f7514588062bca539cd05050236624dfc9bf14e6) (ReplayFast.packedGroup 6 0xae49265301890245b297ec3f706be4bf427052ff8a8e15e2880c1d322014bf689090a2a5f7101495552f98bb2176c3818687027611cc87c845f205a4bde00e836c8cbf034c1fb865ea5eb0f3430052f383ca078c12152f19fca0804021810082830b8c170814104394906184924106154bbe0b58268a5d318ec3b6c6ff0dee4ba216cc2d90ed94bb60d68104a5d706b408152e98b72495a973c41508b94b960cd8340a5c704b423052e18442090a96fc221048d4b7620c83a9091d4b6e2c485c4a5b312fc0c452d783ca07a417052d58b2231c2969c4bd0db94b462ae8684a59f151c2ba522b8bc648aa966c6f70e0618dc965c47f0d311a1e2398686a5930ae418552c793860c8453e52c5a1f21452961c13324b94b0623784eaa57b082c95e52bb88e24aea95fc55d25694af615a82e0a4b71bdc381925aa57710540a1c45d08b2050c1b650f986a60d3c22c48cf83d20d4c3108514919b43e41058808919723344678514919323244658514a5730ad417152b78fb641a295ac2eb0149496e31c869694ef0ad484d4a6da4b629dc2328a6ca4b711ac2348a689e4b0fec066865e9e0f157492d46e59efe117a343c4151fed1a0e34386e50d0533066608f25071e3c1a959c13b08f2117a958c0e7036d4abe0df8938a21304ec88452ad827611cc89352ab87ee255a877c08f04d1197e099865e85f31a9c17c4dd3a1de1b4232fc35f0cbe374a764cec91d6e0ddc75852a982223e8a953c32113810e762b1839ca09f424482752a58e361382951c5b50c014a861588fb282fb05f426f529f88120ff44ab529d858a0b3294dc05907dd4a661b98db2873f0e7c00752978956138a859c19b0925374e85983e68f4f3c3c6e9440f89420c8420745ef87f21c642ae84690bde1e9c8315295896e138a949c20b04893c3e7878daea5230ac4802528f8e3e1382946c71f09b14a2e0cb83e6a51311ac1fb9258a4971c7c92584e0a4cb1b243628edc8bd349942f45287828a0b92942c40312b54a0e01f81f296a72d4c3b947a78f4e20ba940c4050e36070c23584e124ff3e0c07842078a8a081a3ccc79905b549f625f9080800700dc001918f03e11dae0ad876b224549ee39889c485b31e6c16c4a9586da03841514a3185da2a52511ca3105d6288a93cc097077549de02f821ea4eb105c014527381b24122938c063043949be19b926d975e1a12935c06108ae0dba068c01101a149a61ba8dbaa4b3071492c526788de0da23ebc477223d0e6e1cd87d6a4cb036c82446498dee1c0c32485710d2d498e509835f142949860e29254a4bf06fc92a525d86be114292dc5631431103e81e8fd7081d496639190c9081d495e25e86d8a4ab11ac904d20909c1494e10582e48153082c42f40a58cb21a12001c0a900060292928c0592001299e1ff8a66a49f073c0815029a0521382926c1630615492e402882b0bdd491e9238a18a49301641b652478aba286a922c1290016029a921c10f160d490604982688c9f1bfc37b864e8e7f057c08f41e183c21cfa8e0c5252381474601b91d0a2b311ec8ac50ff91e643fa8bac5e522e944e637f9138a1af0fe486b41df84f6077a431c50f10c5473628d91cca42b020490a462b8a4218aa8edc03723b5474e29091d2a283126c8a046e787f61b9a8c4c03b231129ce5398e98a2ab06fc8aa4f5f833a3d7a664c547199144ae0e1912aa437127490d51c9806e472291fc03b03e5477601a91dca47b00e41ab523b88fe053a860c1c1218141a61fc9068a46308fc9184211828208428b9c31d20f5442e23b9172a1870c6c88550bf837a430a842c1bf217d12d625a9084881f1c8c2074f1580863c52898c289226148e606d8f74a46f066c0d38102a46b0df41c38dac918323041fb88c8a4670eb406f83eea46314bc349902ea2a7151c2a4870c85b3196416c4feb8116021c1534f2989be44841f34f1584823faa784c1cd09c926164c2840507f62b424c2c99307ee2612667c7030dfe188c8164ad58a0e13fc2ba499780c20daa4c4c1a5033a060a4c3c989130e0fec2038ad4930f26244c383f9132d33262c4852d0a292626202840307ee2622661c54f06d932fe02e81b6842308441724cbb846e454a55ac3fb15692a661fd8a9887c703341ff83e2997332e465d8ccf0706332265dccb9198632ec1be8cbe997332e46678f09199132e66618cb89e13333c1ca8f089993332478a4ccf8712333a787c377070e36ea667c38f06f23ca2664c39506fe3c3a661ccc9199e0ddc6614cc9870e0dcc664522f89a6036c0db522d8fee1f82915c5df0a2948a625583a9221e13a40cd819f092a1bfc7ca512b819610248958ff0a44f033420085cd07cd4896045826aa21b1bdc37f86d890a3073c428915d099e4432398c731067d488e0eb8102a43f192c34d521b82b61d260df817e819f033406787490145483e405920d8f623f4a5dbc03b22892e7662991ff176d2c1e30682ae8edf2c1c1c08b9d0ede2c1a5c0c11117012fce088810f17e5478e26884cf238f18542124fa380763e8c0f94fed822246125cecb9d086e2f1a5c7cb1f02ee2e3a5e5c23b00f52e7e24291e3238d27d624f89f4973b0ddc583cb070a36483428e921f241d2c1e90d834d244648347f6855b16022e745e58b07005e049c3c0883b0c5e19e45cf5223a436487e5e581b10346))) (q (q (ReplayFast.packedGroup 6 0x1c740e28fd308d643229dcc6ff0de6180a9dbc5690ade3f7a3b7c76f17c545660e99158a76b15cc9d9c72d0c0904ae2958fec824b04ac0028124a763152c2bc49a5862a26929d6c17702f635229d0c34f27414e3e6cc8d9106fa36328a5c097236e452c0144ab793be2a8418d8ab6944f269c519831b144d4d5618a8a06a66f4d5499b538b95da2be424f89fea63f34141398e0e8bd34e3c37f85e9275a073c14a829327161644081923701b2035498f538f817a17a25dbc529176d3ede2908fb6a3a700d48e9537384b64e3a6efc52b1bbd4cfe2cd9372a5cf1c6c99f52bd8cd24b9a943c66b2579428e2ea90a2a39314948e44a778cd629da926c6b724991a1e3348686a4e319c494340cf8aae49c203fc07f019d3eae13c8faaa22b446488a50d5880e43529d7ce31274b4e9471153ad8b8617a29d5c1cf275541ee83d928ea6e337bc1128d988bd317a49b853aba5d6053a9d4ce2d072238c29bec22524c517a62f4937d1ede4e9e32882d0a6ff17e49bf53a586ee38929d1c2291bc54e862a78514a73f1c6c26e539da57219ec33e8e9a9edf010c5614f6d9cee39861b98e6095473db45518f6f04e6341a9cdc5470a6215e29ccc239272f1e143d54cc380b2330a9cac56124950fa62a783e924914e4e02b821ca7230694249538f82d60c3282fc1770252002c0504ac38a720802549ca93153f0ba41778a9e95772aec2348ac28aa3154410d45f38e3e417c2f9422f992a38c41178de2a71b284450d82eb14194e2e37f86f7058e1b6a551cf6d04ea3dba4ebc9d715452a4e56182ed152528865178a2105d62902946c807251946d604291b4a713295452f537da6fa0402007c051001d292617782ed14914e1e1188c90a29f14a474e4ddf8a4614746ef4f1f8a3e14942958f1e843b154410e4f199e3214a42958e5a9977453c65d8ca70466321a9c2c60b0c614dbe9b78e4f270a32629b7d36f270a0dcc64d536fa6de327a9c2c37f0712392a9c1cca31bd6089c6ca438d871a0e4c1c28c98871b327c1c68e4ea70339f413a8e0aa6fb4dc42dc85e926fa4dfe2a3852d0af14df61e692eca6f7383c72282711b314bb69769379993e39ec1c78e4ea5db4bb41c3839519314bb665383891cad28f697690ed020a48bc945464f8dfe1bdc36d864f0c7a40b251dca3d08d211ac51d535da6ba3a329bbce7719460e24729476385aa1d8a8cdd2ed206517a62f4937081030204139919aa6eb14940f953738a460552551caa313c54dc637f86f724af194492b536f86f239729b6ce231c4a0de464a513fa27e39629b1cd91050233f29afd35f26c639941ba8e56a6c70e041c58e4a9c2338449b1536b994e0e3472b53699b32383c13a8e98a6cf381413a8d8a9c0f363413a8e069ec33d849ab8e5706e639927b0ce4f1cba0ddc73d4e119ec238441388d9aa6cb380c13d8e469ec709dc7b18e10a6c7380c72382751b1141ee38f905c8f5b1c843d6907a95472a8c18b8a5c9d933b249b0c38706fa3aba341c71d0d060cea52aca5513860c444ec5311a51e157482e52738aba17d22f4c07924e616e42c48079262217a29afce8d1cc20ddc729535d870e394a9adc72106754d6668286791a114d5e1be83871c954bbe8648fd2a57338b474686791d2142c638f90b094a7071439184e11fae41ca4ebca5313ae0c444e051f78c8a1a5a52ac31d06262952529c31d0626294a8fad2d723ed051696b8145250e4ae48fa5031a0624bbc802444f8cae113a9aad355062a0c844eb5355955e0c4c5015353823a11029a8c0bd24452ace12a828e8f4b42143d290ba93b72acc18a832113b52ace504831315654d3e0e986f708ee169a9a6c99106be2632962c68708e64b129a5c937130102660d281ad01323dea998c70b0e1216441369331011e06da5d7c1f705291a0e5d78682a69301441044937926e24e418d8972a67f1c7499f4937862a0c8449b49e1893627829a3c1c509c14d16124824500e6088293fd27f09bd4ca637f93290b76193c81652098e36195c23392088d832044360867ea61b0ac4986830aa4df1964175926ea687070c9a152618e3a49829a1c71b080a495292fc71b07ee497a886c5f922192a661fb898c92df2a644b74ab5956a25ea9a0c2b50c4516de2b785b70c014cfe3888ac4a67b0d441a683d4a67707dc1224dd38942374a99cc1d720f14cc60499330866f1c7419b533793c62a8c18d8ac4a66b036c1f7526f8e3a49ba999c41708b90846108914ca6631644136532f8a5e4b3a996c531259d4cae2a7836895932b244f2831b15492afe4f4849d157d4ca631e901e8dcb43e437252ed833a4bb2991c1e703c60a42990d321264624aa990c46b26414c9e0fb8248a64b02f4080532388ca246a990c469122d4c7e149830b04d9443629692ce8c9b1934886531d8dfe1c0c2878623083a00a2989c70b0dfe1c2437b9312a637022404381b6a6330124063494992960fdc4a4528b80ba0db2228c65706be4a2c22853178b2209a251eca4108ca28f298ac47d02a14c4e806822095d311ac2328ae8a623151c2a88246a0270fdc47d4161838e404c0c2807700e6057c0b08029261f078c0f482c8a1db066c876530d834a0b8a985c4ad091d4bae0ce92eaa60b05bc9824861893a056c43053098b22099a983c01901c242aa982c4ad1fb14c0e0238606a49b) (ReplayFast.packedGroup 6 0x247c59e836506c62cfc0cf80db01be0fac4c9840715da2d7c5b18b590a2a16ac1ea80411fc12d8e26284c7123e132456f835324e92d7e26284c7123e132456f835324ea131c26284c915be01147f04b3f8996131c2628ad1167e3e542648adf167a0d8c48f83530a2e0eac20a851496b3131c26284c9082a2b7a59fc4c7098a132456f891f09962b441a98517082a48aa59ec4c5098e132c56884c915be0d4c2528b3d07e61c0c88f4b3d898a131c48f84cb15a2132456f84a50a2e06b4a0a845f0e0619a41f68b3b8756145259bc72d1f392b961f683ef0e0606b4230498f87da4cd42ed898f080e2b92598c3ed07de1bfc87d4aad891e124437f9102951705bc85044af895e1ac2534c4c7099213142398ade894b11cc26484c508fa12942658acd07e22a2c2638adf0742145c5958f9507da036c06f80e3131e0dbc20385030a962b94256907d220e2ab413685fd176616f41268a6896571324262891509962b342638adf122e1bfc915841926151ad635a86b90a292c662ed8f94962714a43639384894b132c2648473094a0ea4262847d15992c3e61f83731851129623984a49607036c1f94aff8e66414a252c4c9098e131425247f9a59e15d42a583f28fa30e2458a47cf8a9219a428a43a187422c4a206c10923090e861d0843316310e8658c87cf17d60e842148c5b0c1610343ef8833239a30021d0cbeb0a360e842f686c315fe1fe43fd881f10763f223e7cb0f16322fac1d083870bda146c6138b030d8630743e88c1b072a1f3c5854b0f96562c645f583a1070e0df460b8c3d16062c3a595cb19070e0df42198c1696330e445ed4b17808e031a589c38717892c1e1be8c1687430e1c1d08bc48fc30e5458547cf898e1324262845323da0ea4252c47d15bd0e8626384c507220e841e683c9077e1f8459d8c6718962c1c3e787f9094a05dc5b147e197d6131c262842916261f842068b3718b6311c5af8b0702ee1f3c3fc84a49627131c26287f716262cf458c84a502f22caa589c7f70f9a131c2628b07189a50945ac43a187222fac26384c518d60e8459f8b13160e313c1de8c6f08522da462f8177284e1032589c39118d62c4c5f543a1872231ac5f583a116271f3c3f1840d0852317a1d0c3cb18de0f04627839118d62fac26584c7074213d42148b6918be2e043ef8833239a300a3f2c7e51075145e1ac85168fa3160ca1787d10b3d2c3e2148c348a2f145c5f54b078996131ca1547e7821e0b54583440d898e1324305840c8a2f13e428b8b0f07120e1c1c28373162a31a461f91a708a63174264860b098e10343f3876516ce00f48e14b0f8a2e13e4614837d072a0e4460b8b0b172a3082581c4c70992182c57f922d08192bfe26384c528651a7e04680288a2f145c5e244a38ff6128a28bc5330a2e0e241c28373162e2bfc5c6803f06ae1ef43be869f18212bfe29984c7098a2cc4581803f16fa2c3c57f8fb10f721fe4213943316252df626384c918612cc62998c4116622df2618c60b1fd20d12598c03f18622cc41408c089863131c26283450f6a1ee47c787f9285e30c41e28c3d28671b0c2514c4189f22e5623991a6962f14cc296851709f2131c2648c41172a2c5c63591a7007e114c62f860b06ae3fa67f4840ca863021c0468f94a85f132c2638583074150b6119923ea857020c1d154298a4a48faa13d22d094950960bb84a4a8471ccc271460f8c1e0abaa10c287225d507e2c183a685b311e49d1410d8e3e137a085c10d0216043c16c4bcb8086015c5e55309a61246dc7ca541d8662199c38640b98b5a02e29b5c72126d5505e0319416a837074c27254198ada159c28a4f659eca0882a0bc55706d95056336845ea82717747cc9409a8120a92a08c50309f615ea06ec01901ba087c7cc540f86be2b4aa06c35f13e1186630e86190e19502e334870d0c3a1182a04c0dd04d5501e800854b2516018c7cc46138a9a087a308c6130c221c32a02c1bb064602740bf52dd8d6a4b72a01c72d1f9d500623f9162a7ff14b42ba52ef8e42071420192eea7fb198c33085149063101c39087b3106245ba9fdc1f705a14fe639690450cc218d434b5077838241da9fbc1d3029d400e0e080cd0e4217342009002a0ef41dc07b53f58cce02a29f9c7330c094fb638f93eca7e31c9436c53ef8e3210249f68803100a2114415867f0dda17d29f6c1c3081213829d1c66508bd4dae2e780cb21a9326664c8ca31d1a0e3c7294c99a6d60e5c1c58c98a6e34e8c9b88233045a36029f5c58d07754fa62a9870ca7cf454c2ba53e5a7a615f29f1c54d04854f8623493d6a7bf43cc15485e726551206397848109cd4f7647980292086015c15453db86a20d341ec478f83823dc214ec5cf053a1e3c939c71924e54666265832b0baa466414e53d78b9a1c642ae85f5105220bc3f593d6a7b31e2c73a53d78fb611429ead3c907d94f4e121854d0ae93c262a58574897712ec78452f78a124bda92ec65708d24972845d08b01f1073625d81cd08fa13929e8c5052515471e22291c708794f3e16882c90c2e0b129e6c4f90a0617129e5c07b00a601641f953a39c624e8c6c353c986de01747ca53c780b201ea936d26d06754f160dd8323013a1daa9e1c6ff0de617fa9e0c651277f12f437053118e32100c98853bd818a06227b3cf671c794eee2b085f4a193)) (q (ReplayFast.packedGroup 6 0x2bb606c81c920fd2b96152823d051d197639985bd0c05196e06c92230e66419c1e7860284a303649a841df8f461284353815921760c6c19386d104a2455432d865d03bd2ace0fb8ab2883714e412441918c1604448c9416982d2106c24840f98222476c27791e081e703cc0c880f895c306941854acd8d6e4b2255cc551104e1812556c2ef1fa52aae112822719292a6e9c38de29307173c38f93ed08124172307c5251305044e089860e94d315ac2b8851493e70f4c9f583da813f00dc0fa918f013d260e01b82812355247e28184fb0ae924362b991e48fdb0acc16f47e1a1b606023e8d02d0bfd1ea60ee804f0fd91e6601a8175014d1cde3968602831f1a4c83640a588d61c6c2b182ed040a029492a8841031e1e62397d3ad19a605e467c46ef836a13340d184d30206261a375c2871585003e0ee800e8dd31344269814c8d3f0f3430146538a5246049c246478c16104231bcb5303e1164e9f68fd726b5116632386370a29050e816860480bb017423e8142829b152c1b4405d80ba053421c941b02850e860b683a0832b010434f4143899213142658195159a050c239814c828713140ca84cb08b2243c48684c9159a131c568805d086e10e4209835b0286445433681a5224d05360ca8b0b029a494459544a5858e0c2a22cc05d0a5e14ec27c8195094a49243e843b993fe101c49f4195832a1164256910e832b0cdc0ca43af847e15f219bc47d16b1065626284c708b2065453483af123e24842648adf0ce61bdc37a805d0276447c7fb836306ca10c420b92c5029e05440a69411033e01dc7ca83b90051065622c859308b20cdc0ca86f700ba131c2628921123e2bbc348872d15da0ebc203899301b6145c59d8f948b270cdc272c47702764fda19bc4c70992131456f872f15c1075e25b81d709c9065622c805d0c4a185c2c986530e5e1ca439b833708c611dc37a86ef098e065437484c915c62ae457087a921c61324263898315710cde22c86530e6e1ca4397859300ba185c37a86250dd6131c0ca86e909921f845718ab915c2506c24c87a9066e260e175909b15351ea626384c906420c544f98f6915550cde36787a9066d1f8622c86530e661cbc02e861509fa141437b86f508ba15d40ce81ad09ca3e541de814c8ca7164c02e861508b21bd426384c9098a2b7c7fb8a690b27017430a84590dee1bcc1d483ed167a3e52261c43508b9116602e863f08b212b432944598ca62c54880805d098e130c2628921123e10bc21c843508b20d8c0a683af245614542c986fd0e0e19945be93e68b2711740d681af1f2a164c386465380ba2c544c183630fc2440426284c7155a247c31f89210756194c28a498380ba18fc8808b15155a131c26289830fc2247c490805d24560fcc0d683ab0a2a19b48a494149307260c02e47e1a20213142638aad123e248458a805d16d21f8457283ed0c2a48aa3f0c05d0c7e44045568b69098a131c48f892124561f825b4c05d0a762da23f0c4c5155a44042638b1506c6247c490805d1f2a036c4c9840715da1f8428a8b7d8b563e72556cb150752104c5564b698a6a0f4259fc3a922092c5658a9101098a132448a8917098e2b7c02e8b6925ba0ea4556843107a214d49159103167d2da626384c509922b7c1d484c7098a132456f805d155a2cc421584310a96053259fc6b50a2a0ed424a4b15a202132426284c7095a2b7a588c3a907a12c3e0d983f2960f05bc35e830a90b7216c3d88f70959f152c8d347e18a6a14bc2fe47d18fc21f4461449838a76260a3f0c3870fc1260e29784a48a2f178c1b183f2894b2c3c1c38b06883f18547fb43af80ba14ec297814d829a30841c88c28829b0e1c1c28c6880bb12940a6805d252e12940a6805d075e1bd42549127033a13921d7c4a500ba053426584c9075e12a427184e50e66075c567840713050ebe02e922902990e860b4802880bb0534252851709961324262805d159a243448783a1095a104c33681438d6a050c28a83af091d0e8625284c5099601741d084c9223e2b320a1c41f02850e8626284cb00ba24342648acd094a0e845888b69028719a40a143a1829a12941d0866d0a9631a459f8393162a01142569127034a44525b4c4c509960174487890d09922b340a685170d6a14545888b5f875e4c2a588c41302990176588814d08260172595cb2b18420dcc61c4b2b86f60e1460b498f8dee176c34c92ce80bb053425283a9131e017459f854b234e2c2a02ec14d0752263c25283a10a2e2cac634854b00b9263e26484c5131d2cae0a683a916220e4c595842d16612cae0a683a90992131448a8b110742145c5af805d86de01745954b5f86a6178c2a583671f2a2c5406f804521692c460a683a916bd2c2e5858c2107122c42585c393070a2c2a595cb2b1f292d7e0a684ad15592cf60d383eb092d116622d8459035a1c0c1f9414d894a2cf45af84c7098a132456f891f09962b44490843f0882053402283bd15ca2da47ca819f01b6037c82693c696d3131c26284c915be1c0c7fb414d894a2cf4220843f077a2d7c26384c5167a12942648adf09962b445b4845d0e063e540cf814c96d313145af84c7099204ec56f4b6783a645aa5b1c7290972138a59ecb3d16bf12945acc4b728352cfe25283a118d20e146144b3d86a6129428b84cb098e13242628adf15a2) (ReplayFast.packedGroup 6 0x437c0ea890707c2240c3898fe111f61734265889509fe14341a6835106a62a2c47f815b0d4a127c32d88bf0b8a1674891885910a61da41ea809b0e921dac480819310221a84850465b88ea437c07f81d50a26241c1f08903112a3f8447d835306a22a2c47f825504a202f44808293037e0ff42cd91408a2711d486f80ff03aa241c44a80d906360c8c47888bf212a095415186ff06120ac428981f7017a0a321f0c0ff08ea437c0ea8907112a0f8418d832311e2416445f43e1a1be11d407f81d5112a0f8448081bf20e2092c483834d06a20d4c32d90850f4a20044788767151623fc8a0921b0b36026c1ea465b88ea07541f089011fc2404a1f0c5dd0cb506663218f31114503fe23a8ff32116437c44a9103120206fc87d859b1fc223ec23a80d903320fdc86885b9120617349ca88ab079e03fa0ccd0df112a440c48090fb1fc223ec23a815b093a06fc2cd84cb069a0d3c1a983f721a2136c3ff8805101620ac79b85b91206173438f924b21c6441478b8c251e1a121c1f0835f1022066447e865525c5441624e834f071e0ddc03c8cc69e6f12741a88f36a20742b423a50fb869a0d4425e83d0a1c7240c9dd88aaa1bf2bb423a50758bd241d285dc34f06a6131426484cb121e242423b8ab2a16b1c0c152507f8dea118243ec8e92286245a437c86f1e3621f2394c4710e5141a61a6835308793cc6798892c88eb459c23a4fe99122450c44c4f31893a249278ec35106a61ac244dc34d06a20f4a321c643093e12844904643913a126c44d44758c86177423a4ab38276116a394c66521f11a861a783530cb2195c470914311f9190e23a887b1fc223ec066834d06a241fc48081c307fe2acc35083d90136190c45f80c5112a3c7448387151fd2128493f880100da1d9c39488aa9e3b43441a883531e3a12748344f1d87fe070c85d84da8c8711d483f890106a20d34559887b1fc223ec1ff86a107b2008c00b826f018e3c74483872701363f8447d80cd069a0d4c7989281120a190c2214f31a1a23f8447d83ff069a0d4c03688ab22f6412c482843d0886156c38d8c0308e6189440188fd108a45c278ecf1b11fe434404d8fe111f60ffc0e180cd069a0d4c38a8fe909361a9493f88051f023c7485a90d922393c761a6834f1e620de478e46a183860d341a9859b0b7a16e445f89070e2a3fa440088390d42225478d88ff09361a9436590d98c4a110a350c4a10d413fa6842915b1fd1435e78d88fe95673f8447d887b08ea41fc48083ff09322acc2cd85bd0b7222fc48386a118df12fc44a46a183861c5426f88010ece0d441a98323280a4f14637815711fe1a8424b4ab3897e2aca85ac28321c12ace24c8fe111f621ec23a907f12020ffc0e184ff0a0e225485a8fcf21be1804a01870f120e137c4008767156615ea868c35308d611944828c2111f942d644a8fe111f621ec23a907f12020ffc0e18023002e22fc063809d216a45ec482871b09be42ee4028f8121c142d643d801f002e22ac03d806d18f141fe43d873320fe3f3c25c8907095623fc7d388950932166c2de88bf278a1c44850d159120941fe7d38023069a005c1a883d107a616f40634ab389420d341a88ab307a941a635888fe9567026c394c17f156623c2240c46b262111d64818fe111f621ec1a6834f06a611d403384811202307465c88fd18422b52240c0671fc223ec48185cd080203341a6834f06a6120448387131972156c56a85f5184220bc95b88fc8903074c1a787290972139c885848108c623f49eb890488eb240c43d90690e3e11d4480506990f6240c7f088fb0802033423a8901038603dc7c0880521ae4fb223acfe111f6173420080cd20fe03dc3a987570faa20bc834927311fa2414332847521f1422e25788fea0ff06ec836c1cd112912be1a88353095d3f862f38fe0a0bb23c43528a8b11fd3fa647f8f1b11291b9e1af909f08ca1b9a7f0c34f06a203941fa4fd7869e0d442ed83f49fab176c1f64f1b82ca446265ec34d069e3c6c65e83831e193f260e381849ee3166c1e84f6989f214142b387d082bf057c0c24f63825e445a78fc4bd0885377e30186050a9640d26dac5530ce2469a1cdc39b2145029632c80a48da30c543684db388e63fda637c4a1037e3f52635c095077531a62ed8cc298cf073c84745898b12162c3864c5fa6364ac262ec5c10b62145214fc29f21b2484262dc31d12852b262f285150b1e0a9a558c5890b1e41d24eccac918b627641908ab098b70c4c9aa4a6792ba299c53a4c4f896e10f2626c6652665312e38186f70d39311e78f8ddf1b6a14646d946418c6a190428a4c4187563e5261fc4bd088930c62c78c309767142c5d94c3d847608024a3c0bd1fc925164a382eb128930e61428c70986b1bd4381860498634844133808f05510dc6067812f20aa3ecc1b84c2981b20aa2613c0db1631308609d866508f2117260ec0cd08ca41a489093ec983706fc24e84de982f02bc9754c118b1e0a249124c0383864a92600c47d28352fae09c927697b73d8c796484f909e366c13e8d06978b07447cb4bb384b2215a5cac2c71f652e3629e820096fb15b49fe4b698a0a13f42ba4b5984160aa25a9c66710bd2cf60e0831d013a422a59dc65708d24b420bfc159063605fa1b2c5db06ca0fca595c26501be4c2258ac4d121a12c2e28284fd0af5)))) (q (q (q (ReplayFast.packedGroup 6 0x245c0ae865b124e1a842ad8563116645f405283150d0203fc48746818cb6249c8be80a511ee174c25983290a1a04b434082eb11d23e5c033807910fe0fec35488db0baa1ecc3ac885c8d53082c99d9412825b174c2598329109621043f787a31022497496182fb0baa04b447482ab11b6082c16f46a1925a1c4449084c70d4a196c49381c7215e23dc2e984b306520d341a888130cfe210c41c80ff121e175446d807f062a3dc4366465b8ba612cc19484890aba204a2f9c4b11e35174e1a783530cae196443e45d1869e0d4c6638485198917361a6834f06a233022cec34f06a24cd2243c0cd0196121a289c2b10595137e1a783530cae19647f444b9a12623e2228cf1b09364ef4463443b9516224a194c35308c60ca421d84b909aa114499044db838e0604265c1a5029d11462318450897312dc21d891708c611a4228892a89670c94195807f11b512be1af90a289171c842fa44898b9a173c243c90f1fc2236a23ac4bf097a228a228c34d06a6192c220444f864211368b380a4889701fc052873111b910ee23183e688171a9438b86ce87cf0d3c1a98ab2813b027461743e5913a2cf443f43e39b2a08946f543e18a564a0a170c66705c10bf617e834f1ed90e7e0ed85250b061dc40fa43998a564752194c34d08790bf61a68e52805b00b420490bc83e300c429291b103e10946457835f1159093615882e105be1bf457041df8b9e17344888fe111b9064e37e86f30d3106362a2934882fb07040be80f701923f5a0c3c1f7048503c60e18723080a13844028f81100621147f085dd0b7a45ec0c68193030e412c2ad92b512222ebc066809b01e1061e7f0834f06a61bd439389130dce24740c38461028e43e20c9c18d03861c8c27088051f02064c078809b0b7a2eba0c9c5dd1fc203240668b5911c5063603385dd0b7a45ec7f081c30e4613843ff87a3100621140358069030e1c9c257904b0ab606340bf81c30e461384401884506860d3c1a988ed11c621a44738193026243744724131838613843ff87d5100621143f587c506be114492e9171089e04c41f183990ba2174c293840b073d064e39186550dfa19fc312901e831b16f4393904b0ab617748bd8fe10e460cd41a78353256a2444373891b0276118457284af1246092c12a88f902ba1aac17e901b09821b7a0c3c5dd22f63f84391834f06a6244c499817f11de1b9c95a891d0ab604ec83f85fe82ff04e41058809029505f63d98f2111b1043624c84a1093621ba069c3290656234a052c17f12020d3c0be8351266a23ec1fb807f11ae034c2ea90d1098a0434483832b069a0d4c2578187031a23fc44a849d037e136c3ff87d50e860f9c1f2812d06be23f48a1846111c2195433289050e36029440888ab090e01e466683791e2506362578023069a130405d89f2830f043448384af11fe05f40ab815b112a13040c3417f82fa0434856890682fb04344838023069a005c1a8817f031a05f406385c307a105f60be81cd120105f60868907031a3c7447f817f013601fc0be890311ae21ec06580230a1a070c0c9912b01ea12743a988951fc6031414d8269117e09340ef418d82fe026c0be890310f601fc46b8499031a44ac480417f821a241c0bf89010972226a0c6c10d0972241a0bfc17d120621ec03f88d7031a1264895810d120e05fc25988fe82ff21ec03f817d1206064c0e188d70b9e12642f9817f0e3e3fc4865810d20d614647c387ff1fc6211c2a1829b0b0a1fcc483886b068613047e288950d52122a0efd0d311e1063643d8193038601fc46b817d1206173c9ed859b21a242c20bfc87b0326070c0be89030e3e01fc46b85cf019612647f8906b1e5220147c0838301ed05f608689070b7243ea099c6510dc10436099818d02fe240408688950932126c86b41338266166c0bf8901069a0d440c9817d10f5064e20483ff120603fc47d418d82fe240438a807f11ae064c43d80cb0386137c4028f81031a026c07a417d82fa0f520c9c17d031b04cc2cd933c82fb043405d8894826705fc4808715021a22540be807f11ae0cac099819303be3c6c47f849b04a21a84482872911fa0f843658859100e1f2426f84d9031a112c24443e183be0d341a990d884a31c54262834d06a62054408880710a6136436584630c4a10ea0c9c193120605fc48080ff2025064e0c981df821a31ba0c9c17f1202043444a8f1b11fe126c0c9810d112a02ec0c4419380fe235c2e7887b038610242f9417fa0da04360868337120105f61a883530d4e4172086c133021a241438886a100fe235c195835106a613140df84a121a213743ff8807102a0c9c82e413380fe235c1a783510b8e17541f688fa821b05f48ac89010e2a128408688ff0d4a43440ad872911fa06fc262807f11ae0cac26e88610ffe04cc3f988e1091211fc333885f089a4104408890d0b9e240a0bec07f11ae0d3c1a880cb01a621ec99a88fa821b12b488c819b034a48ea07fc34f06a23f5203fc0ff08ea437c0ea8907032623c4353889502b2144c1f089030e263f8447d85cd099621ac14b83430b3a09bc1288901037e12841fe810d02fa1ffc40087a3064e1d9c41c90c30caa05fc0ef810f006a238403f90fc8b3b03fc23a81d5120e144c1f089031fc223ec27f850d069e0d4445f85c50b3a3bb477783df1de9064e28980ff08ea) (ReplayFast.packedGroup 6 0x7dc7f0832906a20d4c05280a904164a4c0bf90f70dfa1c0c81582a90ab6019c12582ab034e056424b82fe80d340ac12582ab05f1007e03481f701a60ca400f810d110242a480e82eb062a21dc0528878803f01a40fb80d301e20ca417e8715003e141c8ab8405100a202c7c087b121821ecc85f878f0136019c18a82d1059210d40c4889305624b82078c8dd10ea1c541949157080a202c86487b105d61e3c4698315014a2352069c01f0a0e073c03c8f9725c1029615882c880d301a456a807f869a0d3c7b04069838a1c541f3832906a201fc46288b902ba230c613806880ff0f9c035c31f0e2a0ca41a6834f06a60ce480e87ab0f5e1264422880708864d1c31283f726ae03fc4889171121101a638a83290a1e13fc2868507119621cc8ab84052192201440582eb1f021ec445d817d217e04e4033900b1119009e04e8027038a06fc0528ff91145009e01388a3038e01a419e80a480d3005c1f3891d12660274194806912622b542ae815b01e2220c4c18c1d00fd01a601388a3038e24cc1f3891d0cae027438d8017065201a4035926109c203c41758803100a220c47787c51f023e5c03390630f6601fe4898fe111bd01ae1fb80ff122501a601388a3069a0d3c2ad80691d92071c04e89330e36005c194850d01e20bac441840511de455c09c8f97100a053c0338f81086a1ecc85786a911bd01a6013834d06a611d4221402787ce2474499809d069a0d3c01393a50259009e04e89330e36005c1f3891d06520d341a980d301e2220c8ab8803100a202c422882b0f6245c4312844300fe0bac47781991262009c03580690262019c7eb81cb833e3e5a098c883080a1c6c43683290686244c09884ad124906668b993fb11a101fe03f80a511be45f48b7893081e324cc00f8507039e01e47cb88ef05d601fc052822122fa2b5412340d38e36157433c893122fa029417588ef0272034c01380792065034e2ad8329069a0d3c0338f0b071e0e0c3c68f11086a32f488c8f30804f0ca44419157100a3e0420287b3167a237c07888d0802f009c49983e7123a195c04e871b116e0ca42b180d3114606fc09682ef00fe029446f81d1002e1674489815d8baa4bf2096c657069e0d4492f934312264cd444140d3916e158c1f3891d0cae1c6c19480d31ff21a14052920d1099034e45b82ef05da01fc05288ef2082072c37a885e802f22dc2b1801f002e220c03d93431f2e0bb44774027813a0f9c00f80170e2a009c0e385f301a622d4458849b025a01ec4388f97080a22a422682eb219104b6194834f06a204b43ff84d907ee4cd4456412d8faa1674456825107ee428c57688a681a717cc1f380d31236248c24d8715065204b4052903d0ffe201440587d510561ec40ae892f2152071c287801f09fe14342838017069e0ba44768f9700f648e448883f706be428c46e90730672036418a84b9119505762b0840303be17d2096c329066a072c39a815d125e20bc201928c81a717cc38a84c507ce13fc28385630af6056c17782ed00fe029482081cb0dea1cd442f80d311d6234c47288e7025a173c32b86a50de1056e1a6834f275d009e04e815b110a228426f83e711321c54194856307ca0664414884522e21a1431282ed1122144c01343e58ac60ca40e282ef25de482444f83f701fe225a0ccc07f014a223c0e8812d219a227a0adc44f02b50576225892f0ac204b20adc09d0652128480e844c82b30fdc83140278a1e009c03f80a5208207441a082cb0dea217c162412d88063f6a04ec32905fa057444e83e7122e24b4096844f013904b6264889d1256174c38884b3065213fc28388b30af6158c09689270912056443f815b00ce167448783f920c617bc3e187c710921b020adc34d069e32e20acc4890376121c86a412d869a0d3c65c88b30ac6007c00b834f06a201ec613890f06be3aec1778fef014902760ae889d125a24ac38883e7122e0ca428784ff0a1a141c263809d025a45f405281bd24de03fc474890f1f2e0d7c033807910fe0fec1f2865b119104b6495815d098e22744968711003e141c4938ad5025a01fc05288db02b22f1496f415980ce01e443f81bb090e101c82d916e825b122419481bd24de23a47cb8079025a21fa04ec4c7113a0ca40dc819f039e07440a4887f014a49bc474809d124e1224096c4070f590276052887f098e2274496871107ce245c28784ff0a1a141c1a883531fae243c1af812d11ee2a2c32d8199124223240ad809c825b21fc24380a507ce245c26485d30e220ca428784ff0a1a0d3428383530d4e0564096867f0c4a110c24c809d119207dc0bf824311b6080c8cc44c7913a24b438883e7122e156c2ae892701fe243c1af868111ee1744263815909321732340d17d014a227428784ff0a1a0d34283834f06a20d4c54581991242056c32d88c9013a21fc03c8cb88cb7088c1a6834f06a607dc6d48eeb1aca04ac77243e788e60f9a2e8c55b125a1c4444e88f7063603fc85d890f02b21a9c1a7835f0d0219e475045cda2fa0294194850f09fe143428381cf10fe027417e88c902924c9a263c55b113a23dc0ac892d0d4e0c6c388834d069e0d4c21e844308e6189448b84c906be1a040cd8149223217340cc89210ba20e3c786415d925a24ac388834d06a6071c2f98921098e1a9425f9069088642bc239862511ee)) (q (ReplayFast.packedGroup 6 0x310c80a8f15048216f42be489d8dd2306424c8c4508862d5c8fd8b8917e1226e3748c190a56473c44c86e917f612640d884d10e0a133c112823117462c34918834323e60b8a44cc1b10346053a43ac4cd09a621d244bc54d0af122563c091a091271344269940d13ed218e24c88631829224690083ba911f05cc30344d7a83e002c323427b96d60d1c0ed86f90e02126436c84d1099e134c29284d708522db45a48b610d861514305827b281e2b8a13dcb61090a2d6c8ff83c104f62d2a26bc6f90e02126436c84d718da0dec62c44d78d86135c5b2427b84f616147e244d7899a13444478ae709ae2d72447c4cd09a61194446c35f15b122160848b1c910705e4092463189a2133c5fa91ef18c107be13f81ef0ef21ddc412881d0c6213d47c548818db213342698bd317ce17b4361921690ff250c49e849b127d21f62ae8561135d21ee28e803d06ad21e6575933690ef1d540da84cd0346134c1e681030b7a21d64c38bd290e705e42768871824a1d94411486fa34a0f82436cb8f168d21ae5eb8b75164e12141398bad179d21a656c83fb1335218e36186c7182509ee434886323fe2ed45cb827b16e1218e90c828110c521a65a08b1f167209d42428b2290c72e0c2428b8a90c31b0c8a2485d803201ea42cc179181d215e8fd8bee8b6f16dc34081430c0615a405c48538e4e43a2428c7030dee178c2ef84590d312136949820b250e07e40fd813d069b17943d64341869a4c3417186f30681212e2d585b50a291c462d785bf0e8516ee39385bb0e22180a424c5270d8648141a24843a3d60b12420c733220120e60d3819f03052056231806702a1204e33286989013071c265908081eb070c07a406180c232fa400c75903051fce04b859704d11fbe0e3878d030102de07180288157071c0d28181015602dc2fa44b1896205947e4400980b20be2000c0010012049a3f6c1110821140628485010af51fae2ff87e18e061bdc34b47d18a2a062c2ba47cf895211bc273819d224d153e2a793e8802f005c8a547c9802e2b22320c0170c811f1e00b8c5c8f87005c7b447ad802e446a3d2c01716f91e4e00b8bb28f1f005c5344459802e11620cac01703291ad600b86b48ee3005c3e7476b802e1f421d0c01707411da600b87e08287005c0a14767802e4f723acc01721b51d4e00b93b68e93005c9fc4743802e4ff2397c01721491ca600b94188173005c05c464f802e193a04cc01701311c4e00b91f4828b005c0a24711802e4ca2108c0170421058600b81608de3005c91546df802e2142368c017199d1b3e00b8cc88d9b005c8ae46cb802e457a360c01721fd1aae00b91608d53005c8ba46a5802e45322f2c0170bc91a8600b91388d23005c7af468b802e4132342c01720891a0600b902c8cbf005c42b465b802e1e4a32cc0171fbd190e00b8f7c8beb005c7bd45f3802e3dfa014c0170051145600b85148bdf15748b845d58d8613b22e9c4710d3117462e8846b08ca24622e8c92908d224522e6c49313e5167637f86048b2702ec91b927c898f06fc26343538e2e0d4a245c5cf091501a632c80688a271c6459d4511838a164a287c1c126d5056623281588913198424444758a2211d2286c4711899141e391934686cb038c1b244ff8bba2d6226fc51f285904f609e87ec89bb12b496e44d9802e4c3c82144c9806a417a263c7151ba512e6288931c810300dc04044b38e3a4afa0aec46502b9122628292ba890f48d478744758cd6218a228c71d256903c60788d811b0e08ac643444fa70236421a8c3511c15113626081888897036c7ca443b99ea09c46714341833a0d021f3c13b05b10f96066907686a70c543c7435199fa09cc6c8434f83d2079481540d783d2078c16740ad802e073c06b807122ba02b487240d7802e040482480d701590d3637e86f525ca0c2a1a1c54d047e403a19cc45321e50cd618583070b2a31c2194c68b0d221c3217fcdb510bd0bf673a8e7f1aa21e2c6c842f9808a01ea128c0170d6e1aeca0c41df8e5e40ea0decd1b1de605dc6b34199837e06f40dd897a82ff06b40a740f982ea03e20bec72123e1056e1c18eae82b3175432f40278e46009a098ccaf06ee32c2096c379071e3aea086c35f1cb9005e00b832908fe0bf207fc72523ed03c65558a9a801f1514088800e81a73e3c8da40a58dfe1b7204ec66705c901fe3688fc3207901ae2f48c2880d3158c1769342804f483c9a34017802e0d341a986511e3d008e3ef88332709007e7008d8704e633da00bc34d06a6005c23e8c4e802f027400b8027089a007c7f08069014a008c1f384ff0a0e01fc035857480473f8428784ff0046143428388cb11864a2417588bb041640ac158826b21ed02960e2871507ce0ca4190831f062a223417e88c5118622f40e383f7215e138421a880305961fac158909f117501a600f81c50e2a088c1f38329069a0d4c13781f705fa02940348321062a0b4421a80d31b2e3a0c72a812b1aad034e1a8835308a210ec32140a59fc20ca448d891107ee138440187ff0f8a1fac3d1909f01a623b2034c1c506520d341a7806905d649bc9b0925880d307dc1378715065203fc26e87ff10061e8c07888e5014a082c87b806911e903fe1a883530932128422886431122123c37e80a881e31f147f08715065213743ff87a301a6238c1af865a81a7) (ReplayFast.packedGroup 6 0x45e05081168ddf0284867418b8142062a374c0a12019196e050865a8dc702847cf44d381423eba268c0a11fa1133e050870c836f02840db40a38e861a62005c00b000a028a0d5c0a103ca1b4c36a85af201a1452050c0a103562f4c80a84d3160249441b98b568357028401e8bd3202a134426784d306e60e148f68c3b035631147d88b890f7a2fc43b291ef238630da13dc60b001d068e02b823f211902860508bdf178e0f2438486f90c0602845ef8bc703460f2c37741a3978e09ec62b81a30dd2315213dc27b178d068e0d18bc718b2182c0508bdf07962cd480a9207186611245ae8111006a1b8c1a546e9814210b45ef409f82ea09f404f424f8a0a13f42bc41b18a8a20320d1c1b10346093c231814e8dc704445b7463189fa15da306c60d05aa490c37191cc8bfb2b3428a44cd8b56180a13dc0a108662f7a127c0a117be10d421c8c22836b1ed491e41ab814210d45ef40a181422c0405081ab0ede2f8c0da82290a3e48fc8c2877b02121e048f18858835702845f181b50a3e12640d58bbf0466093c8c48443239e215a127c0a1160106ae0d59014836b06c40d1814b049e06c40d181ef036a2f1a127c4990ec606ae0d585fd049e481c13d80a117c6146c33c91cd0c66182c30686c70d862cb41e68630835717f4127920701421c1437c869716022f8c24c84cd034606ac267809b02ee060c13d851b0cf227ec9058a008bfb481c5fd80a10dd22f8a127c24f0bf91ba61be8bfc8bfb481c13dcc4501422f8c1be8c58849f20ec3c080a10df22c045f184990e121c04092817702f22cb41e685fd110107be21b814e836b02840da803d160106d60508be3036a07bc582920706ee2dfa0f7c0a116022f8c28e83570f7a1d941aa849903de110c8fd9015240e47141bb8bf083df02845808be30a3a0d5c3de8765024a05e416391c517d906d60d181b100ce052a050c1b10346052c44c824f085202840f78b8b048221dc44c824f085202840f781b5171507be050873b10c621d443640a19132093c1ac8893085210dc37480a117f631145ab8c37174600ec39d82250ca5028644c824f06b2224c13d80a103de1cec446886283df22641278429086e2ffc6328ba518c214a411286c303de303a050c27b007622641278359112610a421b8499099a068c0d584d30b360f341df886303062ffc6328ba51672312462a8529044a05dc04183df03e627b43bd84050e9e028213dc1eb1132093c1ac8893085210dc5b0886b04f5224e11f847f205d223643a8899049e10dc37c87010932166c36c888d18a62e741e0858521062d0a446c111099a134c3058bb710aa20cc3ef86470696127444648759132093c21b86f90e0212642cd86d90dd2134426784d3090a2b4c571835f188a2d5c3058b810fca2152436c899049e10dc37c87010932218c2cd86d90e7606d412786e90932068c0d58b7f17060f040c1886d112506d638486f91e2a06d405e860310e906d6120824f113212640da81a307ae040c26784d305f211fc00c94110775218e1278863077e2f3c5e98485049e068c1e681b5099a133c2698103130921ae39d886b049e228c5a3486b849e0efc1e68899086e1ba44358b5716da2c6c5ae8b5b0a520f7c2428083270a3e441d1486b893206ac44c824f03460f340c183bf086e1ba44358177176e311462989eb18b121ae5a18b330c1614a4011c0231701218e39d8899049e10dc6398b6b0c16218c5cb8529176e4e140bb883316821f7c1e08b8118a1218e44c824f16d61ba462184370df21c0424c86d91e2a4ef4449817918251cee44c824f086e1cec1e688628e7721ac36186c70e76093c3748499034606ac0c1889d181a22844518b7f10da27ac5c348a3848221da450c899049e10dc431489d849e0efc5f3486b8e762264127843716da2e6444e81111e2a2d0c1378177006a04a43ad875f11361d2c8c88b9c8e77226412784370932068c0d588a1030621ac29285290e762d0c6398111007605dc1df812918a6226c3ad48a1849e0f341e0889d0c161b0c5b58c51022200ec5b78b80913b093c1e08899086e1ba426684cf09a6311462c8c53090a0f7c4c28ad1017612844f5486b9132093c21b835908fe21ac6038b6d022246141118225205e2ea2435c4990356093c0d1818306b21b0c39d811110d646145948223044a40bc590473b849e1ba426684cf09a62d5c5b583bf16b62d7424283df0e7627aa435c0370c1607ac44c824f085204443c581270eb61f7c43587ec91373e3c3ef8b9e849f12641278763888647ec165473b89422b42127c24f178e00f45a7424f8ec62d541278b79181605e424c81a30356061444c86931136405478a82410afa19442de88930d9230b2127c76316aa22642158c1f02222fe444d834703b640548d092310eb61d845d0877f0ef20144112820726ea45dc39d8297049e30b4137807d225e2ec23b1c89b0ec6227244fc27517ed227644c842b202a48c41b9889d0f7a1d943be889f0a5607cc42c8b51044a2d2242cd1a1024a044442c489f9716470c5a3489d86ae14ac5c3476391321a4c44d889d06ae0d14277901524623c54120857d058e16f46028b6b17ea1d8c5d3489d858e1ef43b2889d06e62d7244ec89908562fcc093489b91321ba460c889b16fe2274215869316ae30dc01e811116ee1ba45ab803d068a))) (q (q (ReplayFast.packedGroup 6 0x10a4717805d10c238aa07cce2924a22422077c43912420f5a028d251001e088c462805505b21a7c0298901003600640f0853107920efc02880ef1e2a16f42be8579013a192c28282cb058a41f4212847f087d03be1118e2501de163c134826d0b7a41f42bc8505084a361c01d8e2f1c4e33dc7108e2b090a03e2077cd87007638a47138cf700ba38041ef91910f9646d2028c26f1e2a44bc00f400f801e0f041de805103c2245c9288e291b0e017448485291f4610a40888e2a80bb38bc0bb8cf680a3003c1de83c103c2494478a8241277a231402a82d900a23adc76389231a1d014603888b4801f4944022800f00a23c5412088c500a638a445b80e9017a488c1eb85bd26fe2232028ce29001e245c34f81e124a238947138051079a0172075c529247d01761bd805d085238b202ec6250f0501466c383df00ba14a401d81f30ee61dec3bc877f1f1e1e043a7882500a2020c1d28e2f1bc62eec27a84c902ee063431780eb01de042c7d140518fbe34541bd8d13085234443058b80801f245c34f81e124a20f2421683cb0866003c45c80511d6a367c686860f1d79014648a83df00a21f4c48840519b4e3b4476b8df70a52182c22480510a8a1efc1b047d387be475c3e9877d2852244a007cdf51d82343c75b8ecb001e3b1213dc0830b06148413d48b98482231425b88b8924705dc4d5835f135124861de83c104821a7c462805312023c54218864b11f615f248ec1e723fa165c804916508b23f648db8575034e3e62001c1770a4a000a48dc8c5003a14c443a85790e5a133448cc47f01451a7e02b854d047e1a7a48bce2924a2389471a843706f638b248ac37b1d85244e1bd8da092230dec68948f984de2a8c47c8ffa920f0efc6e349059726167a2ead1c91f961752470c5730fc745644c347c183d20b320f0c90700f207823dfc7c10f7e1df43f188e083c307846a848e1869600140f947839c4a378c71981dd0a8a1e0a051c45901451e0e71a88e11c5d15fe19b898683c31e0c26a89870afe10dc2198d5d1aae078439385fb10d21b0c6ad41e1920e49442bf8d4d047e350402884291aa610cc6ab82411a6e10dc6ae84d5130e15a49878531099a14540f086031ab64ba4361886883c32d341e683bf0bf2334c6a7861b010600dc0f08d448aff241c26a89870ae615fc2358d548f071e0c482490f90be1bd4335890d899a1452484ce2d06f638923c1c907047e09049288437086610a46ae8d411aae34dc6008d531a8e353411189870ae61e0c8be8ab48f072b5c175818d0f0620945898d48920f14c42ad8067118a014c02b89011aa2237c19b8987120e11fc478917d1a8e22664598899153e2ad2483cd51120b3554928890488c309a42309410920b0dec6a648bb86f638e2266c5d7099911868978269262e140c39b857885b314c416c88bb0af610a42a48460920716f414a49019f324e6c15448ff92b2255c4ad835f08ca3c9a47ec26f215609941a883cd089d23ee2de829307ae46dc47cd16523f923de47b8add08062b6246dcd291bae3d3446d8f4691ef0fe41fb8af891eb0fe44f648f196a615ec2a4885e89db1b2427648ef9bfe37e43648dfc91db37546e886c91b5523ae434833b9166226455a88eb12de081419d48eb95120fec4b3433b8e2e0ba49cc833a913310141fb896512da25dc1748205113121a64348405153123a60418177006a480a473c583069214843058fc71f8123965cd81dd17ca2f345ee8be909ae2f52471d07d084909461978251099d238671384d71c55237e03888c4801f0d1c007489b822205dc01a889b0eb604a2407cd9d1b1e366c6c08d971b26077426b47cd836e051c21f44f7a0fa47ba26bc5210b060d24242860b101e13dc3e687e309ad003e3058521010600d42c1800e91bb37246e3837b1b71236e08891d091b30cb439a870091af37440bb8cea87630ec424848c585f2011446284370d3e073c28493ab015e23562fa814e91a7040c91b811f0d55232654f8aba918b0be4022869f0a12073c464857d118a48ea468c16b1197059c01448c985f2011434f85090a8e140c0e788c5029e10cc21488c90b7a231a464c6030de6231c05e80ad246e0f5c01084930775231e78a82d0918b305c2fa469f8a6221d42bc847f0e5a1a7c381864b0d311a7e43a82f90a6215e439681cf118a1a7c08148c5839e06b491d48c3883a10fa45fc531117a011444948bd8bb64bfa45dd415274621d245cc071116522de03d805307de22d619b88b392920fec2028a3491633d8466192ec915f173c93948ad838e1b2c0db80fb030522ae1e38c269153101401348a7833e429a451c331027206da450c1cf01b206da44ec47f0c9605441688f150d35226611c93971fa5224e58193ca911b223420183f912962c0c51a488d947e25341fb8b03146d1b963b886e486830ac41a04881a012163c1ea487788262d7a43ac5310af521b629693b090d7288c1778a3090c711cc87a405f80be016c0db4859806a05dc7d6485780862e323e8c6650ba5028604981b680c30284030454f8142153a3dec0a10fa10ca60508328853f028414f476f8142317a2c4c0a10b11168e05085a28ecb0284a05476381424f9a39dc0a12635186605086188c230284308470d81423d92384c0a11f351c16050941c8e0302848a9461b8142186a37cc0a12275) (ReplayFast.packedGroup 6 0x14c4022807909064c3c31f85150b32022c30384498bea3ef2077c69f009a003c02882d7261e15a4298804501de21942ee8f990f5a069c0cf81ad011e1a2c2198429023e112428582c304d5112680483d685fb48848bb40ef83c21a7c026800f00a20b5c03c82231e2a494419b82fd0c061c0c07742fd866e088c37a80ef8b6e03bc08582fc84f725544a982eb12bd042e224810a81df0cdc2168433077a09ec6d980ee8b6f2a8c3f9846187ae10e416842d785ae01440078223009a3c5434f81e124a2129c23044f78a4a0a048c2811119fd118602e8351a6c639f202ec05d05fb39f46c88e7919fa47240bb874d0ef50b5e29885750a1201440078223009a3c540f083cb07821fdc03c807305ae113c73e8d910a4a227c8c28e7f022210c473a42d7808a181c0e387590309029e1d0849280a30f2460080510b720bf49ff8549221a1a7c16b83bf07920f340078223009a3c540f09251130e0d44053886106c3447c536435186a230c48ca86b3099e1b54168433b9b2233f413e8e3c85fb01442d7930f0a621d0ca004051809a003c9878f150a62014416842d9834206cc08140518c9618fc00e93cd0ae900762b4884a801f231403888c500a6003c1e683c9180214c402680190d3e24042308055003a3c540f0806711e2039c028814f0a9206e40e882d922c6159c9e642d9877e156c2be85b911d60d443e5400f91be003a02ec3cb077a09ea007c531009a231400c869f00a62404230925100aa0b6478a800f008a0cec02e8437085239f46c88e0b04ea0bf202ec05d154639746f4937d1b210cee19b8531009a231400c869f00a62404230925100aa0b6478a804501ce017455180ef88920d82073c04d1e2a236a026c00f0d3e14c42ad804500ce1f4c02680ef01ce231400c805312020cec45a833708fe052425390cd11310cee46f80e781de10a419d87d30d3e090427b80e7017a48dc1eb829123fa459424991b70dfe30a227bc0b507ae025c14840e7809a4c3c12080ef085210dc19d869f0a6201140a484a700e615a401482cd02320aec2db85150df61e4c07387cc81df03bc16bc07911bd03be3e9804d094e4ee419b82d70d3e14c42ad804500ce4c3c27b88c500a223c400d80550a8e23643d6814f10a603ba27bc4310993090416842d7809a1f4c25393b905ad129e19b89870fee237a16bc04d24a21f4c19d843f0d3e14c42538853105a1324987863f05ae09042b4851509ee0f5c48e829089ef0cdc9de88690782123c2cc898504ba1e0c99b849b1d160dec73142d78676013419b869f0fa6129c30186f510be20b4264930f10a6156c0228067118a006c02a87ad05ad132605e903911f5129e19d843f090714c4987863f0d010e7e35a848e86770cec3e983cb04820a5219dc4b7009a23143df8045118a006434f87d307964c8c026843300a2152439780531202151c02a801b096e12f42ad8067105a1b3416bc14f01df21a40dc833a809b1f4c34f81e124a2013412088c505ae03bc307804d04821f4c92881e10d3e231416b80ef03c610b4214805107ae006428183bb090639e42538e3c85af090402a82d9003209bc298804507960f040628fe7116a0b5c21882cb065713dc8ce42d784820cdc298916700aa0b6416b82c7087e11fc46b857d0a8217ac26442d7859610dc3258651029e066c24883071c7a39e499b82d715d63a7a16bc179266e0494575875b1e6a3d043ef8c2a809b1f4c007869f03c2494445d88db0592011429880b5116a0b4430b8431051e192c3288e7d261e031405a83c1079609bc298855b008a1aa401482c5009a0cbc83e825d0606145438085410e1e21e401d852503ea1dcc3bd87770efe3e3c3c0881d11723f041a4942f0b0617ac1cf85a50afa1a8c47782230c6e082419585cf05ae3e4a43cc8ed1ba2371c6e68dab090a05e44fe46a9817a4c3c06280b507820f2c1378531003605a415b811505f2300422d82230d163efc0cf86a904da160428185750bd647046e88dab10f2373a45ad30f0c860b9445a88dd8dea1c0c301489f807614940fa8777103a227c70b91ad1c29227e292889f0d8639e246dc43705a1235e039847f0af51d3601a87810e9e491213dc439085a10cc3a6803511b64f6446e8dd51b0636ec6e6834904f522ee3e982949173470c79948b788660f5a45ac13901391f4e13781e1079a0f241df87d30f9521d60cf868a814f0f241e6843708521d3405388d702ee3d2c3c58f428e9b33ac694878b1a45029e01a874d248a029c3b080830ef207b4483474d8e9a1d3c3b0877b025207b40888dcc90c334947a48f351b9e00d40bb8083234607b23e9c7d30b7a1fde03c857e813b027417285490ae91f4e2de88c50afa45643df83c9077e0f3413781e10f9739e473588e919f91efe03889868f0722ec720460f9cfa39fc67e8e3d23a639d2253c179024a1d7c3fb84a70d921b1c7a645459c8234047488e8f23a63a02264ce6b1cfa37a473f8e7503ba239a224d2fb07f629921b0c8ff02174aac4ad40f99c0e399a051cd971c1a09d474a400f8d3e003c1e683cb078203e421b842924a21e0a02ecfbd018d014629888750af21cb426680a2801f003c111805d00a203e4462869f0036006421b843308520f5c48d85030a0a15241dd885f22ca4a7202ec05103c203bc67b8e331c6a00d429080f90866)) (q (ReplayFast.packedGroup 6 0x48dc51a8a22889f43bc2274ad981f209f42c789e5261e24e413785b516021e0e2fd85f90f0640e4618874315b12c06722826f04fa03e42c7923725d638f44f283911c8228d651a84a695e7234425343a18742124235ec30502320b1224bc6bd092d234e97588d28d3b30d434e4abd95c6181254ec2b121352326464846b08ca2a741748abc8ecb1d94a0a851495db19b42ac445b827e116a24bc495084e125a572c5dd27252b8e2ed88b08e871d0c1284add9cba393c1ba8e76955336446f482251c5118762d5874310961b34267861f0c3a047a4d1c5f90bf6377c9b7427399f6362c1398e048e6f0e141bd8e4a81f303e430046a9935e268c17589a68913078c22c43bb812a0e841dd444f84d2024c25340f98d5215b407c87370bae176c99592f7091103e691c80f90d52500c137893915ba252439b92d51b1a113c1bf8373190e003c55543e9805e064207ccadd01f22b945548ae307821cdc1f48ca90712396239bc7370d512b8e3548ae315cb03e45548ae51cce0dfc6544ae5a472003c73383731cb12aa673e80f98d5203e43968f9d15512b8e6138aa9a5ee159c1b4856d0e5a180c2eb848989124e8207cc27515521aa4396826f12722b744a4860328064b5407c8c9306fe113a554d2390d521cb4137893915ba2524007860328064b5407c8aa9089d2b86450904e93d32b8400746a98d5227a2554c373155527a656e826f1272252470846a9927250441378add011631c491285dd01b240e42a6904900821aa2496c92d06f60e146d649dda4d236ba4e9caa913ba274c18c89e895c340dc45f4add84de040478a884e95b35044877924e95af38846c3827f1c652b5639687c30fd217fc34b8ad38bae1162519cb2517ca0a045b94a25944a28cc1758a4495a30e3c6544ac999ee38cc1418e2095772f6c9b28f2c95574d9c72c4767812609ac13481670bba1d9a06ec0dd04cd2776188831f13b92aa618e8323062e2aa2552c213122d2a7e5d5827917c92a6e1c48e3c953310a47434a8b9c7a2a2664b83891c6d0de66438d8d06f2362a51ac8a121dd0a7e51a8e3c83c30a7c0f04a699c7a28de7228a35870e38da138cbab04e22dca21dc3731c7109f6899843b04fa09dc6c24a23944609f4518cd9907223652511cd05072234024f2c26f232a279248bc5a90b66196448b484f909e362467c82811c8d27f67308e5293f3388c71489f786e638924f5c7270bd218120a1c7270b66050a4f2cbab226a2c924f0c03d1a6d26ae1c88e5692db0b8c4b686f50e063dda4d4c525229d260e45382a692e716347ca496f8c361ca24b6c8ef05c5259e477909a92cb3c548cb49598fe60f4a4abc26b2826153406e44ab895647f247fc61111fd16662cc8514927b24f4121445b882e116a4a9c52d125125262998fe48a4f149c295933f1bc124f62a6870c927301e48cd493395e6128424d89f892631c0c37b869890f319c410844d189a221e2497c5990ee1249e37e8926925b36c41b98dbe8bfb17d42fe46698e4e19a4267492b89422782494c5890b89249e2cc88ee811b010404681950be6045c22e47a7a33a110a243c4870f4e4a646e146858e4e17fa187c167036e045418746698a9e0dbc3348684924b3ecc8794923875a3e523f5c72d0fd51676379859c924301841b7491b80be086248bc8ef099d245602d821e80230064008491380c20daa488c5dd261e0ccc3968743099d24262c588798d6e1452008c01110f1241e58a866d0a2923fe30c844291fb19043f048fb897a0f62477c66f0cd61452476c459059923ae61882a491d3163c28a48e7987213ec7f246a38d46239c65a83731965239e1bf83891dc9237e15d82ca8bc317842f2924d04d504160d081b30209236e4f28317154922ee45d88db1e0a19ec77e48db8cf219f477f48d98df61c2c2ff47f7879a0f1c22587f691af11f40a748c58e861a5a45dcead1d5219dc75248b992e60c644c046bb861a1aec0fd489991321bf407f48b58112031a44fc7e122f51f3629c91f88f971f343e542dd84062e6c30d82dd0b12145244cc6450e4a1b6a2fec167036d07ee98781fb0bf921e600d876690cb2ad41fb897690c3069c0cf818490a71bf437986968fef505c65c47d3a61e03643e485dd20e243b43778c1082bf067c0af47cd863e316a3e5c9390646260214fc5dd1fd601043b38333261e304414f81670c8604541a1830b0de618123dfc6110c360b3a3c9c47321e51e0e2fd852d0b1e153428a861b068608fc81f857a8eef18fc16846a981b203f4807876702ce228a161c2c30a291a8e7748cb706f23b9a350c7430cb51a7e36a86108c1f4c3c307463780a2261a132d1b301d50786020805718e2022c28181e104c9183e350830c8c0f22ac92845b788b21f8227bd1e50d3614d43a144a78292051c0db42bd99e219e467941e1a61e00a41108167057a0cd2077c759036d039e97885332545017636186c91c910146029929a801f003c03c930f001e039c2b5857300a2088c0268f150d3e07849288531008a11fc25380ef0b6e1a2c0cf805d154613dc47e91fd260a40222dbc05d1546025c27bc3d7085a39f427b8d9081df11fc1e583c101de022c73e8d91089e227c3258e7e81df4c3c22480c681cf039c0774483865e0adc16bc73b005103be0268f1505a203bc16b805127720f040078569009a) (ReplayFast.packedGroup 6 0x1e9e14293028f0706fc4334743850a239a39dc6b910ed1cbe45f800e87630a1c3e6416d82da0ec235ec1392015187e987884a8a1b187c35e413f827e1432374c5b30b521b7e987851481f3080c07c46cd805e1ea2365c703131d1aae38c9060871b0e349bb46a5a5ae1a92327d30f0c9d190e3078a608c3b362c72c828119f517ce04591b9005201fe0b3807e8bd3071c81084488b3347ac8f74163a61e058a112cde7044a362a263c50b1101124625683da8587004c42e421b93ba373a055d2e70e2a2b2a02fc2e325ae190a00bc05f017a017c84e80ab0586005c975849111ba0b9c198854d246e086a248c01703d2017c15980ac84bf1cb40f485f912dd097696b872e802f0b0c00b408d84be0a4203fd30f04ba0c32026c119036d005e00b80bd00bd005e046807f00be0d0c81c930f01560a54149804d00860f549dc9237012e005c00d86cc8913232451d443b973608945b9404d80be013459b89e883c3078475883751d6d103e4f382ed13990fde6f2822d1c890f8e1f18a2706420c4c51443e3936226944d3433b856e0c1a18ac2b906110b767dc87be858701e4046425d84ba0b0c18542d78f4e0b3a113c5f308b90726209849082c71a042cc4105994a37b41138d9681cf10f408b91c6815716f402f408da64a017a03fd09d00bf24e404680e700be287405585e90e4e229416b89eb1eee1534478405f81ce023402f8a1708fa45b202fc0e7011a02ac0828139066222940e7805f282225b4159814b00ea1b34355873b249d017e04680e71fde284438b80ab020a286c4528331027211ac0e78601186a166c84d82e50562017c50786f7062a01fc26386cb093222b44d0410581ce023445281cf0e5a2d4c81f805f80be12242ee82151f9e3ddc16e40ab811a039c7f78a11015628341758a1b0e5a04143a1903918ce072450540ab927202ac073808d039e0f8c509843b07ee38a2055c08d01ce18740b18a1722da11dc39980ab200e498c0a68e2482c7039c0468a1d0c3a286c7f7833b142102ae49c86010b72023407388a50dbe284c300859d0c3a286c7f78a11039e287437486fb0e66285c2359289081e0c544d08a0f01562b6c0b1913d114244c2374c08d01ce1b7c5098e290fa60fdc8338a168dbf18040e78c27078e41e230ec0e7011a18742b99301142e1cb40e78c6714261b7c1fb83e724c63ada0e4c0e71fde02342b98a112602285c0e28723039e284c36f815d07ce28520c5c57323ce07248f3872711b21fa43e1889f0316190236fd00124a24262365c7f70201187604680e7020b1cb4302810523ce2292309c72704062e6c0f28aa48bfb241c26745018e5a1f0a02fc2031736015c876805e8913080c5cd904f211a1674374443ba15a285a1f1c727211d0cee235840f0b26268216bc3310e4e245c301421b97d6073c57040d58bfa2972046d19b00ea01c40e78223011a122406a81a32822184c83880d90ece228a06ac223011a242c0f2807500e20cec09c83e301aa41c406c88a101261b7c10d86cb02e2484408c87e905c5035619d808d03ca088c848850309f2259c09c81cf00e201d448580d51146493c08c82d681ab088c848866f03ca035435243e3839e439c19dc223011a2b949f981cf00e210ec2448fef01ce087c14f83e30aaa051c19d8e2c8913088c0468ae5121601d4038872d2766159c0d1861317d641c445087050b2a1d9a21dc489282d0f8e111890b00ea01c410f82190a0641c43b388a0811b088c21d878313d20f8c634808d0e6d0f8e1f1808d22d90f8e1f1808d8f0610ec0468fef1e2a039c30e829f0a022aa230ec14704461e0c47882e50a5a2372280c22311610f8e3c18f1507c61e0c038843b011a400411194110a02039c536833b0dea3ddc3b8408d844601c40e79239011a11cc567408d8a02036c613923920f22b3c80386f50df60232244d0791156180221dc61d0bae17642ed8c690912003c39b81471e2a073c21d473795ba1cdc4fe44898fc212249b8443b8876053a30ed3b31e2a1cb4301861d079a3ee439681cf211e4ecc78a85670ada4c0439680e715521efc460461da7661cb42b381cf0206035491b92eb05b2180c78a856d12ae1a4c3e0861c92af073c0a7492f9b12302471b490d9ca630246ca43e387c638b2460c8c1121922c64f4925113ee388a3e9c6010c0a0f2445847438e5a079455c90710bba500c55890511eee1d0c4ab4783844618049b8853925e11d2618d8a4e8c1f27141908a7e8c0f0c4c52c45fda54e29e221dc69305a10d8637e892e8677118c1b0429f949229841748a4c84370cbc57941e1870a0dec75741c98e92198c07f41058bae17642db40fd8406086c07ccb9b0dd1039e137893901ce03e42dc833b01f203f41e6936f01f20cec14f80fd087644c40f0810521da3fbc2a58a3d0c1e07244e9443b8bf614b481c854d0fa5078607e8c97067603e41e68a9b1c6d03f614f833b1fde4c3c07e80fb03c210ec13880bb015e274c03880410bfa00a221dc33b01f20f3471b8e3d087603e4303833a853f0cec07c83cd25da0cec7f7930f01f201042ce81e1079a0a7c05d80af13a63d84186805911950a7e19d80f903c20f3414f937a83c30cec07e80f904de44c40f090388677040407c827d0b1e2794987893904de0cec296878286772b6407c827d0b1e2794137833b25d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a464c9f70942127457a41bd837a2322502ca051c9d2ac66af8ea702ee342a288c9b91382270c2888934955f163c81890b885430a8487741418a0a19ac0a04aa789b22a962f282a68cff1bd433f4975a08e13ba318d0270c62197a484c1c3255d23be484830c8e2704e4477871285db0bbc176896a926f4d2c49b89750626250a274c3ed07de1bdc274432186422b1a54dc1b30e163e5254bcf9507de178c1b74a958c42047453f4a8d976e39d2545ccf91a9238ec721889b1c7d08761f880cf04392a0644d8e7494ff02dc530c6f11f292966734837f1955295628f8177255106f651481bc949f32940768d028d8308343604a4d816e0fca040cd271ba2020470b4a499b2e0e6472a4a459c9e0e646c8492383362b32473c029016e248a173c2e71cee239c7274913a45e244a4fec9fd235d28f669b8c091a9527f682a89fc81c34f7c07080e506d528ee32f9097054527f64fe941709f22a52274c19f09d128d61898a808ee31dc488f4a2982f205ec66d47638da61b543b142a389b20a8a4fbc9f715f506fe0df84e0944f291452084a1135d288e4fe80ce941b2a3454b831313a108761f783ed01c608724fed055282e197c9e882a2858342d416049ed8d0e1f1a11acd911cf608d464f49eb89b20a9a4e7cd971d2608d465242c18cbe0a8c0d682c109b10c861908afc929b1014201894c927712fc9de40b781be02da36ec05b07e51aee37886ba814b1bdc05245598dee156236dc3fd12751aee1b18aec88bb196436e42d78276117437a82d68b33157c2f842d78dfa1c0c2fe42cf859e110c2cc82d68d53217449f840113d919fe37e87030e0e17f2184c097060609b2158c2b1153a1bf4184415b82b616ee23f8150881f103c354449782de125a207c40f05de0ba44e740d581aa16ec562832313c516ee18f831d1405056e0ad92ec87131c6c814871b0cfd06e632c86da82b716ec4f581f70372071c987815a837327ac2b4919713fa16ec50683890f1a0544299917d261e4dbc935814b0372074c545890f0d7527f6393864f0bf227f4374464f8e4e193c30146bb88c6156c00b8a230d76274c811933725ce10142708cfd1aa2200c0ba88451372220622889b48d7715a429986bb03f62b344404a238f9609ea506c9eb141a07dc2dd4a0d8b7627ac9878a230ad24dbc00b80d12002176c50649eb8b7614cc4d1c57b0a964dba3c1c8ef10bd16ee4d185bd052a229c7cc8243134616f40a8846311ba217c00b930f0b7603c48be80b5018603142fa814b03a60e244a286a9144a28843c184a1080a20147c0809b1cf227ac1e28b189347090c4538f991452268c12180f1144e0e22514c017261e288c068815126de152c239836e944f45f446e83d510be1fdc9c64a238182402a050c5f52015023e04780a08d23359c6d58ee702563bc2060c0c1016617d20adc691029504c633c851b07d104b60ad812d02611d4e3a98fcc943f1a043014a1da36e0a4a50dcf95131e038c1b74a17a4ca3b8c3638eda942b29e45628311155d17de18185f68cc3198c3304a119c92391c3618e42941f37941158c9693d316144f44a0d962e0344a18836c940b354470d8b891cfd27fe66980ed1aa10e267118c95071238a20adceb302b632b22d0c5850b4127f630d8611059522e645c831f13020c444ba49f7893e2bba4f7d37306120adc1868029034a069c03249eb81ea43840658a1e93d314948d881f493bb17743d649dba792053218dc9db06350a7e14f938c9363158453d49ad8ace2b4c49845f78b2a1afa172d41705c9107e09d85fd0bee1c0c20f93a08c5b079c31646618dfa19840b14945928a253a4cbcd91193e08c471444458e021452172d27106d2265c2a982e48883110422284ad23dd18b631684588c6714c444b45778a5e15da316c5910b2a1b8a277c63309de18b24d5c4ad167d264e24f8992934f19948f249a58a624ec24c7c6f107d925b6184830b04c2232a4abc3e313b225b42af831b92ae2a9c18d8aca90ef142c43b496f897a0f6a4b6c3e313b2157c4ed495793b6279a49cc409266d24ce2e193c0924f192c22241158e06249a026c1150099236e52a88db2711245e1e883f318d5242e30f89078bb21562479c5350b121b4c2e2437586ea3632455c7250d2d0b9e479935c85830b0417347f784de22aa01cc7f7007a00e466948f5a3da469c2f1844a91e723cc4d58e4e91e70e14473c38b1cf51d961f783ed226e067c0d693308bef17dc3b248b1807e22c246cc725118923267798d2702ea35d2460cf63226d22fe18091bf0589085612c82148fd300fc3f444c78a0613ec26348b1806e00ec66b48af8e061bfc31186f0915b12dc22248ab8fe62a8a318c5050c61229671b8e4106ea38e2451d14711ea27fa450c0591ec1227e44d8e6e84b7079c08e919d04b600a243ec1a1030121de27e85c490cf21f45028563135919de9ce92b91c6219dc71a485d93de25041ff89fe90971bc41f948438bca0aa23fbccfb006a352a3f4c03919c51f4e21a83d2842b085428a47cd9c5633dc7138e2f1136351a12ec8ef04b91f2626a893284a31cb412841ab8b7e06aa0bfc19f02fd1f0e98787c88ed34c3c3b447c1880e22ba00ed30f00391c6630b88428bdf1c642f747ad91e61eb23d4c3f927c1051633881448cbf4c3c32f43158d6e0c5221dc43b1779) (ReplayFast.packedGroup 6 0x205a079c4b3136a271c44e89c5009a24d40e1928f100a20ac40188450f8230742f789b31376189c3148a21113a2714026893503864a3c4028f8110061f144458887134201b424080f3073a17240da402d809a24d40e1888b110e00b4126820b13650c9e1a088cd064e26da259c89d138a013449a81c3251e200c42284b3137a144c175916713710c9e4ea8326896722744e2804d126a070c947813b1006211423984b31f7e26e22d9c667280112be4dc804d126a271c1a98a9d136d11a67bc89b286bb1d244e0429d8b66271414e846b08d227049a789bc853b0a744e185dd1366176c4dd8017126a1a5c2e3870306ba27049a789bd095e3c943ee89b50f22211c101885e86bb0a744e185dd1366176c4dd8017126a1a5c2d989c50b8e1c0c38d91570e8a200c3ff88451fc61f5442390a322fa080c1c189b910be220214ec6970b6627142e3870324e620bc40387db009a24d414e87a9244e26f41ae911f0fae118c9f689c08d2f1a5c4dd85db1386101c02689348b6716cc3a485b68d2f0fec1fc89b08b6716cc2dbd159138116ce444804d126a070c34b84991052270c2ed85d70bba17644dd89b30b66271c38a815d0b6e26f434387288b6717642eb86ff0dee19049f885b30bf22312414c70328021a5c23f85c7009a24d40e189bf1112312c498855b0a8e41ec22c84650e7626f234bc04d126a1bdc2e38703111220a44e1906b0ab6312c34b8479137a30744dd85e30bbe1162414c8290e461cc44dc4829809a24d42ed89bb019a17744d981c30b8e1c0c0ae8f29137a0d7495946ab8e3e0ff483286aa853b26ec2f389b30196176c4e185c7053a255c4e0429d8bce26cc2ed89c30b8e1c0c9a789bd08d249cc2ae829d1052080c422885f136a11447fa89b892af070c24047498e9210144ab49d58b9e26ca4d8c9c312af005c49a485190a20fca129c58504a524f615d862292574af454b49139c460e646c347cf9f0603ca03dc04d00f5139e25484130f9e139c37e90b28dbb08f4120815a844346bc36e822091eb005400d807a91e7069c51948ef86c622fa469c6c309de2e4c7c4489189821b82435c40313ad20265688e588e93100c4e146b9879a0f2c370409fa79a47e404f4323916e0f520ebc1d715960c8c4f3431d80420adc90843179382294c4dc4311a58e297a03ac075062e275418889de862f0c5c18e8aa08d4b1b1c02e8e9c8c933a543628e968bef186c2fb84ce8c1f1d2453145198a42146474d45278a8608221cdc135029d0c4e2a7836e85b338a473d822d1bd1080649e824882ab149c0aa41cf96de3e92080c1e500c600a207dd25b0c921bc204fd30f11dd01e6349857c80eb296c4dd831314a101c63068be8809b005c8cd8079009a15f423f839a809b040405e919b073604048cd807900ea01c404f81cf08e63d8407d91a705b213e41008fb9009a0b222e8c52114ad123623984418276053a1cdc10100e2027c0e7814f026a04ec39b82d9a34e23d4284819483ab43cc65c411b955e47e2080d3ab020201e491b809f039e005c239847f028e15f416c89131ec1040e22082cc81b3282c50992630735035e9238f07136102ee8a88e32815b046c05640af8dfa1bcc47940ad812a1234448409f815a02ec05684db039e02b4057807500e2027c21980d7100102be0a5815108662622056d19b00ea01e405685d10a7e02f410040ad802e466c03c80af00ea073c1ac85d103c608040ea893325d6040c056814f24760364219842911a60acc15b86a5077e28722e8c09f05a10c868f692490cda36ca0ebc60f063e0c74504416da2ca3fec13586b9091d024e0db804d012502be2988a66813f10e421b809f0176202204fc0170a7610dc0a8807914ce075c0e7814f027204ec03a84390862192c98785f5015e05b4328809f0592215c0ea91a90ba2005c1908ea712ae3b6204fc53b02a2005c03c8a67058e459c0a88075039e053c98785f502da02bc03e8139027601e400b809f0ba31744464886b101a103c250892b05de2892435c17b10ce3b5204fc01701d2027c190c80d081e0c8420181bc86432ba443583211df5027e7538da31db2358c68a851f013d174609d85d113ea05b42fa4a67a7621cba500c9bf140127d64648aeb08d22b9c4fa8ade949f04448c54a33835a047c05b44e18e2a1382495c92b157d105e98f8d98844f008420b822684e309c45e04a218416445a48ace731d2e121474442a5a0ae245415249e599fa39ac6a88a811cf125b62569110925b39ec6c882331c510e061c08e3880ff008403f826c8d4b077c545840f12ae38c22acc6f50ab1085e10b86a4919705fc82b4307860e46a446545e1949e39e20f3c1e70bc122fe33f92c48127024c45f4843a61e210a426d30f10990c262cb83088b23279451945018a121402150c591054123a60f388e8923b14bc48e402d8e3e00b22f9c1e70be5243e987890e9033146c40c43618e060d822f0c5e1262d120e0f48482843724b410d43f787ee3882406ca931441050e0a186008b970ae44b645c98b92172c4064a0194f229bc24f89c093f7263c1f782bb016d23264648a011412126c4fd427784ee38f2532c33f067a1bdc8b4485d94ce4a7c4ad840114c909de67e82771c151b6e05292da8d53217435484090db505ee558817b02f2335236dc85d0db61aa24fbd3cd10ee)) (q (ReplayFast.packedGroup 6 0x29c270c1a906b623fa13ed30f0ad214b428a863f261e15a4296851509a609f436e804b11be00a213ec52d0bf6005c98785150bf20a6c270842906b60efc193826b04fa009c0de810b15363e5430d88f289c34c3c28a89f308e623fc1b78b0e89a717ec829448b8536465c24584370599122e2fc85fb0915131614d85f90bf63c5421b800f077e00741668a9b0c3512ce51484af8312009a245c61b00390e26376838889031f249c5445d8942264a1ffc5730d2a15ac22e834080eb035449b83ff00e911d650886a50c9111a645c896088a3390471b838b1c891116396869888430a6c3014409942e3ab475386c31d550f966cb8d0305023a521cec2130f050dee0bc803d172103ce29a80f30ec50d0629693cd068215d21aec1c7029e4c3c06084da86a74c3c060434d81c244da150c3ed05420fba1a0c6950d1a254a193d30f11a21bba192c37d1b3d0c767658d0f1d463b346b091d31d890c5e4688ffc82830ad40a042fb8e3a0bbc936418b8316226214dc5bd05350bde1e486dc85370a6c14ecf1502a10a6e14e85f90bf60a6c16dc7bf00390a7614d85ab056217ec2fc930f053a1ca43088192853b0a742fd85f91bbe1cda158c5fb0a5a4c3c26987010f4a15ea155c5bd0ea90a7600b81b502a10a6e14e8bd117b2005c155829b070a00245e142ab97a20dec5e4429d8bf606842d385730b7a007414e86dd1f710a760d78bd9053a06841e685911e2a052a14ed2bd14d90a6e584839317a10a6611e889684c3152c12bc52f237908e60ba8026842b01349e3420d80ae082e020807a8397015c03d41b983c607fc0fe825708ea08520dac0090e5d065e04a84a683174c3c392856b0ae206e20bec1a910f9057e36c815f0d5e1ab43c7415f90a61b6209ec27d03be009a079c7270a5e1b4c2d485f90d3e1112054c04d008609049e340a5814a23ac29c80a9261e179431e86ff0dee4b4a052c0a5008614e4453878d159a210a052c539261e029437b86ff0bca02a431e92d2814b14e451d87ad0552059c18e81ad200a0ec408f80a5083a187a052c7ad0a7228ec18e8167055206b4561811f200a0ec40cf8261222e01ac2b482470c0a156405280f313e6109c1cd40f3884247b2052c429073501ae29c930f202e011c07980a51822163c04586b302ae01ac58b83cf03ce04f20abc20d041e172c28a40f3808e405c29c80a91fd603cc00b8b17079e04f411d820f0c3e49346088982827b1eb40af82a881e714e480b89f710ee47e432f823b114d02a62ee92da814b41d41e78539261e02a42f2863d014902a60238feb054e27ac0af8b16805b215c0a84027809a24d401689c3004e10240ab402782fa271409e89b9004e03cc0c58e3105d626d487381d30151062e0be89c5005a15744e140f3827a26e4079804d126a00b44e1855b200626ec0be8721004e05440c59077075e032c0da418b827a26e4079804d126a00b44e1855b200626ec0be89c505de0bac4d089b5144220c44d9417d805a270c09e89b9004e03cc026893502fa062c4d081971376082c2ad88311366054411f9116832f065c801417d805a270c0e5813d13721c84026893501e605f41f289ba82fb013449a813d1372070401689c326b61ebc3ab80f3039611a43d58785004e05f44d09117040608e40cbc55b243d05f6026893501e604f44dc802d13861c840e59077032e07049ad87af0eae11a43d5879b27ea26d4105855b02fa1bb416d8203222d082e013921e8397013449a84090b6d06d688b89b282af0cdc4e0402d82ae270444e802d1389062e09e89b9113a0bbc4e24157804e2d9a09ed27b005a3fd44e0402d8e9200b2079c06702a2009e026893508c611f44e08405004d02a64e0835d005b11ac013c02d138603cc09e89b5009a24d40e180a9138e138440587b1005a270c14e87f5004e268417593b5138904f60268935038602a44e384e110161ec40ab813d138a199c257413d82ae26e40268935038602a44e384e110161ec43ff8fe3005a270c55689a1027a26cc0658353136e0ac4126824b04060a6209ec20b09fe04f40e5807709b1055e016917d138502a601689c3015203ce8be89b8815303cc05489a1004e0bbc2d989c481e702a44d089b50e5626e41748026815300b44e1917d1372009c28388051f02200c4228727009a24d40e1829d1112062c4e282eb136a0cc453b80a913661ecc03380f30bfe184c12340f38e4e156c2b4856f0f7a1ba40dc86550c4a0e22054c18b138a45f44dc80a90ab60bac42689b4815345f44dc8727053a222422889b5041602a427f866b0cde1ba42ff856f027a072c03b834c805b055c079889d138a013449a81c3251e201441587ff0bd6135444481b51372144418b82eb136a00b409c829b09164fbc2f889b30c4a166c92991cb0dea19bc0dc429b936e26e417589b5064a3f8c38f84c5009a24d42ad8675109a26cc2e7829b05ee20420dac72b01e5055e079889d138a013449a81c3251e202c3d889a1155a1cac4dc40f3896626d44e3804d126a070c947880b0f621ffc7f1871f098a03cc4de867124e212bc1018157064e02a437688471365055e4e384b3136a03cc4de92a1136e1a9c38f804d126a070c947880b0f6219c425781d11f660aac198889d138a201441587ff0f46268485e85990abe4fbc35589b30d8a26ec07282fb02ae) (ReplayFast.packedGroup 6 0x23d427885f5016e212c491814e8c2701c411180cd0eaa0fdc309853f045a010c10a804d029210dc38482cb06020a4c30083c10b3213c231dc1d311ad18de309860087ef184c300861307ee46dc111822d0086085416c8765009a15fa309c223019a08b402682ab077e0b6417c83370c6d0fde11180cd0eaa0a4c11680cd0c020b64111804d07ee459c3aa80430c7610dc1e5843b28361944309463b844608b41fb80cd22ce1d5402183270c7619dc21d86b9063518ee1fb8223019a459c3aa804d08fa24ec9df82d90c02184a066c223045a010c02693c71ec1032e06680cb139228d455b461393b224e449b44f1809a261c16c443ba61e17a21bdc17f1f310dce3a187a7050a1be4983422f838e1da2116c22d045e08dc1158dee845b3244653822d045d0d1e038852d0d1e1a242b585890c8224a2199c6d7086a0f0c21c84b70c96013414d852f0afa088c48f93ff259e17142a581f704de0fb44c38a44866338f471c83731c6d0a8689b87f305410cbe1478e1102150cb6987851504da1adc03f42fba50a257217ac8ef152d09a60388268855b01cc0a542538bb6144c7ea424b8ac60bea0f7c6cf0fc106ce039807711a106be6548e991d3a3a1c0988d5a8353088c572937083431de4412921282fb05dc0924071977a01c45f081a903de06840be85311736080c38581b30df606ba0f7c17d00e22f842f99196835306a45f4807117c205f437d87070ce61a645a681ef0be610cc2148b0917ba2f5401783e9039e14842428be5077e2f320f7c1a917d22d343398b9b16e610ec29480eb0ee61de4083882524262f548cf87e7177106be121800f0a221fe20d0c17d035e06840da814a80e305f40d781a103de01c45dc8b4d233e2f545cd854302fa2fa428d8679242620ec3c08bc123ba2c941e583c1079a2392038cb9b169a01c40d4c17d035e06840f7417d978605f41c38bd082fb092c19781a103520ccc5f08bc1175605f485c918d17ca2c9414182ac82fb465c0d781a102fa094c0a7417d818a05f2129c04d17820bd41298b250f4e3ee217acbbd169a3ee40268333065e46dc5e68331065a46ec3d3824117ca2c9420786130d262fa2125c32f034206a4196824b1f722f845e08be512ca0a2c0c0804d0b8616f44ec8937080e2f42125c24b1f710ab60c0802704a70d1c5a6424b969a2f045de824b1772467c27882c717aa474c5f4424b8496166c5e08a9f1786148c5cd832f06620bd416a810f148e0ab41bd82930f2a2f747c283c504a62f32315c07300ee00a2314c3f30d51189e05b83ee81db341c0768e7c8c37119c9cf46138506160c0418f8b0ea21e622fece7f01da3422129c27905ea021412945ef809a1e9a0e7c111039d161e29088d2868f05d45e041b1868e06c2018c0311a7a00bc645426782fe0aa2006c0450395001e21b8d5d008a10cc6ab80071a6e17cc6ac800d00f61d542f7847d08fe015c49993bd1a8e35041168a26801b10dc6ae80071a6e17cc6ac851b0852354c30584331aae2d34111823b1a82351c2a186790bfa356c1df83cd1a9e334c00685870b02350c14380a504ce44bc877816b094d17f628d860b0c5620d439e8d510bda15922f9c2410369001e00382230be606d46ac4007886e357429484331aae10a46a985fd1ab2003c1ee8613006e334c1e683c11ab6353c36180071f224e12309c00f036a14a40f5860b03e6194c3bc86c3104a356c31783bf002619cc00485748bfb10dc6ae85290852354c30584331aae17f4669803703e61de441285ef0c5d17f61e083cd1aa2353c6ad85ed0b061b0c48293848be708cc6a345f1809a2f2a2f7c6791a8d0f8e0fb83e289ef08c48c2434f853613da18bd30f062d0c3e1a78712844f0cbc1874015802a089a2e7c66b2681172e3998f9c80d70a2c0354135826a1cfa273c46f09cd0cee0b3833a836b01340da45c9843e14140f284f9154a08622e3c1c5009a24222dbd30f13dd16ce0d389168b531bc450d45a78be631c22ccc1e913f516469878aa68abf07a454a45138a96276a288c6050026180a283c47d0d1509a6047826889ff4f0c98787270db218ec3b544eb802e22ca22ac45501c113869e9824882f705ec5588d1502ea358a269c54d030d07660ec843309d51316378844a891716fc32c85fc8833071c4004031806200ec642432788fe1a6a192c937080a4cda07ac40522fe03d2004c5e31f2a06b40cf81a707da112c54d83250e120024020814f0fa60b42192c5570a96091217bc4bf10c10b6e88b8557226d0b3e1928da4853314cc14c427d808a01ea138c5a302a1034e1ee80d28023004403d413d852a09a203ac24501f24d1200ec1890279004e00982f707923ee42fd85f900260bdc16d40199c9e21bc6c84013853617e42fd8017261e134c13e8013003200842de85b9003a239c13883cd077e10a419389e503122a2c19f807484e309f42fc801d09a617ec11186dd11fe4c3c0108019002617e447385bd178646541388017021621bc5c2427d803a16f413e86dd0c7e17e42fd88ff08860cc48ca8415059d09f61df835b0b560a6c2de85690bf24c3c23985f5098a276c13e848b114e08f4032427da61e15a429685150bf217ec13e83cd0dba0b7213ec27d261e15a429685150bf217ec0e3908109c2200213ec27d0a5a17ec98785f90ad21ad428a84191fb2))) (q (q (ReplayFast.packedGroup 6 0x3e748878995090a080464e41c5802e1ccc2e590890a2232a421b846f19564cac361934d1935000e00984370006126423a40b3816602820aec2db10fd000e00b8013261e126400184370ea615cc4cf823d01b245f44c0871d08fa11cc453899b13223e640e2896902ba26341298201875a0f0411040a785460f5a001c429093215bc0098569261e0bcc21b8753014e3e7410084370026088c10886c31aba3dac68480031b390846009930f093210dc3a980171f9e0f5c3fb829512c1080621b8499002e4c3c1e0839f04020844361894308fa0b6a108c0171cfe24541bf898524ce39a2100c499002e05cc7d38210814f004c00b930f09320bcc21b875306b610a42b785690dea1ccc05383c1073e0b6c43f8201042308443618e7f122a2612108c8690d19080605980d9261e2c641f881a7033e084410040a786b610dc214849900260f5c05382a3875a0882053c7330e6a1bdc3798013002e4c3c24c875308c60a8c05382db083221fa151c49911f2006c180829105460612180c499021612cc4ad8a5312a90bce21484370026088c162cd5b1d0e00bc16242db88ba265424e899a858b356c74e8d9b056303ac3bd87810ee61f7c3298fa5093e3eb2110c429002603642b785730ad210dc15890551f3a1c9c39a85cb0bb64ee400b930f058a0f5c32c83ab0a2a173c1108187157606240138a0102f6178413d42c5877a09b2158c013277223742b78569261e0ac488b913707e2018c804862305760d6c01442b180260364158832303ee1fca158c18504db229c58c4185852a1fca095c03f03e63e844378d4b0c3a2aac09281730d0103d6711886f1b0d036603f84c88197088c00c409b9b2204ac6a8407f802e10d404d807f0196021c0b09128819701fc04d8013048210d4116407f8136004c120829500820a3c2b4842b086a48c421b930f0a5e4ee41e88597123a445c2ed85a700fe184a04dc693161614bc21b847d0856063c2a58675246223c400b88f5086a026c16482c522ca504458588f1002e23d416482c50a961764065865f05b6004418191fd00820ac41ec40cb91e2005c47a82c9058a052423180cb0082240c227801c8197019c00b855b083e224c180830505623844197828f1552036204dc693086e48c421a818f0ca206148be847d0a96051c0a485d928223c54163804300f6014c1798b071f3209b42de804300f6014c5838f150526026c80c804300f6014c7cc801708c6180c3878331266e24dc06580f485e70bcc2de8f1485e7010c00b84370d26052420f8435031e152c2ec94110b6506160a4854b0bb2504425890af030a0bcc15885b28d03022c894464f8536193a2f2d30f0d01113698785e484ff34dc6ad827f1a91060e328844c807f00fc4f08d8a807f00fc01d8d4a81df071c0c18989034e03bc3c6415f8e4a057a260c5390f851136260816108990bee17d8405080e29d22a2c5451aa91a2e46387ee889b1a2c22646958b72261a346cd911aa22a3473f468b85a2405c44845f9847636422c4c73b0cfd0f9e349829a85bb0c7c3034251879a09443968abc84a30a6c2fc85a30e5a1a342c4930f0ace14b435a83e704a21afc2b99017079a0b72344c52f099e14521afc92513f90226367852f27fe0d7c28a4087810e0224253454f841a0152273c5350daa16bc2a7851482b3139c37a86f302b10d7e2c5835e8ceb11cc559466b80260ac20cbc091032d03be987807700e603ba030c06106d519a609d8fbc84970704125461380b22932278c8fd0c2503ce98780f2841f083c278465b8a424e1232cc5db167d122e00491a71fa901c6038848a868301c41a040f380e203ca1ffc07107fd065e0388196811f01c404742b180e20ac2189c071062517de03885f6840301c4100409380e2024a16bc07105ad18b6038862c8cab01c449440af80e202ba12fc07104bd039e03880e6889f01c4227464980e22482253c071094d18de03886688c3301c448d461380e21a82030c07100c1153e038854e865301c4194461180e21dba2c4c0710b11168e03885a28c1f01c430c44cf80e21842232c0710e19107e0388708882701c4380411780e2045a1f3c0710cb50d7e03886e2840b01c426741b780e206da0acd12708264e42086c60f0e5a3e7430094030ae645640ac810d02b24564300872d0c063e742b993b9040a28bc2b98a2b07ce0534516835f08ca11fc79343e780e24c3c2b685d70e5a11e420f8812840b01b464f410da4a2068c1f38b53040a2a440868a8e840b08145428a870dce2a0a102c613040a28ac3738a2e8c2728b4102c2051bd1056600b860128064c3c2b6872d0c061a048ac897b1f3a25dc4b1863914ee1f444b5815912f1183e00b872d1f3a4564303c865080a2ad22aac059041509b6038808f04d9141e4a6894b080e28fa278d409108506ae03881aa89b3213c49744d193a6009c303860e842f155410b427180e209c2257c6fd09a10fde39a851081df01c40e380ee86e7074c28342a38d821eb209cc1391f7908b642781df095d0336022821480ab4dc402a9117045a010c111804d019a23d44ee84f0819b0154111822d03a6445c021804d261e0b0c47a807b002217d426c82a30dee1bac1b99053252a12ac21983d480ab08b411180cd0c6e0fdc13e80550c750fde3098223019a0fdc29f822d00860854026930f0586) (ReplayFast.packedGroup 6 0x15f202ec26500ba01f46ce82311c6901f60a7805d04ca357473f853100fa000c14e85750a960e4c1bf8f2f1b8a10a42928fed1e550a76026800300ba0b3412b8e7f0a620f041e580490fc616642af843f08e209ae879824280fb39fc1e0826b22b201f4074801727362694446407d8a0e22cc3968fd504a60d9403e85d284d739fc12b903714b1053e1e6814f1dc5057e45e83ec829f0f3402e8de11aba09940178e7f02be049c0888f570852053a0afc231005e1d843bc89a903e501761e6805d1d3904e609381390eb50176135804903c6095c73f83cd0a620f041e582cb04f61d5402682cb00ba15d42a58a5880bb15ac470855f087e24541cf8e9700ba057a13dc531078201240fb80bd134a15f42cc87e284d735741e585eb00061d541378e9700ba21cc72442659956095e1e080490a6217cc0da800f00a20b3400180090b32460c2af8c210ae9053e1c98f5882731dfc0838b2f2249004e02080430529004600182570dea00440a880130276117c9289113153a2302009c0030022054414e829b002e0dec2a68beb1f7a004c42786811c21004e008825702721ccc0098a6c80230a6c2ee8151029e0044020829484b336746048e5a8023177400180108273095c39387350dea05441bd834304b204e47208a9d09a109662ee81510006053c13781b51219053e14e826702fe053c1a1425785363f3a009c2570ace004c33384450c5a232a009c2570ada159c00185dd261e0a94316819312220964009834304cd095e2ee93b284430bdc15441f1929e25fc174897082f7361c96c81f102f638a42f9860104424efc2048a0707f2101c20189f112864ce450142218be610dc9d44211809a25020f8d2d90be62b240228d47077a12dc21c842d063a33dc3008e2102ea009c451805103ee01ea0f3c00d00a9057e2bc857502be11ec57841dd8a96063a0edc1db09ad076698784f90a060e720c7c2570006063a009c72d0ada159c13882a5095e165400941c58446056c3aa80f0837307644c3416b89a205ac566851504c6431a0d8ce45070239020d1c0030b721a1432684fe830f000c3004185836a1cda0b6c19b0995058e02181e30bd1053e0d1805703720a9a095d30f117e152c3b841038b7e16bc27840dd8fc6262a06cce7b046e327a059c4d1151502162b6800304a219847f382d0810309443f5930f04a214043968ad30bfd01f637e86650625004e06e826a8007000c111807d00261b740408e528027000c0a88003261e003c0098084811b0424315408190de365203ec081016601f4009c5690006004c98791a7001e01cc03b8c69011a239a059c08100064c3c03e800f010b176c919887507e5020636e917d0ade15a40018013010204ec03e807300ee053c0e38017261e4be445f808d00520ecc04280a706da447c1b0868104c623ec26884d8814f4c3c473408da61e116c00a92490dea3e72042c0b501190206001815100061b740818223002615a42b786dd234e020431f8085014721bc72c40858a4a005c98785eb0a2a16048e0826f025502061ba8d8a80fb000c0a840238ef213d43a04003800603649b7800301b211cc879815a800710cc01185db002e01f41e094311632000c0fb82f7162d000e03e804900464c3c1e08b19016e04241298447085210dc009800301b2088c0518d7f1eba3d446ee860b04ca0d2a03ec0230026029a011c4330046000c06c8013010210dc21480b3194a08f42b780170782355c7368ded1d063a5c01783490b060774088860b0a421b34093807d010a1d6c70687df03620a143d3834b1cc6079c223851281670f0402482230147329400b85eb1aae365c7368e830a4a160c08881f11f4609bc44780a2810310cc00180d90166020465240b381b2000c219801307ae15bc2b98569085208f405991fd012e061c0b640b38bc2005c717917d121e07dc55d827a8103036400184330bc2004c1eb85690446005c1f280b306d2501c0c2846f0522042c04040b39cf20dfc73140238866004c74a80038446004c0118211000610a40e282210546012498784990c4a1d4c06c80b30782004c9dc856f0ad2005c3d3816322fa07dc18a84d11c8d0a8e31282c4838b000c1e081c484430cdc10882210d86005c009930f093218943a988690a4215bc001842927720f042b482230bd60a8c2c0850b0b3e058c4108823103e1e043be882501d64e140928dcd02e61e9a151c5690ade000c10882210d86005c009930f093218943a98869004610a41e0802f0bd6145430485210d86215441d88370f022074093859f0222160c7994003885208440098003004603b411082a30222182c017879710a90a8e009802309320f5c151856908e60da473a837f1cbd088621480130422000c2f58221078235446a98d5b1a9e1b0c2908583090a167c41084050945088601189ff000508460018023086e08442b4856f0932005c9878429073e39fc48a81c515fe2612108c3c10bf904a601d82b08047036421b812900463202094c0d91955008e00980d902520f042148ca90d8614846508c9d0c16008a100c7e5170107162398252825303640098ca9086e036463c812908523282094cc81022200d40bb81290f0220ec65586c30cb5000e21b801301b2000c65481c501b2000c3618caa838b036421480030932004c00b930f0ea6071464f8ca110d2)) (q (ReplayFast.packedGroup 6 0x4e400081911cea188408e8453233a109401491ed076e125a0cec55b1aa24bb47b080591c5200640f58043058e01ec2fc80011bd104e664f8e4f06ee0bfc72e413181364dba082c1051ce9044e29980ad8a9601a204dc0ad1cea026c082ce7f168a393a04dce4f0d2601fc2be82230482026a056c42b16f601349878113008609042998bcb00f603f4478805300d22c2c42584a70a92109c88480ad020a2812089ce4f1b2200641118aa9041a153423f82a506a23022083ce1b021e088c0838d910226393c29591848227041c6c88e1b021e088c8c28e1b000237a40f28c9f020e09242a6853100063644017810f044614942948e7d1cfe044c3bd81ed04de0d1c2ba4113912a3642083c0011bd208f49768e7b193e0e0c72e83971cee10dc19c81308003386c087822305aa000464f802f0271000670d82d5021e088c0ce8d910076318c73f8001086239d40898db72385000616a810f1c9e0f843b9877b0efe041c3c082af09e60004104419d848239ec1658e1b05aa088c0ce8e770cfa0bc43ce87a10efe1e040008526833b156c1018247048a10d404fce29048239ec11d8de91c360b6c73c8e3d02f2194471e81f7047637a47148e1b05aa027c12682df033a4044268409f813e05844e8409f9c7a07dc29e8e790d9239f40b08027063e0c644e689cb067a45f40cd809e85b7183473f42c5885210cc21b8e751cf239fc30591cd106620ec3ef87811702216473583c119f90ac636a86d30b7e16bc987863d0a2a263c20982ab877e3d82154c4cf0355067619f833d0dea067417142a58a5a01a2151c86b11b50a762e3819913c50a4e0218c3c84f7015c44b8011211909e613c814e845b08b49ff42778afa134c0344275889a0a9a0acc4a902b109c628184fb00d1099609d84732189095e2d1841300d108b69f1857c84430a54116420f91061b1c4ba41299a2a344468c812919c907c673a8e7f1b2204a46a841319aa238a473d8c9f1cfe04c473a41db8bb64f2a0ebc27513d1057e0eb8642803f007c489413f8a5a106a07ec53303c603f4396813f07ce18e450f413f81fa1cb423f8931084103f62dd85330af2152c23f818481d30aac0ad4085928a0bb40f840698af6000c2ba401d806214c40428069000600742bd8755206e213c2a4822d221210cc216854516ce29b2034c085009a00c4298932d0afa15d448f8b690a9a1a2c168804b0be64c540a88069085210cc45387f903be261c01389e50fe609da042c08527f615f2042c0310a62000c2bd90372822151c2de8003036a0a4c9dc81510f1a229c2198429116e0fcc2499278803b44340188531000617ec81a8755205e0f24209801d05960c0c6184069841e1eb415b82ca806300c402e83c10006053c1f88085009214c498782790dfe1bc413286210b9e166412b91af048501761e080490a6222f40af8f950a2640dc987813e806300c4110808500d20f3402e800f0a6203a40ed405d8062003c042853100ba03a600193d280bb00c4007808500ba14c41e683c1079615ec817854102a210a407e40318442003c042806900ba03a413886fd0de600c2074d159044201a4074804d11c103a627580e88443003c042806900ba14c438186f70a8e08849cd857b002e456445980318ce60f341e58699085200c2110c6f70e0614c400192cb259d00c601882210a4209ec41e877d26ea322c69e83e91b9909ee29084ef0c5e1b0c3058f4284433e346bc91871e89076e07480170c061ccc45940e9934a15f48ac87e301d22232082d19d023a238a07ec80f1cf239ac73e81db1ce902161e583cd0dc2021402485f303c601a41e0847501fa04140018fd50bb6088481b410580920f0403485f3010a0f2c1e686e108ea03f453283f107ba078c02e8531053a04140a7827b0b3219cc11084ef0de24b5441983151f1e0a8c2688a150b26101423442a39c7646d470140fd81fa005c0018a3907f6254214ec04903c60f04298814f04ca09e611083ec84cb24c421488ae84433e54289813f827e02da0a7c531265a421c2ba4105a2b23c2427440fda62a23da05ec04d130d021604281f7113a0214001823d079a0f2c996891f009a07dc05e8c3904421e9a05ece791aa239f471e8e0b02f209e40b08026810b01242f9806900ba0f3429883c107961d547f386e1018a0b2c04280bd0afa40dc8be93b90b6e0f8c71e40bd84de19cc73c8e6b0b0e39f2042c1e3017901a602e83cd0a620f2c1118085261e04143aa8fe705961b8403480bd8a9a0a64817872d099a4ee4a018515056a03f2034c531016a031405e930f044606d41e683c1079601240a78e7d0d8a0994339857d206e15eca08917d2772151c12e85b70cba24dc99b8069141909961378e790b0e39aa0a7ca0f1d4504160428223036a265a05ec223036a14c400b89470c663f72042c223036a01741e6853107820f2c14e86e1018a0214817857d206e15ec0af85470a92053c05e83cd0cba04149dc88690d86442413284292706054c24a89f484cb123c1328ca8829f088c042857d053a0f34298857b0a8e20b41e0903702be40bc05e80c507961b840da80491fce19749dc88690b6e0a8c2044085853a0f040a782cb04f611fc04242a3864a283a14ec2230eaa053a132c06d02b9053e11181b50a62053c81780f0829f088c0da85ba810b0214222407da2b2) (ReplayFast.packedGroup 6 0x253c101c407000107c6045931883d3101456041dd930e00020d8c92505c1068623f819d85361cb498789ad0c05063e3318567120d062e39287110409025605b8029012a3e520c2c00906dd00d64588ce7006a34e20bdc7d9012b02540db414d8c8a062a09cc71710b6102a099c0cf0aa20fca083c601130d0376083880c81b70134099843701b6003c0a68601003239147108e490cf20372099c0db001e487c09980db2492154c02c836b001e053419084e50cd24ab4218842d277e22ec09c413381b6003c0d840d981b23902083c4050109036e98780db026605ec0838359008a0f041e586f100a210fc20e8415016e2a5a083c13305a2036c1e583c100a20114099842902f601ec0b08087066e1bfc24781071c4105ee09980db008a50c41e0805108963e5403d82f727f64c62099c0db008a4c3c21b84310a760f0406581330012469c6d9870302fe3e52099c431261e036c29d83c1008a10e402883a1086e0cdc0a685f30c023d9c0bd930f026618fc24086f105ee3e5206dc045261e061429f80db031e0334449863f0de1063e0c2930f008a053406d843907ae0eb4218843702da17d40398029058e047a0bdcefb1de60e4478040db829a06140f580db116e4b640bd83ad075211f4083c429086605349df80450be614fc30085f1261e041c066807b1126006c02982cb0de20ae40b884a6820f17cc0a682231ece12047808f031bf63be433c810681b705340c285f30c020cdc0c285f311761a6c29f814d008a4c3c6a492d90596063c0ce83bd00a23d9c57b8405133a036c26292eb125506761eb843f07560ea408e88cf23de02dc28b418fa77e3bd468d8ef70a4200d40c88ef1085a157c77983a9119106160c283bd029a08820c2c461029b063c0a683bf079a14dc022818507e216c49878009051a1f1c34391a724660cb43134185808a0efc0c7814d0b7a170c1e68537261e0ec40c28051013305fc04c8f95152e4af4378418f829a16f41e48e3d180202f20a6c14d030b10a41e483bf079a2a2a0a6d30f029a06141df8537008a06d40078279029e0d1c36541859c8200041c88e44829b0f241df83cd261e2d9c14d85b90b5606241a78e410b3a05b424a80d90273232472141078c16150c40c40d99c4219f472240cb931e0fbc30a861711e5027e0d080ea80f301fc03c409b8a5e01a2016c151261e136c02084488003006473b8d51027239fc06580011cf6026c04f804b005a38a471e867d01b210e43258e7902f210ec4d740d98002027c71480d9020b17c402a409f800239ec06581391cfe35446c8851f086239d4088892d2309026e0a680cb027239fc21c8d5101363644163809e8137088c0008e7b0a3e354409c8e7f019610c47f68e74800304e473f80cb0a76354471481050446000c04d8c9f008a003c2f9823f086236449878de91cea00040888617230a1bc429281f104f1026e04d8e75027239fc21880ca8137019c082809b048615347148d9125e635440018223027239fc08884f705fa14941378e7d068e0a9204dcd51020a38a4033809b020d04160658019036a0542065c1851b2204e473f81050a5e032c6a88e4f007a00640c78761238639d471e8883085e39e20c7c77907c2088c13d8aa8830b04140658019031d026e04d81398272189416841398272053600c8150827304e42f88de88273354400c8e771c5219ec09c803d006a393c67e8e3d041e0f2c73c4139829a327c0218203003204e41118055042a061209cc0191cee3544714867b1c7a083c73c814d193e0674092817519fa0f2c09c818f1cf5067600c8e771aa238a433d820f1cf2053464f8781107613bc3628e7d07920b9c0c7c0a90e6d05366a880191cee38a433d80671c7a083c73c814d107613bc3628e7d07920e320a6cd5100ce00643c0812502ea08d41c6410580320b9a065c38d0033006421481048033032c6a881310032067473d8003047a37a4714818f0001032e0828429019604c66a88019020a04c42149378826304c40828019193e00bc0ee8761024e043c70d862103d204240a68105003210a49b7414d8a96114c9d88515084a05341da8252826304c408282af085208ea157c019193e39741c18e7b0a624dba0eec13103b908d61e58cfc83bb04140ee842b1cfd07766c887790032265c0754131820a10a40828019033a39ec9b785330672056c9d841058032041473f8437026214f40ce8e7b0d26268c00c81051cfe354471484370262067473d823d0006063c08341318032327c0828e7f1aa200bc21b81311cf608d409c4131820a39fc21b8d5103ba04c2082c625020a39d43058019193e10cc6a88e79005e04440e78127090a1e04735883b077e215473e41f1877e39f200cc019086e0abc16281b5044610cc21481f11cf10b1600c84371cfe0abc6c885291aa238a473d84df0cf21de44129213085239d2157c0191c5235442f982c51cf5026e1638e7e8033393c6a8809b1cf60064021803d0272088c0e582d880330d544968018847700644968b7b132d063e29982af26de08ec0c742af813635420c7c5330a96063c1268105820a3542126c45323de233c8ce8369076a125a11dc38d26de0274104c54b24d506767278c9f0ab600cc71480d90273393c28e855b1aa24bb41c782e71ec201640ce8e7f1c52006433c81e303d6010c03d85f91bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c06d4203801e000c23f814e83df10a41df83cd03de34846748d1f230e33620f7c537085200641e483bf04064c3c0f7800f000611fc0bd41ef8472092c0f78d6b1ade0df46b841efa30e07bc791837d1e65092e6ae8f3d1e7e295479d42399b8e36e41be8dca840710a41df818580b20c84239818483b7080c0ed8cab07920efc2148239194a320444d8ca08473320c8c38cca8407076c1e483bf191231fc647889b085232320edc3cd0852076a0f7cf3f1ae2461c79c418b8e4a062a0b8c8f5083e0b0c0b840e38392057203cc47d000210ac03c800304c21a4c026930f086a14bc9678b6904e210dc012898707b60f449198251109616cc0cf81ad1f92052c001898701c644dc9878241225201040ca828f11e60adc8db4079886e01e4349852f134503c644b80f0832716e498787270c06175c2ec81930c82026a0c9c7270eda180a0c5c9310d32064c0c5902483db237422241db98ea31ec63e918718ed074620287ca8387163c3f990ef1631032e0228535261e014400480cb13da0dba0dec38704e500d62828213006906ee2c78268815b14c4056407f838e01fc3f780770ed106de344868f013506ce81788270e5a05042f287048267086402d8132834b01340ee417b96d203244c740f382fe0fca044c149011e18aa012c003261e02242b580f306664f340fb854d0a0a140c297804d18020c3c8b38739082606940128289016a0f1c061865f02f60b249f285f50012052428680730c2106961df8437029e003c0a8402580064c3c04480f3279a459c2b5833318021ce420985030a5e0c3c2a685490a8e166c312802500e601dc00183d3277a459c6008739009a07dc111855b059208e42fb83030612096c0e482670d22118c99b831b126e27640e18389249500960798003261e02249e681f7004a0ccc600804d04de152c2a38223114e0fcc4c381bd06f207b41cc877b1a3a1d346b4417b861e04ac164832b087902261528639011105be567826a81e7000c07985c302cb4c3c1a3415982123e8a0a6c17f109502461e083ec80c30f4c048819f034e0fac03084530b9904e60008337020b013428340ff82f60f5207bc50703b622ca064c54b054901c619b916714ea032452f90730f5e201c026895d038601c4535930f01ee126480e906f0c36118c42e8a7b02fe05444288acf243d03de53a80c914be41cc3d78807009a25740388a6b261e03dc53d847f02a2249c90f817f001e2b3c42840f7809a119c17d8c028193459c52f8a75009a25740388a6b113a29ec23386571152092c0648203143101c603881cd029a29d2038c02701ee04148448a75027212f403883591b6610c407f4139820a4c3c24e8a7106b2162495640f781ee139453a4105809a25740828a75039a11dc01381bb2112056453e8a71093e059452f8311027218944564165820a4b0453a414d830603da082c47301ee053461f40ff88e601c407b84d5009a059409580ff05f6041453d41658b5e1b820a6c65101ed04162358f4880e303dc98786f50dfa1c0c336807124ad03de53e80f70932128424d802702ca29c207bc4d5009a03dc0828a5f06220bec837410588e6074422040f7838e1232064c8db0622009c07b819b019103de3598a5f261e4a445668a4b05d20bac50c8a7b029a19140f7818a8193297c39184d5009a0bec4ae81c3261e06940b78a71183620147c093a701921e3478a8105143103260a58067036603dc06481b684f713f443b84bd0db509462568b10821b07340868a2f040712fc0b0410d86ba088c49d81cd021a4b64101880d0d7a153c107c94900f20b42101c93b039a297408692d9009a25ec0368223192a0064111820d00aa15f41078ad6821b01340e6897b021a080c560410da5b2094408642658cee44b2129c483066905960b2826484730904146423399de34cc66f8d2b0466027a11ac283047102ae39180aa80d708ec11a820f008e005c30090b70b3a181403587272262094c45a830d04bb13445344253841e180480b83cf02c1090e72b8d4b1cb6379c3068e18847b0e1c74d8b1d1ab108ee10792f4846b083c97a8ae3041f000c4a441e58daa0aa2095c473025504de2ed80a680ff04dc15640358a1201fa012c7e900690056012801482b311bc0ac41a983d62a8a0abc52d07fd04c60f2815680e316bc03840dda61e0c1a03fc4f90d75007e2ab8f60803300647b7801e8033006400fc01f05a1006603f804d0292010c20f93c7261e0b0c47a8029003e0b2c2f88539202e006406e85ad04ba14343358f6081bb014c00f80dd08fa02f41e1805081bb01340c481df066e18a435485b10886178c467407f809a23d4021930f058600a480b8147077e16f41e484290c76014405e89e4803f11f403c801f041e013402a85070261007e2de885700fe005c00f85db035222cc098401f80fe4ecc00b82c3046a0f1c98785ab0a6a083c3c185bd10ae01fc21b8473002e0154098917d11660d3489780dd003d08d621b823504161f4a11ac07f086e2282107d231086e11cc8798f6082bb0574203848083934c3c4c383a9166205a427c835907a20f4c2e081c90dfe12d424780d121e107261d48f7327aa069c0e44169875205a426e86f114fe26ac1ad86b507a20f4c06193cc840b081411a8001041e005c2018a42846b2104520420f880a253a102c04d1486) (ReplayFast.packedGroup 6 0x59c25340618032088c03381da8043176c01a801b0032000c02c930f0086012c2ce8149028e02540108117084e16f401a806b00c10086041801b222e010c01a8019000601640a385db261e052404a80212842167402583f70b7223cc09a82270b7a0972041c01b008600d400c8059028e176c9878149012a012c2dc81190bb60b1c08483f703ee0adc035818109a2352471b8b1d1c91006e0418003048e16f404180e90a7243cc03185570006176c987859d03f216ac30f88e7028a0aec8d7801b222503a604180030491020e2ed8083006a14b42fd82570192162c12f81b1025e03a416440838106033c0ad83bf04d9020e01a845501c2445c22b8363025e0b8c84e9113057e187a01ac5bd002e00d40a88f6f11ea042c16885350d0e0b2404188630e324ab42a988e88107005c2de803502a2042c2aa8f6f05a20b0c06685ab0a6a04ec987867f11de020c4f9410b802e16f401a815102fe23d463480cd1ede47b42458f730786471a04cc2dd021500d601a90f3028500d604c82e505364c3c01a8fa91f66188409885150b1a05fc58c41318a7214d416840998b7a02642ab90f3282e46bc4fe80e50b1e2c648898097053630d42ce8ff7261e16d430f88cf08460c2c3158152813316f414d8245048e010c0528c690286269c09d81310b1e30c43b381bb03f6074c1b180170b3a129404c41318b560a6c12285390286005c98782d7134e16f403584db048e31a402c804322fa16745b3804b0c6e05740988423026d05760ae842f0131057698783d307760c3400084d101b244b20a1c29b048e01642de8245014a0dac1b78505038604c614d806b09b6010c8be930f0096050c09b833b09a2114204cc2650001006e0989240800b057484483bf0d2a4c3c29b8099086e00143788f9502d20b42002c15d21121a541df85c306b602649878437000a02dc13d8f94800b0574356850521121a541e483bf0b5e170c1ad8099261e14dc21b84290d62001400d836f0cfe24f2002c4370a6e0f34987898f0c4e0fbc1509097033e20e4453817100ce012c111800481330574844835b077e0f2434a930f0a6e02644c782b11186189a04cc15d21120d6c34a83bf07e2170c1e6930f0a6e0544028809882bb0cdc0ae41698096229a0aec233066e0efc9878537130e0d6c2d8815d009605a445388ef1f2a43cc37b85e3123205ec12380550a0d05a64c3930f0c4e006c0f7415d8b62261c1df930f02ba019c065805100120be40f18223152e00140bf415d8a6e0f240c483bf0b62261c9878169114e3e5437b85e3123208b4270815c846708cc17d418987920f340c442338a6e0efc13793cd25b6261c9ea8f95033e1232101c3bf001e011413c420180aa091c0ad850682bb141c0ae89ce813f14a404f41f388fe07cc23f820102a205fc0da842d00e60ef46108a968403054400781f388721a6a0f1c359117d076e21b8004837315ac3c782bb11d9005623980148347484c3f2864682d715742b0820482bf14940fa410780f2054206dc68711de1bc4620404b81b617cc026804b0be2015419b81f701ef03dc00040db8a7e17cc02581e3052600040268107078208ec0af8437058e0f2c06d84310c7e19440c281db0372261c27184bb0ab205ac894418591e629820afc04d020e1d542f981a3064e0f2c1e080db0d7229940b0815f030a19da0d1c107047601342bf8000820f013400085f3034607cc1df8337020d07ce3aa80730346013429f80010be6012c0f181f3085210dc219847f07420cdc89680070f9a26149ac89150cf205f444f8e9283e714fc2f9804d03460a4c90f81db00020cdc89680bd020e19dc61a863f1215076e0008321066e10c4214869b04c9068e026853f00020a4c3aa804b03c6445c0ed805103de0cdc04c814908e610a42198801152e23cc05b82b701b6459c19281a30545026604c817f21d62cac13182f483df0fb41f7898f0b32037c31f84b883b70cdc1df853f0526445c3f985f30c0201340008abb05f50616043912882fb3a1433c8e2a810710bc2614037a2622562002c3c9077e076c00c842903de080c0028083040200dc119852902fa351c0f987731f1e08e46bd8d771afa12141d183df030a35b211cc52903e61dd439e8779104a1dcc7c791cd0cf213d4279860b0aca0e941fc8d7282fb076c1008233085207bc1df80190406001404183c901d61dcc3bd87790eea3e3c3c088250e7a461c0be85291e9e3d0c76791cd0cf213d4279856507f20e92119c42903de0efc00c8203000a0f246ae82331e96226c7a34233885207bc1df80190406001410083c9122a357401b8083077e00641018429079208cc7a98ed31eaa05dc26f87730ef63e3c3a787fb23bd08ce6ae8083077e006410183c904663d6c76e84df0ee63e3c3ef83a709ea1fb2119c89b1ab908060f78429077e00641018005077e00641018429040234f469f818506fa34ea100c3bf0032080c21483c90402376c6e8837d030a3702100c89b08520efc00c82031bb237341be81851b7900161e483cd000a33c46728cd1057a33bc6798ced0a36484c3058200800b0f340028d5d1a5e293c69a400587920f34294823319c2351c66f8cdd0cf2182c2429213106620f43ef877d082200143fe42338a520f241e68129047234c433c8232847303ac3bc8825079a461c696867909de)) (q (ReplayFast.packedGroup 6 0x50407b40cb803603c465d40618b86018c00d8223034a16c42e081f70196035407d824900c2000407983c301c503ce1f8800927aa0fb40a291ae81c709bc9de80e31491032e01293fa80c7018c2d88151004e032c0c0802500ee01cc498801b034a06e405340cb82a2009c00d81a500c61a6c17383bf0195018e0e2801b00c615f400d80f3025f0154091c105000103ce00d8075825e069489b813280c7170403180d50192006c5b4814d029d018e0e2801b0b86459c39c8063029e44dc07986ff259e07dc03a40f38036170c8b38739038a03cc031c5b1282e43cc03185570246072c30780f68397179c98941c5838a072609582e6838b006c15281d90af906d63fc80bc830314b400d886d049e05340d2414f80360692095c005000103561228027048d024601382d08027004c0e54085810e065c1eb400f83d20212001c1b5047e003c2f98003222e0354056932d038a024409583ad0fee060414a8187000104ae06a800f036a000c0a740d5836a14c4007847f03e605fc0e480d50bbe3e5206ac12b01aa2b3c96683f4839315ac23f83ab075a035406388c3037d07060e0807e83734c3c0dc404d809a1f8a0e3d30f12cd071698782028133013404c41c3809a0802085d30f0215038e02680e281b74c3c06d4185a61e0612044d30f011106fe987862a8377013443441b7a61e06da0a6d30f0299062e987818a836301340e441a1809a44b207dd30f01f5066602681f0832b013414e4193809a1a02081d30f0205062698784e6830f013417d40a1a61e02820c0d30f06e505ee026860682e701341924171a61e10620abd30f02ad059e98788d882c74c3c3884161a61e21e20aec04d077102de98780b682474c3c16b4121a61e16a2068c04d01a10476987884a822b4c3c08a4117809a22ca086c04d033103de98787c681ab4c3c3c740c7a61e116205cc04d225102ae026898a81534c3c2fa40a5809a031a014d30f0051023e026895e811b01344cc4085809a25f203fc04d127d010e026899c807301344bd403788f615f2013c085028e18ec00080ab006e01340218039010a009c2199167015201fc06a8a36808712f40134039810a02ac02180390306045a01cc085009a021c01384330152010c01c80c7039a02e47b0403983ee02aa01bc0a90129009e0548095004e02a4749802d0071009e01c80850156012c08e80a9261e00dc01381df07b204340cb808c804f02ac08e80371ab6334c0218073261e10640ef8d49050607dc01340378156047407b81df009a010c039930f0832000419b88a301c600dc1584039808602ac039804b023a4c3c20c80f71caa352c01c810f058e386201cc0ab1a9633ec0bb80850072051c0a485f11c6e04843af874b242a381404781f7046a39640529420823b02ac042804302c2045e0fb80c0821b00f409187610f7221ec1a28e9881ef012c07b810d1a8e38d4711930f0156021404388850c55043698780ab010a03dc043862b009602a42f8810d023a110a086c109048608f400040f7809602ac054808508fa110c02681dd02924c3c1e981970c56045c1f58f608183013404380c6815702140a3863b015217c402a80c08153021402182410a6617cc05480790afa01a42ec8841009a4f2c07c408581ee0904054857d0c9e0212054c24101f902160b6804d008603dc120841f03a63c540b182c30a6617c447885f30152459c987806704e21b940868085081e20344528405015612246aa81bf02ea1f3a086c1e11c5903de02582e68183010c02680f6817317c402680b90482025404c800100b2010c8b3804b261e28dc06a822f038e03043ac80c504a60bec45c8405080e043418f8af881ab07dc17d81d101a900de2f8804d0172090402580590086459c0008a37045e0254844809902ba170c25e8037062e0a8a0aec04b12dd0566168816702b205740b48167261e0914a0b847302fe10f429d80da82d32b3c879824482cf4c3c02c8431059204740b3415d80b2013405c815c82cf0f440ca83da82bb082c1104159959e152c610809a82a74ec43514143858e00c209dc095027100160268004826f064c04a40058036001209ad30f0036068456a411982fe439c2e4402d870e000200bc09504de006c78a884f002e000c161826f0082031c107802c821701dc0e988d481f303e400d847f03d903e604a801722fa000430388b3225a0bbc92889f881d300c404a40d982e6056205cc043278d02ce00d86028133445c0ee40958036180201ac1870037025414d803500360aac7ea40358132000400b85bd012a0a6c61a91e5225a1a548b3803501b1026604a94230536006c1e48f60812b16f404a801b1ec2000400d85b9077e3f542da83c901060f3404a801701721bdc0599053013102ce2f2930f085210dc36882b901de45f405940b9812a000400d85b9077e3f541e483cd002e42dc9f9803508522a2a04cc755197622ca04ac5ab000601e400c80950eaa0b2412f801c812b000c2da889d1345020e025806080431b4c07c401b8b7a006ca0b802102b60f2400b81c50106000457f88b28107000c1234035813221a2010c01b249200d48f684530aa636ca00dc01b004217c42ab930f01061ddc05c4083806a006c00c80210aae49ac879930f0b6a16ac0a291af13fa039488980830111008601a801b0032000c01082448107) (ReplayFast.packedGroup 6 0x69201dc07925d900d615091fc803b00746548035102a3a3a01ac0111ab600746548e33005e00ec01a8429086e10cc7438e9d035e3a540888299024e073c6f8875d090a013c11587471ce201bc1e080ec806b007465480351d3201261ca8000806b004400e8ca91c66366c118803b1ab601e42988e9d27ca19cc01a403b9c6600746548e590076366c118886e807700446ad801d10123a6403c8e9d227e08242a58e590a660a6458e8b89013a044470f824d1d0d0076008803b0446009c6cd801d1cb202ec2be8c0904de227201dc0271b3600740514035813e2a6200ec0271b36000c74c8d5b1c66137c3bd87810076470c743843105a1006e0fe81ff042e1b7a008c0950022006c0138135006a056c7ff80948023004409a801c803700441684017870a0002008c135066e004401a801b012a026c03c854b0a9a15240248059002e45f442f911f052a29b414f8e2c80b3041c04a4049812a01e4020c02702a100e62a58271036d0046420804100720004008803500ce45f4034802306aa03e40088067006a0104000803922fa01a401183550aaa025403c8736808300d40088555041a1cb40c784cd018e004401c803522b2020400180f88073004401a804100f6014c03a4015878a3822008c0110e5a02cc01c8011002a01e42b680350dfe17740d9803102b500e6008872d0d3a067400840158102004600a805d002202d401c4011802a00d4008804902b6033c9b64039802a017402c801b1c6632548be81370bd602a4420803900c2388c1e583c1029638bc0cd819f0002025404880af163206840dd817b0ab602b424a91090d8627d4341406184de148c01991e906ae389c3db83c5103a38bc2768e2080b3402c05880bf0151004600a805d0bba3fac02c801500c217740ad88a7054e17bc008812d0f260542008c01105a101862ee8feb006a01241ac80a9029602540cf902f120101760a8806b08e6361c6a3803b00c217747f580e100ba38940248e2306ee38c4042c07905a101860358d87003638cc01a85eb00c203440eb8e01011647640cc815a802b00540a88473010a018406880a1086e03a2050c03502b643cc8468cb8810b00540a884730bba3fac070805d009232e403c806b05a1017605080a4802b45f401a8001012a005402e884100d3045c0d082ef02f500560ad80af018602d49b790f3002a0402030c3532015004603c801080b302fc0504051825609bc173852d0132018c03440239c46002664a8027192a032c004800100463252014c2230006079a011ce2d0722000c7184009801200040288003005236941e083bd1a2e3b643618022805301440018029019a00341e085ed06fa0b3c1de8df304520212014c5ed032e10dc022800304460df41e083bd010a0164214833702e200a46a381090252474401a806102ee368a042c2cf1a1a3ae414085d480a310dc02280031dc23b341be83c1077a3afc68c8edd042a00d40778d4702ee0cdc0304009886600042398c01028e036c0228083017a02141ac805100122a5c0148121034e45e206dc0030129032e64a808300063b7c76580cb072238b206ac059086214ec0bf832101b62a5a065cc9501063b2c0018edf086e3a7406580cd06fa3af2065c0831b4e351c01d822301d61dec3c0842923863b42064c249197604ea060c041018102260a38088816f006c2be40af8036237204cc01b2799024600d93b881070cdc00f40238a4a3ed4011908280eb15547ba4063a2b2007a030c15d0806018a01cc10d0b8e07040ca4025880e100c01c4021921a19ec12c401f803e006c0108025068214b403a402580c2007c00d8021004a14d496d80af065201d60d2817f0121009604180610d36007c010801b004a4f3423891a680c3007c00d802500ea00849e6928b01ca0fac0cf81a70c92018406a84650ce2026432a8a650e71026603a801f003600849e6802525160394030813f0a7214dc06a819f034e119406f912f0c9200040c381610082026203ac02500ea0354a0b801f004204c40484099837a105a048c01b0b8a4b6c4b94075803e008400d8877279a018426080e30391018600d8025019e04ba012c12b1ec10086030801f00ea0094463801f0036008403a910d019206941f981a7054a153404c85af21de3ff439581830002001415186a280eb018406a80750122020e000800525d901d62df801f003606ac0f28617034a179c158811b06bd0086030872500ea03542df85af020600840b3407580c2007c00d8165097a055c0c54063880a0842030c183003606942df84bd00c21c940b180631156062c9bf801904ae1cc4359801b003e000400282a302a5018e31a86d303120ac2030c01b0afa000400282e700324bb200fc0b700c2006c00f80630afa015409c406381aa0094168401f8196006c03a80b700c2018c00d85c109c2020c1d780f1003e03da078c0b70eed032e06580f1042616c42e080f7056a071a078c0b700c2018c00d857d01c7006465d81228197217c53b80e2816f0a1c29c81f703fa032c05b82c10282217c071c66f01ed02de065801b0a7207f40fb8287144606942d89055038e050415980b70239032e0fb82870196006c0d290550265032e00d81f70a7201840138277025d018600d80610b82069403180190002001408280cb050e07f482a80fd0386087409983ad042e))) (q (q (ReplayFast.packedGroup 6 0x6c23f801700210006000803480430004023401f8002121a00ec0011b31006e0008d8a802300046ca400f800234da005c001190d00260008d86800f00046ce40059b26000601b8337000a01a4000800900160f0401880070a76035431f814d0035002e0f58001003e311c00480b5001600840df805c8013007c0f582948003002432581eb0016003c0048003000211fc4934001859a01dc8ac857100c60014008847902d2000402680530b320f1414a4011859a01dc0398931000600040269353014d0026005800f000600240e984e5003a01e40bf810b096e414c07386f312d900260f5800b001e0014001801f0002014c00881550012051c0a4803b037e00860848060801307ac00280f500420022008c0790a5e05fc008401d800611f4456400f80664564032400b80b200bc02b822300f600ac0f580450092459c00780050052016c033801d0a4a057c3bd87810e9e1eec3f88025068a28f4030802319f604940bb810f0222002c1778e551c32394421391ef121a111c000840508d90166017822309ca43cc02f802908fa4d7a024c057003e422400c81d3073605b48738619043e026412a93ce808b00bc02b8223008a007c00c81d3023101168b3800f000a016c0f58291003a011444e80590092383c7188d0505de20fc287808e808b088c148889d006500be11180050052016c0f58055155201ac0178291008a00ca035c063016d00be2638aa907b60f5404b813d222e12ac017404984460122030c1eb007e00140fa87891479016e02d82230aaa00a44fc405b8446153c111800303d608341128005181101460028068808b45640294025803e1242007c33700020094007400980c20024202800c8083158c02e403b816a03fa01acf6100f2086a001c003006d00c621b8030800b00140a88045008200144278e11011609bc1ae80b8800b0114020827f00a200d421b8004806b01440008041008a032401d8e11109e09bc027808b0172073421a805b07a2056401a405180f2013e02282d0807701140208e11109e09bc0c18199032600ec168404184de007c027847d0081013e00f81cd079e506c0608036808b009c01b40418082213c00f8b6300a100c60188006806f00dc976806b02a100de0a8804f26de00dc23f8112806f013c9b7804508de05bc01b404f88fa0004298802f114e11fc027406b886e001a022c00102a2021465d8249008901a6029800080cb01140004061880e100c0464011802206d201bc011006d0136008804c80bf004403e405d802204e202dc011036101660088070801f004400740538022061a027c0110ff1012e00888668093004406b404580220412021c011265d00be00880bc801b0044021400980222bda002c005005e07ac0248067001219dc34d8083135200a4102923f048a01cc3bc879f05e20b4c0064007800a19dc024802900ce002401781eb000e020c4d4923f0ef21e7c17882d30d3608140398245001b004401480831352011400080ab039610340534007800a355401e8d58800b01240028359000d001600880490052012c0028087037e04e2002c011009601240148005011204e2002c011005e020c00681eb03520012025c02f009200a404189a908190016148800500e1003601781eb009200a404189a91ab20034025826f14e64da406080d90111012e0178e9b00963562006c04900523a6c0178d5901d61dcc3bf81eb0292051c0418067001209f400680cd00a637bc732818d040e0b5416982971c3a024c9b4804b8f1610a47424049802200bc0f58cbb049204e2002c001000a17b400e402f805e0004023802700920e546554049808e009c000802f00920e541c88ca28093011c0138001005e001400e8519085210cc1ca80091902328465286790222484c0d1883b090a1e0464e8859078231e2023c0110192011c014938f027211cc0b4404794620002017cd99008e04ac00e8519004e329c74d8433085235647498e85005e48747224047804e329c40a8e8c807b0e440004033802215f200ac93303ee005200dc0110349005600880470516007400d828504de012400a804b028600cc6558e351d3608dc09c40338a321b140a88429078200cc40f88251f6e05f4277403397ee3e2470440158036011c024828b003a0a1413780151aba1b146a185851a96016401980271901005600d804700920a2c00e828504de013c00a8e131cb6148c01e85a1068a1ed43db87871f1e207406283c5096e000473991b507fa10047d5807e80b3148c02c4015802209bc14582850036011c024804f003a1b1400a8e050b0a0f1425b8f8b0002393440d80d311ed0056145801d0036011c02486c504de0a1402785d10b0a160c00a404f803a013c27a85851c0a384c706803d1091013e23a801d009e396c291803d00b33eec1a2404f803a14842e88e5502f221c42d24049809239140a18533004e00440a94049804e012464b40478596006e0138011050a011c31f864b058e14f400d86310b2209d40d381ad023e10ac2188c9880374c54008828b050a02d4023863f058e14f4027805900be006c08a83ab0349016600883710aa2086402d83f30349013e023853d058e18fc0278011078210c40c281a4809f0a1406280b522ce011c32582c70002016405488a7009d016606e81731511013e008810500ca01542bb801106ce) (ReplayFast.packedGroup 2 0x1040b5800d00da00cc02a800b0026006400b800100660074008805d071600a400d400183ee005c002800305a2010c01c8000800b00740028007007a0042003c01d086e00b400d40058492002400e800f000e008478c8679003600fc00f8191071605a400284530021005e3258017004e16ea00bc3270006)) (q (ReplayFast.packedGroup 1 0x356471881751276459c0a8840f086e2e540ea902a8007000400b805d02d60104006806d0006009c00a8c9718f224ec64081750095000e00b800100ba) (ReplayFast.packedGroup 0 0x66e01440278017000200cc001801d1c8a009c00a82c71a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27972 : (runProg 6 (evenMask 217) (s27972,get4 s27972 0) p27972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z5188,Z913,Z913⟩,⟨Z2040,(R Z6479 u92 92),Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7399 u24 24) u88 88) u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5446,Z1095,Z1095⟩,⟨(R u76 Z2287 76),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3094,(R (R Z7552 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4540,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1490,(R Z5960 u74 74),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),(R Z7727 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4858,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u36 Z1826 36),Z6202,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2700,(R (R Z7174 u24 24) u88 88),Z2700,Z2700⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5243,Z969,Z969⟩,⟨Z2122,Z6551,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4184,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1171,Z5655,Z1171,Z1171⟩,⟨Z2364,(R (R Z6800 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3124,(R (R Z7634 u92 92) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4696,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1516,Z6040,Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z7015,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),Z7768,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5057,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z6256,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R Z7233 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1012,Z5308,Z1012,Z1012⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6595,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3002,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z291 102),Z4282,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1277,Z5747,Z1277,Z1277⟩,⟨(R u102 Z2394 102),Z6848,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3182,(R (R Z7660 u92 92) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),Z4765,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6096,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2594,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2594,Z2594⟩,⟨Z3324,(R Z7818 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z5084,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2798 102),Z7261,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5371,Z1063,Z1063⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4428,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1389 u92 92),Z5855,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2479,(R Z6898 u74 74),Z2479,Z2479⟩,⟨(R Z3228 u94 94),(R Z7686 u92 92),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4798,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z6148 u74 74),Z1791,Z1791⟩,⟨(R u36 Z2666 36),(R (R (R Z7111 u74 74) u92 92) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5143,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R (R Z6390 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u127 Z2847 127),Z7292,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z5192,Z941,Z941⟩,⟨Z2050,(R Z6494 u94 94),Z2050,Z2050⟩,⟨Z2912,(R (R Z7403 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z4126,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,Z5484,Z1112,Z1112⟩,⟨Z2318,Z6756,Z2318,Z2318⟩,⟨Z3099,(R (R Z7556 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨(R Z1495 u94 94),(R (R Z5974 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R Z7734 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4880,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u36 Z1831 36),Z6210,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,Z5257,Z974,Z974⟩,⟨(R u106 Z2164 106),Z6559,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2976,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z273 u38 38),Z4204,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),Z5662,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2375 106),(R (R Z6804 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3136 63),(R (R Z7640 u92 92) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4714,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6056 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7021 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R Z7779 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5065,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z6292,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,(R Z7239 u94 94),Z2781,Z2781⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5341,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,⟨(R u90 Z3006 90),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z300,Z4298,Z300,Z300⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),Z5751,(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6853,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,(R (R Z7670 u92 92) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z609 76),Z4776,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6108 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z7823 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),Z5094,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2808 63),Z7267,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3658⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3922,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1072,Z5404,Z1072,Z1072⟩,⟨(R u36 Z2250 36),Z6679,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3056 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4456,Z353,Z353⟩,⟨Z1399,Z5860,Z1399,Z1399⟩,⟨(R Z2504 u104 104),Z6909,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4812,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1812 u100 100),(R Z6163 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,(R (R Z7130 u74 74) u104 104),Z2680,Z2680⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5147,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z6398 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2855,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2855,Z2855⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,Z5197,Z951,Z951⟩,⟨(R Z2108 u42 42),(R Z6515 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1125 u88 88),Z5602,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2343,(R (R Z6765 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3109,(R (R Z7560 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z415 1),Z4644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1502,Z6011,Z1502,Z1502⟩,⟨(R u113 Z2538 113),(R Z6976 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z7740,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4893,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1835 36),Z6222,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5265,Z984,Z984⟩,⟨(R u106 Z2170 106),Z6571,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7509 u24 24) u88 88) u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z281,Z4236,Z281,Z281⟩,⟨(R u90 Z1262 90),Z5706,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2381 106),(R Z6826 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3153 127),(R (R Z7645 u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4728,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z7031,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),Z7792,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5072,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),Z6312,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2789 102),Z7252,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,Z5355,Z1046,Z1046⟩,⟨Z2214,Z6624,Z2214,Z2214⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7525 u24 24) u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4312,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),Z5828,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6884 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,(R Z7676 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4783,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6124 u74 74) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z7838,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5126,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2820 63),(R Z7274 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3984,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1081,Z5409,Z1081,Z1081⟩,⟨(R u106 Z2271 106),Z6700,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3063 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z375,Z4472,Z375,Z375⟩,⟨(R (R Z1418 u12 12) u26 26),Z5865,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2512 49),Z6914,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3247 63),(R (R Z7712 u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4836,Z669,Z669⟩,⟨Z1817,Z6176,Z1817,Z1817⟩,⟨Z2688,(R Z7149 u74 74),Z2688,Z2688⟩,Z3467⟩,⟨⟨Z887,Z5171,Z887,Z887⟩,⟨(R Z2027 u104 104),Z6416,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2882 u24 24),(R (R Z7318 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,Z5205,Z964,Z964⟩,⟨(R u106 Z2115 106),Z6536,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2952 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨(R Z1150 u24 24),Z5628,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2348,(R (R Z6796 u24 24) u88 88),Z2348,Z2348⟩,⟨(R Z3120 u92 92),(R (R Z7564 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),Z4686,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,(R Z6031 u74 74),Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R Z6981 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z7760,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4899,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1839 36),Z6232,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2750,(R (R Z7212 u24 24) u88 88),Z2750,Z2750⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u24 24),Z5291,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2179 106),Z6583,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u90 Z2995 90),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z285,Z4256,Z285,Z285⟩,⟨(R u90 Z1268 90),Z5738,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2388 102),Z6839,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3164 127),(R Z7656 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4757,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1630 u24 24),Z6080,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2574 113),(R Z7043 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,Z7805,Z3316,Z3316⟩⟩,⟨⟨Z758,Z5077,Z758,Z758⟩,⟨Z1913,(R (R Z6350 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u102 Z2793 102),Z7257,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,Z5362,Z1053,Z1053⟩,⟨Z2236,(R Z6652 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4340,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z5834,Z1364,Z1364⟩,⟨Z2475,(R Z6893 u74 74),Z2475,Z2475⟩,⟨Z3224,(R Z7682 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),Z4793,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6139 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2645,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2645,Z2645⟩,⟨Z3399,Z7848,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z794 79),Z5135,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1975 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),Z7280,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4004,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1085,Z5414,Z1085,Z1085⟩,⟨(R u76 Z2278 76),(R (R Z6717 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3086,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z379 u24 24),Z4508,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1469,Z5870,Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R Z7719 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4853,Z690,Z690⟩,⟨(R u36 Z1822 36),Z6196,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2696 u100 100),(R (R Z7156 u74 74) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3493⟩,⟨⟨(R u90 Z904 90),Z5184,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z2036 36),(R Z6456 u92 92),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2886,(R (R Z7346 u94 94) u104 104),Z2886,Z2886⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨(R u36 Z2047 36),(R Z6487 u92 92),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z4048,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,Z5456,Z1096,Z1096⟩,⟨Z2295,(R Z6740 u74 74),Z2295,Z2295⟩,⟨Z3095,(R (R Z7553 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4544,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1491,Z5963,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z7729 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4877,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u36 Z1828 36),Z6204,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),(R Z7181 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5244,Z970,Z970⟩,⟨Z2125,Z6552,Z2125,Z2125⟩,⟨Z2961,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),Z4188,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),Z5659,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6801 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),(R (R (R Z7636 u92 92) u94 94) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4704,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1520,Z6044,Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R Z7016 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),Z7770,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5060,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),Z6260,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),(R Z7234 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5310,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6596,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3003 106),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u102 Z292 102),Z4284,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1280,Z5748,Z1280,Z1280⟩,⟨Z2401,(R Z6849 u104 104),Z2401,Z2401⟩,⟨Z3194,(R Z7662 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4767,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,Z6100,Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7819 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z5085,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1958 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2799 102),Z7262,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,Z5372,Z1069,Z1069⟩,⟨Z2242,Z6670,Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4440,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),Z5856,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2501 u104 104),(R (R Z6903 u24 24) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R Z3229 u94 94),(R Z7687 u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4802,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z6151 u74 74),Z1808,Z1808⟩,⟨(R u36 Z2667 36),(R (R Z7114 u74 74) u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5144,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1999,(R (R Z6392 u24 24) u88 88),Z1999,Z1999⟩,⟨(R u127 Z2849 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z948,Z5193,Z948,Z948⟩,⟨Z2095,(R Z6496 u94 94),Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4127,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1121,Z5495,Z1121,Z1121⟩,⟨Z2319,(R Z6757 u104 104),Z2319,Z2319⟩,⟨Z3100,(R (R Z7557 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z408 1),Z4632,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1496 u94 94),Z5991,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6971 u92 92) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z7736,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4881,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u36 Z1832 36),Z6212,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2731 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z978,Z5260,Z978,Z978⟩,⟨(R u106 Z2165 106),Z6562,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2986 u42 42),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z275,Z4212,Z275,Z275⟩,⟨Z1235,Z5693,Z1235,Z1235⟩,⟨(R u102 Z2376 102),(R (R Z6805 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),(R (R Z7641 u92 92) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4716,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6059 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z7023,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),Z7786,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5067,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),(R (R Z7241 u94 94) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5349,Z1023,Z1023⟩,⟨Z2192,Z6611,Z2192,Z2192⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7522 u24 24) u88 88),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4300,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),Z5752,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6857,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,(R (R Z7671 u92 92) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4780,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6112 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7829 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),Z5115,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1968 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),Z7269,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3930,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1074,Z5405,Z1074,Z1074⟩,⟨(R u36 Z2259 36),Z6683,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3057 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z357,Z4460,Z357,Z357⟩,⟨Z1401,Z5862,Z1401,Z1401⟩,⟨(R Z2505 u104 104),(R Z6910 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3239 63),(R Z7699 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1813 u100 100),(R Z6164 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,(R Z7137 u74 74),Z2682,Z2682⟩,Z3458⟩,⟨⟨Z864,Z5167,Z864,Z864⟩,⟨Z2016,(R (R Z6399 u24 24) u88 88),Z2016,Z2016⟩,⟨Z2859,(R (R Z7315 u24 24) u88 88),Z2859,Z2859⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,Z5200,Z952,Z952⟩,⟨(R u106 Z2110 106),(R Z6528 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5604,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2344,(R (R Z6779 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3111,(R (R Z7561 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z6015,Z1503,Z1503⟩,⟨(R u113 Z2539 113),(R Z6977 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R Z7748 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4894,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u36 Z1836 36),Z6226,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2743 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5267,Z985,Z985⟩,⟨(R u106 Z2173 106),(R Z6576 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R (R Z7510 u24 24) u88 88) u92 92),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z282 102),Z4240,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),Z5707,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2382 102),(R Z6829 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),(R Z7649 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4732,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6072,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z7033,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),(R Z7797 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5073,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1907 102),Z6339,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2790,Z7254,Z2790,Z2790⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,Z5359,Z1048,Z1048⟩,⟨Z2217,Z6628,Z2217,Z2217⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7526 u24 24) u88 88),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5831,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z7677 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4786,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6130 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z7839,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5127,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2823 63),(R Z7275 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3988,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1082,Z5411,Z1082,Z1082⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6712,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3071,(R (R Z7545 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z376 u24 24),Z4484,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1447,Z5867,Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6916,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z7714 u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨(R u36 Z1819 36),(R (R Z6178 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2691,(R (R Z7152 u74 74) u104 104),Z2691,Z2691⟩,Z3488⟩,⟨⟨(R Z888 u26 26),Z5178,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2028 u104 104),Z6428,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),(R Z7334 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,Z5206,Z965,Z965⟩,⟨(R u106 Z2116 106),Z6539,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2953 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R Z1153 u24 24),Z5638,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2351,(R (R Z6797 u24 24) u88 88),Z2351,Z2351⟩,⟨(R Z3121 u92 92),(R (R Z7565 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z450 65),Z4688,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z6032 u74 74),Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z6985 u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z7763,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4900,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1843 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2753,(R (R Z7213 u24 24) u88 88),Z2753,Z2753⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5299,Z999,Z999⟩,⟨(R u106 Z2183 106),Z6584,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4264,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1271 90),Z5739,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u102 Z2389 102),(R Z6841 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3165 127),(R Z7657 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4760,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1631 u24 24),Z6083,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z7044 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z7807,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z5080,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R (R Z6353 u24 24) u88 88) u92 92),Z1923,Z1923⟩,⟨Z2794,(R Z7258 u104 104),Z2794,Z2794⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,Z5365,Z1057,Z1057⟩,⟨Z2237,Z6659,Z2237,Z2237⟩,⟨(R u63 Z3031 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4356,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z5835,Z1366,Z1366⟩,⟨Z2476,(R (R Z6894 u74 74) u104 104),Z2476,Z2476⟩,⟨(R Z3225 u94 94),(R Z7683 u92 92),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4795,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6140 u74 74),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2647,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2647,Z2647⟩,⟨Z3412,Z7850,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5136,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6383 u24 24) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2840 127),Z7287,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4008,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1086,Z5415,Z1086,Z1086⟩,⟨(R u106 Z2280 106),Z6725,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3087,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z380,Z4524,Z380,Z380⟩,⟨Z1470,Z5871,Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),(R Z7723 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,Z4855,Z691,Z691⟩,⟨(R u36 Z1823 36),Z6198,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2697 u100 100),(R Z7160 u74 74),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3495⟩,⟨⟨(R u90 Z905 90),Z5185,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z2037 36),(R Z6460 u92 92),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2896,(R Z7349 u94 94),Z2896,Z2896⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5190,Z922,Z922⟩,⟨(R u36 Z2048 36),(R Z6488 u92 92),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7401 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4124,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1108,Z5458,Z1108,Z1108⟩,⟨Z2300,(R (R Z6741 u74 74) u104 104),Z2300,Z2300⟩,⟨Z3096,(R (R Z7554 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4548,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1492,Z5964,Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z7731 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4878,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u36 Z1829 36),(R Z6206 u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2707 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z5246,Z972,Z972⟩,⟨Z2135,Z6553,Z2135,Z2135⟩,⟨Z2965,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z271 u38 38),Z4190,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),Z5660,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6802 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7638 u92 92) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4708,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7017 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),Z7773,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z6272,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7235 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5312,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6600,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u90 Z3004 90),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z293 102),Z4292,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1287,Z5749,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6850,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,(R (R Z7667 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4771,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6102 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z7821 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),Z5086,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),(R (R Z6363 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2801,Z7264,Z2801,Z2801⟩,Z3654⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1070,Z5393,Z1070,Z1070⟩,⟨(R u36 Z2247 36),Z6672,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3050 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4448,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u92 92),Z5857,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2502 u104 104),(R Z6905 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3233 63),(R Z7688 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4805,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R Z6152 u74 74),Z1809,Z1809⟩,⟨Z2669,(R (R Z7119 u74 74) u94 94),Z2669,Z2669⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5145,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R (R Z6394 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z949,Z5195,Z949,Z949⟩,⟨(R Z2104 u42 42),(R Z6504 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4128,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5597,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2339,Z6758,Z2339,Z2339⟩,⟨Z3105,(R (R Z7558 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z411 1),Z4634,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1497 u94 94),Z5996,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6973 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),Z7737,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4882,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1833 36),Z6215,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2732 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z5262,Z979,Z979⟩,⟨(R u106 Z2167 106),Z6564,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R (R Z7507 u24 24) u88 88) u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z276,Z4224,Z276,Z276⟩,⟨(R Z1256 u26 26),Z5694,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6819 u92 92),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3151 127),(R (R Z7642 u92 92) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z7024,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),Z7788,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5070,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R (R Z6296 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2783,Z7248,Z2783,Z2783⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1025,Z5350,Z1025,Z1025⟩,⟨Z2205,Z6615,Z2205,Z2205⟩,⟨(R u106 Z3008 106),(R (R Z7523 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4306,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5824,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6863 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,(R (R Z7672 u92 92) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4781,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R Z7832 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z788 79),Z5116,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1969 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),(R Z7272 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3970,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1075,Z5406,Z1075,Z1075⟩,⟨(R (R Z2265 u12 12) u42 42),Z6688,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,Z4464,Z366,Z366⟩,⟨Z1403,Z5863,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6911,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7703 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4830,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),(R Z6168 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,(R Z7142 u74 74),Z2684,Z2684⟩,Z3460⟩,⟨⟨(R Z885 u26 26),Z5168,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2024 u104 104),(R Z6408 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R (R Z7316 u24 24) u88 88),Z2871,Z2871⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5202,Z961,Z961⟩,⟨(R u106 Z2112 106),(R Z6532 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2946 113),(R Z7461 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5605,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2345,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2345,Z2345⟩,⟨Z3114,(R (R Z7562 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z6019,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6978 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R Z7751 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4897,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1837 36),Z6227,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2744 113),(R (R Z7210 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5288,Z986,Z986⟩,⟨(R u106 Z2174 106),Z6579,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2992,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z283 102),Z4248,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1265 90),Z5728,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2383 102),(R Z6830 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),(R Z7652 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4752,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1606,(R Z6076 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z7035,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),(R Z7798 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5075,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z6344,Z1911,Z1911⟩,⟨(R u102 Z2791 102),Z7255,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,Z5360,Z1051,Z1051⟩,⟨Z2223,(R Z6632 u104 104),Z2223,Z2223⟩,⟨Z3018,(R (R Z7527 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4324,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z5832,Z1343,Z1343⟩,⟨Z2454,(R (R Z6889 u74 74) u92 92),Z2454,Z2454⟩,⟨Z3214,(R Z7679 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4788,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1712,(R Z6132 u74 74),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7841,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),Z5130,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6378 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z7276 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3992,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1083,Z5412,Z1083,Z1083⟩,⟨Z2274,(R Z6713 u74 74),Z2274,Z2274⟩,⟨Z3080,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z377 u24 24),Z4492,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1452,Z5868,Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R (R Z7716 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4848,Z688,Z688⟩,⟨(R u36 Z1820 36),(R (R Z6180 u24 24) u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2694 u100 100),(R (R Z7154 u74 74) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3489⟩,⟨⟨(R Z889 u26 26),Z5179,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2029,Z6444,Z2029,Z2029⟩,⟨(R Z2884 u24 24),(R (R Z7336 u92 92) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z5207,Z966,Z966⟩,⟨(R u106 Z2119 106),Z6547,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2955 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4176,Z261,Z261⟩,⟨(R Z1154 u24 24),Z5641,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2352,(R (R Z6798 u24 24) u88 88),Z2352,Z2352⟩,⟨(R Z3122 u92 92),(R (R Z7566 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1514,Z6034,Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R Z6994 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z7764,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1844 36),Z6244,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2768,(R (R Z7214 u24 24) u88 88),Z2768,Z2768⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,Z5301,Z1000,Z1000⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6587,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u90 Z2998 90),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z289 102),Z4268,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1273,Z5741,Z1273,Z1273⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6844,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3166 127),(R Z7658 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4763,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6087,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2576 113),(R (R Z7046 u74 74) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,Z7814,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z5082,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1955 102),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2795 102),Z7259,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,Z5369,Z1058,Z1058⟩,⟨Z2238,Z6663,Z2238,Z2238⟩,⟨(R u63 Z3036 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4364,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5836,Z1382,Z1382⟩,⟨Z2477,(R Z6895 u74 74),Z2477,Z2477⟩,⟨(R Z3226 u94 94),(R Z7684 u92 92),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4796,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R Z6144 u74 74) u104 104),Z1765,Z1765⟩,⟨(R u36 Z2664 36),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3413,Z7851,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R Z6386 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z7288,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3688⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,⟨Z1093,Z5416,Z1093,Z1093⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6730,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3091,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z390,Z4532,Z390,Z390⟩,⟨Z1471,Z5872,Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z7724 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4856,Z694,Z694⟩,⟨(R u36 Z1824 36),Z6199,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2698 u100 100),(R Z7167 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3496⟩,⟨⟨(R u90 Z907 90),Z5186,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2038,(R (R Z6468 u92 92) u104 104),Z2038,Z2038⟩,⟨(R Z2906 u104 104),(R Z7379 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5191,Z940,Z940⟩,⟨(R u36 Z2049 36),(R Z6492 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7402 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4125,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,Z5460,Z1109,Z1109⟩,⟨Z2312,(R (R Z6750 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3097,(R (R Z7555 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4552,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1494 u94 94),Z5968,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z7733,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4879,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u36 Z1830 36),(R Z6208 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5247,Z973,Z973⟩,⟨(R u106 Z2163 106),Z6555,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2966,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R Z272 u38 38),Z4196,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),Z5661,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6803 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7639 u92 92) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4712,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6048 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7018 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R Z7777 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5062,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z6288,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R Z7236 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5340,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,⟨(R u106 Z3005 106),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z294,Z4296,Z294,Z294⟩,⟨(R u90 Z1323 90),Z5750,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6852,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,(R (R Z7669 u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z600 76),Z4773,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6104 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z7822 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5087,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1960 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R Z7265 u104 104),Z2806,Z2806⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1071,Z5394,Z1071,Z1071⟩,⟨Z2248,Z6675,Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,Z4452,Z349,Z349⟩,⟨Z1393,Z5859,Z1393,Z1393⟩,⟨Z2503,Z6907,Z2503,Z2503⟩,⟨(R u63 Z3234 63),(R (R Z7690 u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4809,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1810,(R Z6159 u74 74),Z1810,Z1810⟩,⟨Z2678,(R (R (R Z7121 u74 74) u94 94) u104 104),Z2678,Z2678⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5146,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z6396 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,Z5196,Z950,Z950⟩,⟨(R Z2107 u42 42),(R Z6512 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5600,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2342,Z6760,Z2342,Z2342⟩,⟨Z3108,(R (R Z7559 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4636,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z6007,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z6975 u92 92) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z7738,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4890,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),Z6220,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5264,Z980,Z980⟩,⟨(R u106 Z2168 106),Z6566,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z277 102),Z4232,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1259 u26 26),Z5704,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2380 106),(R Z6820 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3152 127),(R Z7643 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4724,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6062,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z7026,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),Z7790,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5071,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),Z6310,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z7250 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,Z5352,Z1026,Z1026⟩,⟨Z2210,Z6623,Z2210,Z2210⟩,⟨(R u90 Z3009 90),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4308,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),Z5825,(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6866 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z7674 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4782,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z7837,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5125,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1970 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),(R Z7273 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3980,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R u106 Z2269 106),Z6695,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3062 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z368,Z4468,Z368,Z368⟩,⟨Z1412,Z5864,Z1412,Z1412⟩,⟨(R u49 Z2511 49),Z6913,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z7710 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4834,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),Z6174,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,(R (R Z7145 u74 74) u104 104),Z2686,Z2686⟩,Z3463⟩,⟨⟨(R Z886 u26 26),Z5169,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2025 u104 104),Z6412,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2880,(R (R Z7317 u24 24) u88 88),Z2880,Z2880⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,Z5204,Z963,Z963⟩,⟨(R u106 Z2113 106),Z6535,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2947 113),(R Z7470 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z5607,Z1129,Z1129⟩,⟨Z2347,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2347,Z2347⟩,⟨(R Z3119 u92 92),(R (R Z7563 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4680,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1508,Z6023,Z1508,Z1508⟩,⟨Z2541,(R Z6979 u92 92),Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z7755,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4898,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1838 36),Z6228,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2745 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5289,Z990,Z990⟩,⟨(R u106 Z2176 106),Z6580,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2994 106),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z284,Z4252,Z284,Z284⟩,⟨(R u90 Z1267 90),Z5731,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6832 u94 94) u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3163 127),(R (R Z7653 u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4756,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1629,Z6079,Z1629,Z1629⟩,⟨(R u113 Z2573 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),(R Z7799 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5076,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z6348,Z1912,Z1912⟩,⟨Z2792,Z7256,Z2792,Z2792⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,Z5361,Z1052,Z1052⟩,⟨Z2224,(R Z6636 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4328,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1350,Z5833,Z1350,Z1350⟩,⟨Z2465,(R Z6891 u74 74),Z2465,Z2465⟩,⟨Z3220,(R Z7680 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z618,Z4791,Z618,Z618⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6136 u74 74),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7842,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),Z5134,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6380 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z7277 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4000,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1084,Z5413,Z1084,Z1084⟩,⟨(R u76 Z2275 76),Z6714,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3085,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z378 u24 24),Z4500,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1456,Z5869,Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R (R Z7717 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4851,Z689,Z689⟩,⟨(R u36 Z1821 36),Z6194,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2695,(R (R Z7155 u74 74) u104 104),Z2695,Z2695⟩,Z3491⟩,⟨⟨(R u90 Z901 90),Z5182,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u36 Z2035 36),(R Z6454 u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2885 u24 24),(R Z7341 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z5214,Z967,Z967⟩,⟨Z2121,Z6548,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z268,Z4180,Z268,Z268⟩,⟨Z1167,Z5648,Z1167,Z1167⟩,⟨Z2358,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2358,Z2358⟩,⟨(R Z3123 u92 92),(R Z7613 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z455 u74 74),Z4694,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1515,Z6036,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z7010,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),Z7766,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4903,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R Z6248 u92 92),Z1886,Z1886⟩,⟨(R Z2774 u38 38),(R Z7229 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,Z5307,Z1006,Z1006⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6591,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z290,Z4272,Z290,Z290⟩,⟨Z1274,Z5746,Z1274,Z1274⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6845,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3175,(R Z7659 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4764,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6095,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2577 113),(R Z7050 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3323,Z7816,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),Z5083,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),Z7260,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1059,Z5370,Z1059,Z1059⟩,⟨Z2240,Z6667,Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4368,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1388 u92 92),Z5853,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2478,(R Z6897 u74 74),Z2478,Z2478⟩,⟨(R Z3227 u94 94),(R Z7685 u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4797,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1770 36),(R Z6147 u74 74),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,(R (R (R Z7107 u74 74) u92 92) u94 94),Z2665,Z2665⟩,Z3415⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5140,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,(R (R Z6388 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z7290,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1094,Z5417,Z1094,Z1094⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6731 u74 74),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3092,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z400 u88 88),Z4536,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1473,(R Z5959 u74 74),Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z7726 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z4857,Z695,Z695⟩,⟨(R u36 Z1825 36),Z6200,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2699 u100 100),(R Z7168 u74 74),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3498⟩,⟨⟨(R u90 Z908 90),Z5187,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2039,(R Z6472 u92 92),Z2039,Z2039⟩,⟨(R Z2907 u88 88),(R Z7381 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27972 ok27972)
