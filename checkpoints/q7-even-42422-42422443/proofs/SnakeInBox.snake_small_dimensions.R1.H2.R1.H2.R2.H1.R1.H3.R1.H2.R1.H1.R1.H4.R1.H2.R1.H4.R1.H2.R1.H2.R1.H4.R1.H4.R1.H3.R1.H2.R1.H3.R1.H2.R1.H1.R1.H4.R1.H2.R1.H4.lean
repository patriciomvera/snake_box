import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 7231952437086679138354) (lf 57349)) (node (lf 466953) (lf 136347495694352) (lf 466953) (lf 466953)) (node (lf 1908933) (lf 100061195911222) (lf 1908933) (lf 1908933)) (node (lf 16980484269) (lf 1098987168514957382) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033517067) (lf 3457393) (lf 8560280149878373056580) (lf 5033517067)) (node (lf 63225878454323) (lf 105559559241752) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704933397) (lf 1135026961187029076) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982748852) (lf 6789203534629336137736) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83417800140907063963435012) (lf 89620667285532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 85767544750108) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 1004400582834143244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1044912086343712780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720662262378037388) (lf 136352529055840) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738221977645) (lf 95663954706478) (lf 35738221977645) (lf 35738221977645)) (node (lf 958565) (lf 1062972119015325738) (lf 958565) (lf 958565)) (node (lf 3293449) (lf 9003056024455457079316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342663) (lf 9003074055346641010738) (lf 1335443)) (node (lf 129205167038635) (lf 864785690750451736) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663173) (lf 9150449853951027707962) (lf 1663173) (lf 1663173)) (node (lf 1657395039200723052) (lf 1099000918718709842) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 117654187327512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1117012562409160794) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 882780298319200264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 837768497676632116) (lf 5838675991) (lf 5838675991)) (node (lf 8120639543) (lf 1134992876326748188) (lf 8120639543) (lf 8120639543)) (node (lf 105181121531399715726983196) (lf 1044957718492545036) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609204256988) (lf 7748380189865518874644) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826977) (lf 6442647568) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 7896026217641687826484) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004410481391730744) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8560118003799113007142) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 9002920936257845018680) (lf 13221601413)) (node (lf 7315365933) (lf 1135002771930857496) (lf 7315365933) (lf 7315365933)) (node (lf 15906611397) (lf 963875879145603136) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 6789032397843495747592) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 10939383824) (lf 5301723143) (lf 5301723143)) (node (lf 7852204085) (lf 8043555121041219354652) (lf 7852204085) (lf 7852204085)) (node (lf 8120885333) (lf 1004384089891045384) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 8707908112678497615880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 102265520767034) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 864785692092792876) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321697) (lf 1004411578487455764) (lf 6510321697) (lf 6510321697)) (node (lf 2056431) (lf 7748434233061047418900) (lf 2056431) (lf 2056431))) (node (node (lf 6509830169) (lf 95663149137936) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 864790092018352180) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 120952655151164) (lf 16712016101) (lf 16712016101)) (node (lf 3424553) (lf 8707755006783841157158) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 909835981346619452) (lf 11208417415)) (node (lf 11745419407) (lf 100062001020952) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 136347495596110) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582258228) (lf 6272640657369000624136) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 13086916632) (lf 10134659219) (lf 10134659219)) (node (lf 134152768102548) (lf 7084369465202851627036) (lf 134152768102548) (lf 134152768102548)) (node (lf 67626206978123) (lf 945830694914506760) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 765688906493804556) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 117658683621460) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 9298140892434703007788) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 122606687060006) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 990873288056471572) (lf 8658034785) (lf 8658034785))) (node (node (lf 6912663591) (lf 105558753935376) (lf 6912663591) (lf 6912663591)) (node (lf 47834057990151) (lf 981883681256456244) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941613) (lf 1004423676336767044) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 8117396148228301717546) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 990889780730888242) (lf 155655)) (node (lf 1333122668064718856) (lf 819740897712504856) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 127556637982856) (lf 100062001266742) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211047) (lf 1004423676739420234) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3178869) (lf 9003074065242245660740) (lf 13624254603)) (node (lf 11289920815357093109778) (lf 5637783576) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135158341) (lf 136347495825492) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 8560090965708674318344) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371454885892) (lf 89620667432988) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 981870486714220572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 122604942229516) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 8560172032700990390284) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990878240020267148) (lf 1135043456478969976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311917) (lf 95665028497454) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 882803389875388466) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 7231889380094826070054) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73733) (lf 3260747) (lf 945857082320977976) (lf 73733)) (node (lf 8633913991695816810658) (lf 94564442800152) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832722117) (lf 963872580610719802) (lf 14832722117) (lf 14832722117)) (node (lf 7986913395) (lf 1062972122370768988) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579221) (lf 119853210615832) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151127) (lf 138546787516512) (lf 5839151127) (lf 5839151127)) (node (lf 66528306077753) (lf 990866690986704904) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 98966986031156) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 6862999537914772619308) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353243) (lf 747678908379611156) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 9002758786880050085908) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 810733698323546128) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 9297978767246163886132) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 891803990382575654) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 8560280143281303289912) (lf 2617319431)) (node (lf 15906218155) (lf 98961281417240) (lf 15906218155) (lf 15906218155)) (node (lf 1062970471896088716) (lf 1116998268757901376) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315699) (lf 8559919828922833928200) (lf 16846315699) (lf 16846315699))) (node (node (lf 95667109314694) (lf 10939662352) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325524299797) (lf 783712102706954268) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120885273) (lf 1004400582565707784) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 6789068428839538032652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107127827) (lf 1135009371618508858) (lf 6107127827) (lf 6107127827)) (node (lf 136352328261814) (lf 9298023798844391161900) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 828743699323617300) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 864790088797028368) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 981883680853704756) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 129749620613180) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 8560280133385698639910) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3342691) (lf 990907372917112892) (lf 1122313)) (node (lf 131403384971431) (lf 864793387331960856) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 7516979278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 7231871349203642138632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 10939531288) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 837755298235498524) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 1044909887320743944) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 6789203536828359393292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 13087014996) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998013082) (lf 9298276000423524368428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 1004413778718703654) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 7748515297854340235284) (lf 8657838145) (lf 8657838145))) (node (node (lf 127005875298439) (lf 6443089936) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504384708614) (lf 1116991671688233012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 1098986069003329604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 882798990016872490) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7453367409167124955186) (lf 1138821)) (node (lf 58827831894059) (lf 963856087935844376) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328519692063694914) (lf 100063075106870) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3252619) (lf 9003056064037875679324) (lf 13624369291)) (node (lf 133603213615283) (lf 138546787237912) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852499029) (lf 981902374027870294) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 837764099630121004) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1134992876326518812) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 1004411577950584844) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 8707854071681992327180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 98959536357392) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611204) (lf 1004418177570586674) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 801731997163995174) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 1098979471933276216) (lf 4630618117)) (node (lf 1417261) (lf 810743593928343576) (lf 1417261) (lf 1417261)) (node (lf 14832722061) (lf 1135009369000935482) (lf 14832722061) (lf 14832722061)) (node (lf 7986896979) (lf 1062977070374420584) (lf 7986896979) (lf 7986896979))) (node (node (lf 11611119757) (lf 3539327) (lf 11611119757) (lf 11611119757)) (node (lf 64325524299827) (lf 138546787385368) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 14965792828) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 7748515291257270468616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910037) (lf 837769597188259894) (lf 1677910037) (lf 1677910037)) (node (lf 4362543129) (lf 8043591158634331406380) (lf 4362543129) (lf 4362543129)) (node (lf 138553297944732) (lf 1004400583371014164) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 7231889370199221420052) (lf 909407) (lf 909407))) (node (node (lf 8191210140627507527822) (lf 85768349646864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 8043618184630142189620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 1062972119954849848) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1044926379994873894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 9003056044246666379320) (lf 4764917767)) (node (lf 1433647) (lf 98962489376792) (lf 1433647) (lf 1433647)) (node (lf 12322848423038629232654) (lf 105560633245760) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727329415221) (lf 6789068426640514777096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784712) (lf 94568939094040) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 810733700068573212) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120967193) (lf 74773166522376) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 9002677717688710758412) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 105564055928896) (lf 12550643867) (lf 12550643867)) (node (lf 33539064422427) (lf 981879282807242796) (lf 33539064422427) (lf 33539064422427)) (node (lf 13060808272824844976194) (lf 1044957719029415956) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1827007) (lf 7748461254658811691028) (lf 1827007) (lf 1827007))) (node (node (lf 1466531) (lf 98962489376784) (lf 1466531) (lf 1466531)) (node (lf 1459221260487139394) (lf 963869282075836468) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726091) (lf 134155384815676) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 9003074048749571244070) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 1062970465587003452) (lf 9739988966106397196292)) (node (lf 12886327468) (lf 102261024309272) (lf 12886327468) (lf 12886327468)) (node (lf 1089990970954113218) (lf 981902372551442516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 9002758780282980319240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 136350381572120) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1098953083654496264) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889492573) (lf 828739301277106188) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 117658683703382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 810743596881182766) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 1044957720237375526) (lf 7315726437) (lf 7315726437)) (node (lf 141304157634752) (lf 9002893894868871446548) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1035927981061849222) (lf 7516880912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777927) (lf 9298276004821570879540) (lf 15503777927) (lf 15503777927)) (node (lf 13429788191944845590572) (lf 945864779774967878) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 1098971775351881770) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 9002920932959310135346) (lf 1204359)) (node (lf 102816082665643) (lf 1116978477548142616) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 864793388674187322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 1004423677276291154) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 6863008549520194945170) (lf 7516880920) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7852433429) (lf 1117010363385905238) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 8117396129536604045320) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1135001675037114412) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 9298140883638609985564) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 6567788569145960087572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614215221262) (lf 5234688016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 95509714830349899919622172) (lf 1116988373153480750) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 9002812839971183280166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 8560172056890246201400) (lf 9463472261)) (node (lf 33538124898317) (lf 963865983540641816) (lf 33538124898317) (lf 33538124898317)) (node (lf 1613965) (lf 1135009369001033786) (lf 1613965) (lf 1613965)) (node (lf 7718199347) (lf 1099008066416705644) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 98966985670672) (lf 3154255887) (lf 3154255887)) (node (lf 4094107701) (lf 6641602571436743295004) (lf 4094107701) (lf 4094107701)) (node (lf 1108007568553951382) (lf 127558314950719) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 7748542312855034740744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214797321) (lf 100066497790006) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719541) (lf 7084369473998944649260) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 122605479100436) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9002776801278559600660) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 94563637493776) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 9297996781644673400884) (lf 12953526433) (lf 12953526433)) (node (lf 7584161893) (lf 108858027065404) (lf 7584161893) (lf 7584161893)) (node (lf 3227941) (lf 8117450189224807006246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 990899676335603772) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 837769590141796376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 117653516222542) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 8117233999950018412552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570207763) (lf 102265520603160) (lf 5570207763) (lf 5570207763)) (node (lf 134152768102578) (lf 810733701276532764) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248956256280) (lf 891787499385962504) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599019) (lf 8117315066942334484492) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 10939531342) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1135001672419541036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1004396186532397094) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 827445) (lf 1116992771199516688) (lf 827445) (lf 827445)) (node (lf 11953940565910645915652) (lf 1116991671688134708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 9002812842170206535722) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1099008059235991612) (lf 1812045835)) (node (lf 1573036) (lf 105558351282200) (lf 1573036) (lf 1573036)) (node (lf 8929206034056095482002) (lf 1135024762163740756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 7231889363602151653384) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 864776896805077020) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 747674510333100044) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 8707691942095406694412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 119857706958938) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 9150404811357684154414) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 1004410480452206634) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 9002956945263654748180) (lf 3260675) (lf 3260675))) (node (node (lf 860199) (lf 1117010363385823248) (lf 860199) (lf 860199)) (node (lf 13356277897) (lf 864791189650931766) (lf 13356277897) (lf 13356277897)) (node (lf 15906726061) (lf 1044943972181205062) (lf 15906726061) (lf 15906726061)) (node (lf 3326269) (lf 8707746001783609655338) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 8560118010396182773810) (lf 90117)) (node (lf 860217) (lf 138546787385360) (lf 860217) (lf 860217)) (node (lf 1613961) (lf 100062001217590) (lf 1613961) (lf 1613961)) (node (lf 1135037413930598572) (lf 1099000917913403462) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 3482023) (lf 9003002007648207601732) (lf 9597722763)) (node (lf 32439284424723) (lf 105560632983576) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 7516979284) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 801715504489578504) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 89620667334684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 85768350056476) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 828739303625916428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1062926485121630220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 138549404860512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 1116988373153202222) (lf 35738221977629) (lf 35738221977629)) (node (lf 827461) (lf 1004403883919212594) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 882806686598266936) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 94563637493784) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810635) (lf 9298023806540972556346) (lf 1810635) (lf 1810635)) (node (lf 1657395039200723048) (lf 1044956066809110620) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652997286160605188) (lf 3473789) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1482805) (lf 117655261069336) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1135026961187078234) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 891787497708158984) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 98966985883700) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 9298275991627431346204) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861148) (lf 1062926485121916940) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 8117315071340380995604) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 7516389392) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 819754094670823476) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 891813887665029176) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 8707691956389057855526) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3293529) (lf 8117513249515194957880) (lf 13221666949)) (node (lf 7315234829) (lf 819754091852234776) (lf 7315234829) (lf 7315234829)) (node (lf 14832672909) (lf 981890277923520576) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 630578718649188360) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 10939432976) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 774704904257503260) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167513) (lf 1004393985495842824) (lf 5839167513) (lf 5839167513)) (node (lf 9445854497302812360888) (lf 9003056017858387312648) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378259) (lf 102265520914490) (lf 1946378259) (lf 1946378259)) (node (lf 1116998273120780468) (lf 7896071249239915102252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 909808494965243924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 95663954444304) (lf 4362346513) (lf 4362346513)) (node (lf 614467) (lf 9150449850652492824628) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 122610311200828) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162411) (lf 7748542329347709157414) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 990900775847247932) (lf 13355901063)) (node (lf 16040452263) (lf 100063074762776) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 138546787287118) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 6567788562548890320904) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 117658683621400) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 819740899725983772) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1004418174752014344) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 8117333081340843999244) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 117660831105108) (lf 51129237069845) (lf 51129237069845)) (node (lf 855786745484361882) (lf 94565516967980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 882796792805621798) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 1044916484390223892) (lf 8658034753) (lf 8658034753))) (node (node (lf 100617059360903) (lf 105559559241744) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504854511682) (lf 9150566944242804670516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722712109) (lf 1044942872669577284) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424565) (lf 8560118005998136262698) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 1044932977064640562) (lf 155659)) (node (lf 1400875) (lf 837755296490422296) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 100063075008566) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1044946171204460618) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3277173) (lf 8707908146763358076998) (lf 11476787339)) (node (lf 102816619602099) (lf 117653516173336) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 138546787516500) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8707664918298619166728) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237060) (lf 89620667564060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 85768350105628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 8707745985290935238668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990879889489035404) (lf 85763786211344) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311901) (lf 1116988373153251374) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 1004410480989077554) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 8117333095634495160358) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 990893079265771576) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 94565516541976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906463941) (lf 981886979388637242) (lf 15906463941) (lf 15906463941)) (node (lf 8255348851) (lf 1098999263142862940) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864371) (lf 1135026961187029016) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 1135043453861691488) (lf 7986667591) (lf 7986667591)) (node (lf 8121131065) (lf 1044909887320457224) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642887) (lf 98966986162228) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 14832853149) (lf 1004393986301149204) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 6567806583544469602324) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 837755296490422288) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 7084387492795500675124) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1004423675531460664) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 909818389160493094) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8707854095871248138296) (lf 4764803079)) (node (lf 130303739125901) (lf 98961684070424) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 1135012667535818816) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 136350381572112) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852171285) (lf 6715425576528734748700) (lf 7852171285) (lf 7852171285)) (node (lf 8120967253) (lf 828737102455177224) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410180968632) (lf 666609714691473420) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107389979) (lf 105564055650368) (lf 6107389979) (lf 6107389979)) (node (lf 136352328261812) (lf 94563637772332) (lf 136352328261812) (lf 136352328261812)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 7231952420594004721684) (lf 2023615) (lf 2023615))) (node (node (lf 12886220956) (lf 98961281417232) (lf 12886220956) (lf 12886220956)) (node (lf 1663171) (lf 98962489589812) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 129757338239036) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 9003001991155533185062) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3539303) (lf 1044950569250865212) (lf 1140924423)) (node (lf 8781505959233624260750) (lf 102260219002904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 136347495694414) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320629) (lf 8117315064743311228936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 13087014936) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7896044218846057807900) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961242) (lf 1044957718224109576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 801717703512834060) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 10939662420) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 6715425586424339398702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 8117450179329202356244) (lf 17249050873) (lf 17249050873))) (node (node (lf 819750800901554310) (lf 117653516222480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1135006070466150452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630956) (lf 1099000917779185732) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359035) (lf 990885382684377130) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 8560172053591711318066) (lf 1204357)) (node (lf 10994736881380318609451) (lf 981870486713761816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12175256455500754599946) (lf 1116992771199860790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 1098989367538212938) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3277175) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 102816619585683) (lf 117653516222488) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 9150566962934502342742) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 94568939372588) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655861) (lf 963856088607408156) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605853) (lf 909804096918732812) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 9003001976861882023948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 100059182202896) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 95665028595758) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 7231925408891845099558) (lf 3490065) (lf 3490065)))) (node (node (node (lf 172037) (lf 3539279) (lf 7453367412465659838520) (lf 172037)) (node (lf 4094009387) (lf 819750793317302296) (lf 4094009387) (lf 4094009387)) (node (lf 15906463885) (lf 963872581281824826) (lf 15906463885) (lf 15906463885)) (node (lf 7986896947) (lf 1099005860212703327) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907278172292) (lf 10939531331) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187605) (lf 136347495825432) (lf 3557187605) (lf 3557187605)) (node (lf 135804116164759) (lf 122608834625599) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 8560172030501967134728) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214797333) (lf 100066497511478) (lf 2214797333) (lf 2214797333)) (node (lf 8120705081) (lf 810742497369554988) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 828743701672427540) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 7453250299084138692628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 1134992876326060048) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 837768493180338228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 1099000916973879352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1062940778772791334) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 9003074058645175894072) (lf 4765048839)) (node (lf 61026049810447) (lf 98963563118616) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339945998) (lf 1116998268757999680) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 666607515668217864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224996691971768328) (lf 95668450738200) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 810733700471226396) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956272724) (lf 122604673794056) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8255332411) (lf 6789149493632830849036) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 1135012670153392192) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 94564443127852) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 8117396136133673811988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 434221) (lf 1116991671687872528) (lf 434221) (lf 434221)) (node (lf 1459212463387459588) (lf 981883680853753908) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 6789203553321033809962) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9195012228) (lf 3244397) (lf 1098999263142838332) (lf 9195012228)) (node (lf 1425580) (lf 102262098051096) (lf 1425580) (lf 1425580)) (node (lf 981902380672499858) (lf 117654187327572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641205941) (lf 6567806576947399835656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 136352529055768) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 864776895999770652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1099000913752653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889361469) (lf 7231952416195958210572) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86322065875085) (lf 117660831187030) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 9150395804158429397038) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 8560199058696801173524) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 136347495596048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 7084387493895012302902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 1004418178912763974) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522875) (lf 7748515309948968140842) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 9003001997752602951730) (lf 1335431)) (node (lf 96218878664843) (lf 1134992876326060056) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772377291) (lf 7896071256936496496698) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186217) (lf 1044950569250971730) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 136347495596056) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045637) (lf 1135024762163822678) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 8560117987306438590472) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703364) (lf 95668451049518) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558553) (lf 85769423945756) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 990868890211549196) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 6789149498030877360148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 5637341200) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 7084369478396991160372) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449927751) (lf 1099000916571226162) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 828753594928267302) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 8707746009480191049784) (lf 10000343173)) (node (lf 59927477723179) (lf 95663954444312) (lf 59927477723179) (lf 59927477723179)) (node (lf 1941725) (lf 1135009369001164858) (lf 1941725) (lf 1941725)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 100066497314832) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 6862963500321660567580) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 630578720997998600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 9002956938666584981512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825475609) (lf 1116992774085738550) (lf 3825475609) (lf 3825475609)) (node (lf 136901614297269) (lf 9150404810258172526636) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 6789203541226405904404) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 1116987273641295888) (lf 6509830173) (lf 6509830173)) (node (lf 17248559289) (lf 864790090139303988) (lf 17248559289) (lf 17248559289)) (node (lf 8121098345) (lf 122608834625596) (lf 8121098345) (lf 8121098345)) (node (lf 3260709) (lf 8560172046994641551398) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 1044942872669356092) (lf 13355786375)) (node (lf 11745452199) (lf 864791188308672536) (lf 11745452199) (lf 11745452199)) (node (lf 50033618231379) (lf 119852807913550) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 8559955857719852957704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570224147) (lf 105564055535640) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 810733702350274588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1004411577682149384) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8560036924712169029644) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 10939662414) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 963864884700430380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 801731999512805414) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 882786895388966932) (lf 8658067553) (lf 8658067553))) (node (node (lf 1315106070263595012) (lf 864793387331960848) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1876165) (lf 1135006070466052148) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 945863680263340100) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 828755793951522858) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3375473) (lf 8117513256112264724548) (lf 2885787659)) (node (lf 1466419) (lf 105558753935384) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 119853210615892) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982863540) (lf 7453250292487068925960) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 864776897878818844) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1004393985764278284) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 9002839847275296391180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 119857707090010) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 864786791604420654) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 891806191083634730) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8707854076080038838292) (lf 3285391) (lf 3285391))) (node (node (lf 3825524745) (lf 119853210615824) (lf 3825524745) (lf 3825524745)) (node (lf 1908935) (lf 864791190456238134) (lf 1908935) (lf 1908935)) (node (lf 16980484325) (lf 1044957722384859206) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 9002893906963499352106) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 9002839868166017318962) (lf 155653)) (node (lf 860169) (lf 774704900767711256) (lf 860169) (lf 860169)) (node (lf 15637979273) (lf 963870381587464246) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3506545) (lf 8707908145663846449220) (lf 10403029131)) (node (lf 63225878470707) (lf 1116998268757737496) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 136347495694420) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7231925392399170682888) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 963859940924637212) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 1134992876326469660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1004403881369075724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 1098955282677465100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889489084564) (lf 136350381572208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311925) (lf 981880382318870574) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 97860763222066) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 6567806593440074252326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3195211) (lf 891813885987225656) (lf 1089541)) (node (lf 129205167055019) (lf 963864884028997656) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941707) (lf 102261024473146) (lf 1941707) (lf 1941707)) (node (lf 1657395039200706664) (lf 1044957723861254236) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286643) (lf 1117010363385823256) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151175) (lf 1135026961187209306) (lf 5839151175) (lf 5839151175)) (node (lf 8121147497) (lf 909801896486076424) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 98961281540148) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 1098955282677751820) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056879) (lf 8560036929110215540756) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 136347495104528) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 819754095744565300) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1004411580903374904) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 9002839861568947552294) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 8707809059874974351416) (lf 882786900221427845)) (node (lf 59927477723149) (lf 837768490630152216) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906414733) (lf 105559559405632) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 7231754255613330292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 119857706909712) (lf 11745222795) (lf 11745222795)) (node (lf 4094074901) (lf 9150359765465805717532) (lf 4094074901) (lf 4094074901)) (node (lf 8120967255) (lf 1004396184519131144) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 9003074032256896827400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 102265521045562) (lf 3959660571) (lf 3959660571)) (node (lf 1116998273120780468) (lf 8043645201829859950636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 8707664924895688933396) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 819754091852234768) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 127550328660028) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 8560235097389424853030) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 1044943972181000252) (lf 13356032135)) (node (lf 16040452239) (lf 1116992771199516696) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 117654187327566) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 6789149491433807593480) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 117660831105048) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 819740900531290140) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 990866691188293640) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 8560054939110678544396) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 119857706909780) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078634) (lf 1116987273641721900) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1062930883168141332) (lf 8657969249) (lf 8657969249))) (node (node (lf 127005875364007) (lf 1116998268757737488) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 9298140896832749518900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722662957) (lf 1044957722250641476) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359031) (lf 8707691958588081111082) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195205) (lf 1062947375842558002) (lf 9518817189505810874372)) (node (lf 32438747504683) (lf 864776894657298456) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 1135007169977679926) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 1044957722653294666) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3309941) (lf 9003002015344788996178) (lf 13624270987)) (node (lf 100617462112403) (lf 6443089944) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158293) (lf 1135043453861691476) (lf 64327135158293) (lf 64327135158293)) (node (lf 113038991888536552793096246) (lf 9002812823478508863496) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99516339626131) (lf 1116982328255512604) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 85769423847452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 9002893890470824935436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270351) (lf 94560952975376) (lf 270351) (lf 270351)) (node (lf 33538661785629) (lf 1135002771931168814) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 1004411580500721714) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 8560054953404329705510) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1044936275599523896) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1116987273641295896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13624713357) (lf 102261024522298) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 4094074931) (lf 7516979224) (lf 4094074931) (lf 4094074931)) (node (lf 5839052823) (lf 1135043453861691504) (lf 5839052823) (lf 5839052823)) (node (lf 8658034793) (lf 1062924286098374664) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429905047) (lf 1135006073083625524) (lf 14429905047) (lf 14429905047)) (node (lf 8120639541) (lf 810742496161595436) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1004396185324437524) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007679) (lf 6789167512429386874900) (lf 1007679) (lf 1007679))) (node (node (lf 1826967) (lf 864776894657298448) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 837768492375031860) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1044936275599810616) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 945847186716327974) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 9003002001051137835064) (lf 2617368583)) (node (lf 15906218125) (lf 963869282075574296) (lf 15906218125) (lf 15906218125)) (node (lf 43435743043599) (lf 963875879816708160) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 6124985639985762959368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 138549404860432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 6862999529118679597084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510256153) (lf 1004403881100640264) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 105564055699520) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 1116987273641574444) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 7305739396888977145876) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 98961684070416) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1116991671688085556) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 134148203733052) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 8707908129171172032550) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1140924421) (lf 3211625) (lf 1098993765584617532) (lf 1140924421)) (node (lf 12953444525) (lf 963872580610506776) (lf 12953444525) (lf 12953444525)) (node (lf 133605361377491) (lf 138546787385422) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 8560036922513145774088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 10939662360) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 837755299040804892) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 1062924286098661384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 8560090967907697573900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 136350381572180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 810743595673223214) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 1004423674323501094) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 8560172037099036901396) (lf 17249050817) (lf 17249050817))) (node (node (lf 1035927981531652258) (lf 119852807913488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 1116991671688364084) (lf 15503909063) (lf 15503909063)) (node (lf 13429734148749317144620) (lf 909835982755938374) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 1044928579018129450) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 9002893911361545863218) (lf 1335429)) (node (lf 10994736874783114616842) (lf 85768349646872) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12175328513094792527882) (lf 1135007169977778230) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 1099000918181838922) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 119852807913496) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 9298140915524447191126) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 7453313342881852227592) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966516703378) (lf 94568939520044) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339772813337) (lf 981870487116922908) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057749) (lf 1004413776973873164) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 8707908114877520871436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 102258473893904) (lf 188431) (lf 188431)) (node (lf 95507501207548606221221916) (lf 1116988373153349678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7986815079) (lf 1044957721042681906) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 7453286337776762372134) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 7748515317645549535288) (lf 4630683653)) (node (lf 3020251149) (lf 95662746484760) (lf 3020251149) (lf 3020251149)) (node (lf 1810629) (lf 981886979791339578) (lf 1810629) (lf 1810629)) (node (lf 8255332435) (lf 1099005867393450088) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 10938941456) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 138546787516440) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568553951430) (lf 122609103093823) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 8707745983091911983112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677893641) (lf 981884785264377910) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023577) (lf 9150395803058917769260) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1004403881905946644) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8560054943508725055508) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 810742494416699408) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 837768494254080052) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 107758515421244) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1098969576328626214) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 909834881834975292) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 1116991671687872536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 1135012667535917120) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 7231790284410349322248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 98966985670680) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 7896017197248293535772) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549291054145634328) (lf 882780300131205128) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8255135803) (lf 747674507984289804) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 10939433038) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 94565516869676) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 1098983322371915796) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 8560117993903508357140) (lf 2105473) (lf 2105473))) (node (node (lf 368645) (lf 1135006070465789968) (lf 368645) (lf 368645)) (node (lf 1459221259480481796) (lf 98962489638964) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 801734196187250730) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3309933) (lf 1062977062656868412) (lf 1138699)) (node (lf 12886327468) (lf 1116994970222805016) (lf 12886327468) (lf 12886327468)) (node (lf 1089988771729391762) (lf 117655261069396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664461493) (lf 6789167505832317108232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29138736029715) (lf 138549404860440) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 8117396131735627300876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 1117010366271782998) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504365) (lf 9297969756748374245422) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 8117513229723985657876) (lf 3187075) (lf 3187075))) (node (node (lf 466983) (lf 138546787287056) (lf 466983) (lf 466983)) (node (lf 1630405) (lf 837769591886659638) (lf 1630405) (lf 1630405)) (node (lf 16980484331) (lf 990900776048754758) (lf 16980484331) (lf 16980484331)) (node (lf 3244349) (lf 8117450191423830261802) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8707908135768241799218) (lf 1204363)) (node (lf 129204361732267) (lf 810742494416699416) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698504331) (lf 864793389479493690) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 1044957723190165586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 138546787287064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 1117010363386036310) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 8707691939896383438856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 95668451147822) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 1116978477548699676) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861204) (lf 1004423672578670604) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606910172) (lf 747678906030800916) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 117653515730960) (lf 1319063) (lf 1319063)) (node (lf 95509714830349899516968988) (lf 819754093462863924) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6912794663) (lf 122607895019576) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 7231952430489609371686) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 59926403964941) (lf 95665028186136) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810573) (lf 105558754050112) (lf 1810573) (lf 1810573)) (node (lf 16846332147) (lf 6124949611188743929864) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 102265520603152) (lf 5301723147) (lf 5301723147)) (node (lf 64325524332597) (lf 7084324429206577840156) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1004379691844468744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 8560280116893024223240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825410057) (lf 1135007172595253302) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184567) (lf 7084387488397454164012) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 801722101559345172) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 1135001672419213328) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 7896071253637961613364) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044900) (lf 122609103093820) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 8707745999584586399782) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 1062957271447273532) (lf 11208351879)) (node (lf 11745452175) (lf 100061195714584) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 6443139150) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 8707529810309797806088) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 10939383832) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319124) (lf 9150395794262824747036) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278219) (lf 909801897895477256) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8707610877302113878028) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 136350381572174) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 9150548925446248644652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 891794094777925652) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368103) (lf 102260219002896) (lf 1368103) (lf 1368103)) (node (lf 1613957) (lf 963869282746941492) (lf 1613957) (lf 1613957)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 7231952432688632627242) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 8560235113882099269700) (lf 5033271307)) (node (lf 32439284441139) (lf 963875879145439256) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933445) (lf 119854284357716) (lf 5704933445) (lf 5704933445)) (node (lf 1117027414004498612) (lf 8560054936911655288840) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801155093) (lf 837759151358033948) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 9150449837458353291292) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004396184787566604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 882782497342455820) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 10939662432) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 864786792409727022) (lf 68723570860077) (lf 68723570860077)) (node (lf 893029) (lf 1004411579963850794) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))) (node (node (lf 7046897703) (lf 1135026961187029008) (lf 7046897703) (lf 7046897703)) (node (lf 1630345) (lf 9150449851752004452406) (lf 1630345) (lf 1630345)) (node (lf 139104127590573) (lf 1062958370959122502) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 8707854088174666743850) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 882803388063383602) (lf 90119)) (node (lf 7046897673) (lf 810733698323546136) (lf 7046897673) (lf 7046897673)) (node (lf 1908873) (lf 981884780365381686) (lf 1908873) (lf 1908873)) (node (lf 7584211051) (lf 990902975072010314) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3539313) (lf 9003056050843736145988) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 1135012667535654936) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51132995624981) (lf 138546787385428) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896951) (lf 7453286321284087955464) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840614172431630340) (lf 981874339434151964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 963856087936303132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 76972189777932) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 8117450174931155845132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084556) (lf 138549404860528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221912093) (lf 95663954755630) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 122607492366386) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 765703200144965670) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3244363) (lf 909828284765143096) (lf 872488965)) (node (lf 6862972516324592599178) (lf 981879282806915096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663117) (lf 1135009369000886330) (lf 1663117) (lf 1663117)) (node (lf 1990771) (lf 1062970465587028060) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 3825639475) (lf 1135024762163740696) (lf 3825639475) (lf 3825639475)) (node (lf 7986667603) (lf 136347495825504) (lf 7986667603) (lf 7986667603)) (node (lf 8121131113) (lf 945830694041911304) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642899) (lf 98966985932852) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 6715425585324827770924) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492374438441811996) (lf 1099000914021089292) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056863) (lf 8707610881700160389140) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 138546786795536) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 9150404814656219037748) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1004413779926663224) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 882796790993616934) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9002956965054864048184) (lf 1105927)) (node (lf 11611234445) (lf 864790088797028376) (lf 11611234445) (lf 11611234445)) (node (lf 15906611341) (lf 105560633147456) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 8117197971152999383048) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 10939531280) (lf 11745222791) (lf 11745222791)) (node (lf 7852236853) (lf 9297933718055750565916) (lf 7852236853) (lf 7852236853)) (node (lf 6510272537) (lf 801715506838388744) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 6567707499954620760076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475188) (lf 864785692898099244) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 945837291984273428) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 837768490630152208) (lf 6510092321) (lf 6510092321)) (node (lf 1614019) (lf 98961684283444) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 127558314950716) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 9002956955159259398182) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1044946171204288572) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1135007169977434136) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 119853210615886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 747672308961034248) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 119857706909720) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 7084387479601361141788) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 1004423672310235144) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 8707628891700623392780) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 10939531348) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 1135001672419639340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 1004411579695415334) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1098959680723976212) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005338427527) (lf 1135012667535654928) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736546106338197510) (lf 98963563479092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 1062957271447494724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 9002839863767970807850) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1098976173398392882) (lf 1106053)) (node (lf 32438747488267) (lf 85767544340504) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033081278475) (lf 963870382258569270) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 1062960569982378058) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3342709) (lf 9003056058540317540434) (lf 11476885643)) (node (lf 133602945179827) (lf 136347495546904) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820741) (lf 981902372954128470) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 828737102253850632) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1116978477548601372) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 891789698409218060) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 8560280119092047478796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778273) (lf 95660598820880) (lf 778273) (lf 778273)) (node (lf 68723570810925) (lf 963865984212058158) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 1004413779524010034) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 8707628905994274553894) (lf 3440913) (lf 3440913)))) (node (node (node (lf 106501) (lf 3457359) (lf 1062950674377441336) (lf 106501)) (node (lf 8633913991695749628042) (lf 1135001672419213336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611403) (lf 102262098264122) (lf 15906611403) (lf 15906611403)) (node (lf 7852679219) (lf 1062977062656868447) (lf 7852679219) (lf 7852679219))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 33538661834773) (lf 136347495694360) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 122606687084582) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 1098953083654209544) (lf 8121032761) (lf 8121032761))) (node (node (lf 963870385950048390) (lf 1135006070465912884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 810742496564248620) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 801722103908155412) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 765693304540315668) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 85767544340496) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 7896044232040197341236) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1044957721445335096) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 990883183661121574) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 8707908139066776682552) (lf 4764852231)) (node (lf 129753983303820) (lf 981883680853491736) (lf 129753983303820) (lf 129753983303820)) (node (lf 12322920488879339946054) (lf 981890278326222912) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007157) (lf 6567707497755597504520) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 89620666875928) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120868889) (lf 74771019038728) (lf 8120868889) (lf 8120868889)) (node (lf 8389615707) (lf 8707529812508821061644) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 105564055797824) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 963864884029325356) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 7453313349478921994260) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 963869282075574288) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1135006070466002996) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 134148203995196) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 9003056034351061729318) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1677860873) (lf 3309929) (lf 1044956066809086012) (lf 1677860873)) (node (lf 12886327468) (lf 981886979388424216) (lf 12886327468) (lf 12886327468)) (node (lf 133605092909203) (lf 1135043453861691470) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 8707610875103090622472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 7516741656) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 837755300114546716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 1062972116733624328) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084829) (lf 9002812825677532119052) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280084) (lf 136352529055828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 810743596075876398) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 1044926379995160614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 8707745989688981749780) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035923583015338118) (lf 6443139088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 1135006070466281524) (lf 14430036103) (lf 14430036103)) (node (lf 13429788193594314407980) (lf 1004413780866187334) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 1062942977796046890) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8560199075189475590194) (lf 1138823)) (node (lf 10994736881380184383498) (lf 85769423388696) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12175328519691862294538) (lf 1116992771199991862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131407344877742) (lf 990907373118521426) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 6443139096) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 117655261151318) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 7748461248061741924360) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 1116987273641484332) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279136309) (lf 981870488190664732) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 945832893937762316) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131228) (lf 9003074034455920082956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 105557411430416) (lf 778255) (lf 778255)) (node (lf 95509714830349899919687724) (lf 1135002771931267118) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7047274567) (lf 1062972119552196658) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 8560090982201348735014) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3195219) (lf 8117450199120411656248) (lf 565253)) (node (lf 7315234859) (lf 95663149137944) (lf 7315234859) (lf 7315234859)) (node (lf 1941701) (lf 1116994970223116346) (lf 1941701) (lf 1941701)) (node (lf 8255332403) (lf 1099008059235991647) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 89620666875920) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412501) (lf 1135043453861691416) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 122609640030271) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 9002893888271801679880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 100066497658934) (lf 3825410069) (lf 3825410069)) (node (lf 8120639513) (lf 9297969755648862617644) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 81370236289044) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8707628896098669903892) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 864785690750451728) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 9150422829054728552500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161895) (lf 122608700391484) (lf 7584161895) (lf 7584161895)) (node (lf 3178789) (lf 7748515307749944885286) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 945863679390810172) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 1135006070465789976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644899552838074382) (lf 1135012667536048192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528305913909) (lf 7748299118475156291592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 100066497314840) (lf 3422724115) (lf 3422724115)) (node (lf 101167217918100) (lf 8043591149838238384156) (lf 101167217918100) (lf 101167217918100)) (node (lf 1549304248285167640) (lf 1004410478170505224) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 119857706909774) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1116987273641623596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))) (node (node (lf 434181) (lf 100061195714576) (lf 434181) (lf 434181)) (node (lf 11953940565910645915652) (lf 98963563380788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 8560090984400371990570) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006739467) (lf 3342701) (lf 1099005860212703292) (lf 1006739467)) (node (lf 1573038) (lf 1135009369000722456) (lf 1573038) (lf 1573038)) (node (lf 1089990970752647314) (lf 1117010363385823316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 765686707470549000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 8043645193033766928412) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1004384090159480844) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 8560117989505461846028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230797) (lf 1135024764781297750) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 819750796135940142) (lf 33539064504349) (lf 33539064504349)) (node (lf 860261) (lf 882798991828877354) (lf 860261) (lf 860261)) (node (lf 3219847) (lf 8560235087493820203028) (lf 3219847) (lf 3219847))) (node (node (lf 319497) (lf 117654187327504) (lf 319497) (lf 319497)) (node (lf 15637995717) (lf 837769592691966006) (lf 15637995717) (lf 15637995717)) (node (lf 139104127639725) (lf 1004423676470984774) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277117) (lf 8560172049193664806954) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 9003056040948131495986) (lf 1335435)) (node (lf 102815948431499) (lf 819749693805658136) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053962173196812426) (lf 864793390553235514) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662171752) (lf 1062972121699680338) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605194) (lf 3391869) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8929061900174174208146) (lf 981902372551442456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 9298276023513268551766) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 819754099167117364) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 1134992876326617116) (lf 3825655833) (lf 3825655833)) (node (lf 12839366271999406669852) (lf 1044912086343999500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548161054703836) (lf 7231871355800711905300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319055) (lf 119852807421968) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 819754093865517108) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 882806688410271800) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375385) (lf 8117396146029278461990) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 8707755016679445807160) (lf 10000375941)) (node (lf 4094009357) (lf 1116988373152940056) (lf 4094009357) (lf 4094009357)) (node (lf 1941645) (lf 105559559356480) (lf 1941645) (lf 1941645)) (node (lf 16443662547) (lf 6272523563778688778248) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239495) (lf 105564055535632) (lf 3154239495) (lf 3154239495)) (node (lf 3825639445) (lf 774704903452196892) (lf 3825639445) (lf 3825639445)) (node (lf 6510272597) (lf 666607518017028104) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 8707854069482969071624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84626873552489231146975240) (lf 864793393975787578) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184565) (lf 837764094328520748) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827031) (lf 891794096455729172) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 810743593928343568) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 864790090944610356) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 122609640030268) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 9002893904764476096550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1098986069003108412) (lf 13355835527)) (node (lf 16040452267) (lf 963870381587218456) (lf 16040452267) (lf 16040452267)) (node (lf 63227757748243) (lf 7516880974) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582389300) (lf 9002677715489687502856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 10939432984) (lf 5570453523) (lf 5570453523)) (node (lf 134152566751380) (lf 9297969746852769595420) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398278171) (lf 1004413776705437704) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 6789167508031340363788) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 138549404860494) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 981879283209945132) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1004403883113906214) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 909808493555843092) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691372583) (lf 1135009369000722448) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 963869283820683316) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 990899676537126980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 7453313361573549899818) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2885804043) (lf 3441009) (lf 9002956971651933814852) (lf 2885804043)) (node (lf 32439150206995) (lf 981890277923356696) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852433491) (lf 1117012562409111636) (lf 7852433491) (lf 7852433491)) (node (lf 1135041812513980596) (lf 8707628889501600137224) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 801717705861644300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 990868890009960460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 136350381572192) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 95663149400110) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1044957720505810986) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8707908119275567382548) (lf 3326211) (lf 3326211))) (node (node (lf 7046750217) (lf 7516979216) (lf 7046750217) (lf 7046750217)) (node (lf 15637995657) (lf 9298023804341949300790) (lf 15637995657) (lf 15637995657)) (node (lf 15906676909) (lf 1062972120894373958) (lf 15906676909) (lf 15906676909)) (node (lf 3408193) (lf 828760191998033970) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p33831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f427f45038a7a140a8ebc3c923ad466e1e6919aa1d714fc875418b83a2062a87bc3ab21ed17ce0e685f2a3e300ec8d08110a3df161c33c47a1912e1e828f6d0b303e2169c20441ef8b6207ba3d6c7ad033147368e68f29092e3efa8f5c03507ad45be084916f07ad47a62af86788f83225c3e047e7912e1f9a8f3c21906c547960a88180a3c7198c8f0c3d7102622328efc0d7234d477612e808b0455476e02e91d32269476602c80650811475e03285b107e547560e886dd0dae0a828e9c0c7018a008a1ebc3bf07ad474623f8499092a3da28e7c3310632282223ac3cd08e9473624c84951e3d472e0dc8371239305140b751c7891a41ea8e2c4a1091a41f23d4c8090f5144be36e836482db0264897816c8983133c26584c11541225644b8894a3830cdc190833314b5391e8e08e4702d205ac71d4e479cb2059472351c38b4e170a8e0ce531c86059c75451bf80b243e28dec25b045146ee7b8848120fd46e67be9083091642328d3c3bf006a041c8b783d688eb192c23a4bfd97fa469a8dbc53f0d360fb425d51b59aae38842458dea88eb03c423a51b3953601bc4f951b1950a29d41b78a2ca35f0f2c2ee856ea35b00fc12390e49db33c8c76c81651f5d0d9e1d48366a357016403951a98b9201ec2a8821510d21f263fd87c897fb0cc418f8bfca34f299418c8a84a13b2a9484e845b193146960738476a34700ec08991a1803201ca8cfc2a10046088c0ac8368a33b01640f8519b8a7a14fc23851998b5e16ac3a95197879a039c23a51958dba0d9a1dec76d0779464e1e684748f03214c3c05191839a169c0f650d781720e8c30687652252188c3e5d0d70f95463e05c825886d30ea41b4518d87521b741b4518b82a2061a8c4c6150c2615ba8c3c4a509ad0f4e1df83d2a30b01ec10b5171847a45c28c1c3f30811460609e81351d9145fe2ba83d6974f434c3c143359cea04d47964317862e45fc8c08b9b066a2e9a8c0c31b06462f0a8bfc31714aa290c18e8a46a2fb1cfc39a86c8a2f71d643805179875218f4320836aa2ef00c41ec5175875218f43208364a2e7020410b43d98af60f628b8c57b0b920efc03d8031042e1f0c1ec481390a6204a3cdc8530f3545be40a879d8ff61e72859c5b1216545b62c285a7227145ae3a287410e7e079418681ab04d5079e3a2874103ce09aa8b4c76d0e39459e30683a50172095a8b2c89f114221f21dac75b073e071c1c483b4a2c718342f38620a2c31d741d9515f8a6a1d942a1515d8af200a436550c98af243228adc57d0b9201ec887821522b3434c3db5157a2721dac3a95155879214fc1f951538d6e1afc3a95151810208523ebc89b0fad453e10081f71f3945362c0857d2111452e078847885e30e8c1785123873e448a8a4c02b07a9451e1e4805f07e507be0e6806504c607ba8a2c2f52165450e25f84c71539450645587caa27f215c89ec8a10f4944ee3429120a2731b6436b856ea26f175430b5135839a07ba859c1cd216544ce1d383bca263161c35e85c2a25f0644067512d8db614b438e512b8c1a188a894c60d03be0962893c535038e448c2a1880510bb217c42e51258ede1b5c3348718a247071c1db51218746077c3068259032a0bca88fc03f0e42008a88ec6d502960d5a88dc53d07521b9c3a9418b8c9603c414e41898312066c0c55119856e128406b8108a22f167402983e88d970b1c12081da8d8f1b2c39b86c6a22b21cc3dc51138dea17c2888c7751015443e017824303b544362e385eca21705840845109858e08cc0ed51078b9208f42f651058dee17ba881c0b302e605e40d8510187aa17c487fc80f10e7224443950fd858e43ee37b8664a1eb058408947c3a1ea1f0a87cc03b00e51dee3bd888b0cc943de34f812d0611208e41190f59136202a879c82311361eda878c6490dce0a7a877c48d01b20422876c5810596076a875c69f025a12e2874c1090f331eec43c8798a1cf1acc35c87528237059c05141158236004c08a50e5810e02ca2f9c5a705f601840f845ef8be6151c2f750e38e420442870c5c70be1437e2b786170c7a1d4a86ec08704b608aa390c0e301c206c238fc71f0e6a1c8286dc1d105a642b240fc853103d430686087c2a1b31ccc31188a921af22ac43d48179136208a3bac775102d43560728116a1a7226c3e150d190322092867c003219b172410a483b8ef620ea436c59707cd1dde3bb886ca197039c08950c98dee17c2863c01d02251f6e3bd87da90331ddc40c50c5904e224441c477d8efa1f1a861c8232183226c43850bf8eb2188a415c0e502311df63be882a8fb31f643e2c8910f8942f606990bb90b61e464418790a173049c0958022a16f04a40928022a16b1b6c0a98500a16701940f84681873e0ed233dc2cf01ca0a72197c6810aae19ea18bd0b3216a0cbc18b8a5aa16b42cc5fe8315150942ce1948311064e2992552c4cd099612fc55250b186ea3062857c47b091e40d2856c0e50c820a72855c19d0346061a853c19f034a061a851c2c72099428685190a7214142a677582b51e09429e16082a7201d428e15c90a2a14b1cf439a815106cd428685090a3858e0ab480250a19ffe0ad4818509f8e7a1cec02e80610361427684e84cb0982323a84ecca1097e324a84dc03f0231426623e848f1ee9425e0148033005e38ea84ac1c70765) (ReplayFast.packedGroup 6 0xe2c9155225a40a033a889c37f2225484605c80ce95bb2b744e98be924ae2fc45f6876524222f0c13c8277244a0dc45db8219231a05745f1850d24bb48cc456525b8e8e09aa908cbed13a648443b281b70a86216c929879116e609b459a809924b3033c05d8bcca4af06dc28c875b24aa2fb491d925317862dcc1368b35072644fa92ac5190eb6150a929c85b11021e4442a914101721834895889f03fe034291dc38b247548964e98be9036e4892928c50722d10d660a286d106b1493e2e982288d031d74340924d8e061ffe43c87fea49703cc09f4bd997c614245ec5249838e479a923c7a10f1d49163df8814a48745043c55241a16e0c2a91fc0c308a948f628c913ea47706e428c91e6a4731b9c2824143828605ba89fc1bb013247cc89f885b03221e4406751138da205141d085190eb606ec29a885510ae1fac89e887906b20d5c0b781710e061c04889807b0b9218bc06b85ed10e2434c3eb8863042a0a1c344860f10c948de2818bcd081648563059214914f1a0490d80ce8f531ea4453523582961b541ac523386622952918c5a7245f016489a51f7a3ee150a916c5a7226948ae3ae8680889f182c227522982a6140a913c60b08a5489690891e6a44702ec30580d1040a188a90ec57d0486443c88a85f0a27f06ec89f520da276479a5fec759243a47ca106c6d117fa1834106887b22821fac9068256a443065409f472582ba1b9c281462581f605ba30fc6250e4a187a90ec85710b621e4440921ca43f1d9c340521d8e061ca4310521b8f26201290cc7690d0144fe8f9913f02e1485e2a1885d0fa5479e3b491e6a42b02ec22952139102188a905c7692415484628b8bd8a41f201c443520d83220d62905c331101148262a1920790ba2212902c82d0f15480e3088258a403169c8ce51ff81a247f63ca8622a3f720ec40851f98d9e13aa8fbc70323eb21e442b51eda3e642ec06851e78d02478e402885d0a85476e40987b2a3831f243da51bd82a62f8a8ddc06f0132034a8cfc06f013238ea8c7c05500ae06c28bfc5850b8542f685e91f2a2db06644335163819e18843cac795110d458601c80b322b7005c03951518afe478a8a4c585238544ee28a8bd8a24f02ec068511981e2192c14f4119801e006408c51138e0215e4381510983a2467a0b6c1b702d9440e01f9102a2030efc88050fd839a47b284ec4c1213943b6190913aa1bb07348ed5095a3a246ea5fec75922c5046e016811a9163160487e48af8af2444a456c39f224d22ae1d491e6915300ac8bf48a1839a46f244fc3a5231d22768e08bfc913707348b64897873e45821ecc3bf07b1224e121915a91230efc8a4488b8b964542436c3c110d9220e01990ec90bf16048844853806a4462418c1cf21b90ede1cf83b684af0e9412b4419878610622a1c5350a850f8e1e083e287d30f041f442f387460bca12cc3a504b110561e1841485df0e8c1774255874a0952404c39f21290ece1cf83b287630e7c1d843d5877e0f521e8c3bf07a1119e1e2846687cb0f041f243e787820f9a1f5c3c107d5118e1e2846288d70f142354465878a1192274c53709d113b629b84ec88a714ec22947af90121eba403c809100d1fce40487f28fd320243f447d590121f523cac8090f29066642f81988f4f217c3d347fb90be20c23c9c85f0f2500363fd800c8ff31fec3fc47bf8ff61efa3c4c7fb0f111f7e3fd87de9087214c421478790a61e1a440c883110120be441882e8fa3220c3e847e3912e1f8a43cc8a1113d211e45088468fdb22843f647e191421f82432c8ab10c91dfe455877e908b22ac422482d915620b23f5c8ab0fd51f9645587e48d1b21e4346486b90f2222a428c87910a1210643c88408fef21e43fb484f9122213a413c891104d1fd644887f48f0b22443c2483f913a20fa431c89b10c51dce44d8772906b226c41a4733915a1cca434c8b10e65219e457873290cb22a4399468d91261a322cfc86b0b3d1546432855090c7218c2a847b590d215423d9c8670aa106663d981988f631ec40cc47af8f6a06623d5c7af03311dfe3d58198801b1dfc00647798ef200323b9c77300191e960dd85350a86215c45087a5028a05bc44f86d10e02215445587eb056e0d5a365c5790d950d5e1d0835686b30e841ac44eb8a6e13aa228c53b08a1115e29d8456889f14ec22744558a761152209c3c30825105e1e1841688230f0c2084469878a11a284cc497213147760e791dca25f0ea489743bd874e0ef28cec1cd233946be0e791aea32b0ea48ca51a5879a46928a2c5b1228947ce0e2915ea2471da489151738b9645ca0f3c0c703cd452e325914aa21f15f488750f183a243c288ec3a12239445e1e09116a16b14b485a426b875a09aa113c1cf044d08ae0e7822a8453073c11444fd8a7a13f220fc3cb083d19ee0e8867aa15b0744856430787560c1a185c3ab06150c361d5830c88e30f34238436b87520daa1b2c3a906c90d8e1d4836283e307340f841ed839a07b20f9c1cd03e508b60e7822c8533074414c429d83a20a7223cc3cd08f111ce1e6847283d707340f544bd8a7e12f225dc53f097512e629f84b8860b0eac182430987560c22150c1d105410a6e0e8829a853f074414f422f839e08ba1f9c3c907e511de1e68476896b14fc25a44b78a7e12da282c53d0a09140629e850089ff)) (q (ReplayFast.packedGroup 6 0x90c44147ed8fda0d5a9d9c2351cfd4ec615a82cb1c9d43a611f90e8a75f0b1c11f81daa75b1b6c27e52cb84b64b2a9d5c55f03e143a6162816521d2076a9d4c22b274f157489a53a584b644d287dc07d0139105603e85c7082943be16490fb02ca22343cd90eea30b172411e9184a7470bd40f853a18dba1c629cfc2f505390246048809306d14e7603d8235042e45643fac03703b50e6e0ed839b0fea1ee29cdc02f005239129ccc21f02b20d8a9cbc0df055a0a249c681daa58f0b4c9635395a3f60f5a9c9c4ef23494e4601b83d2a71f1da42a1538d8fae1eda9c5c0df0c7211a29c4c715270f162c33f538580160a229c1c5c90be122664038898a70315241eb47df85121f7c3da407f8ec60eda026c07f009a00329bfc55526fb159433b537b86fe30629bcc3d721fe17b287dc48d0c5a43ea9bbc5c9115d4dd626e8416a6e704dc08347d9869e1f629b8d20d21c14dbe31f9192a6db1bec9a6536b8c7e15ba9b4c7c307a92966534831914b11eae3f387aaa6cf039415053658b161c5433b51df8942477a9b1c00f26c3006408b535f87520eac1d681eb00320a842af81eca6bb01ec04e535b8bba024c11753598b92218a9abc5cb08294d562688c8ea69f15cc15b934ea6a720ec40e5351898e32824fbc4c909a227da4fcc9f9134a131c500534f8c5e4cea9a6c57d03b64454870534b90260f529a4c4a518ed4d1e2bb803708fa2fa65f481daa68b165c1f153438102172c20b534180fa028299fc371071630c299ec18302ce2c2a99dc6a70932198a99cc7bb10d6197a99bc63f0ced4cd6078864b05414cce43985ea8fb3000c00282170fb20a22998c7d510d14c8e1d483ad26452ffe5ff831f150d4cbe320829aa65b0dc45dc532b80f60282994c34f0b924612993c17f21354c965678acd06e62b7a991c087044d4c862cb804b07d14c7e31c80df08cd4c765288a4f0a16295a98dc1db0cc64c6643587baa62f14bc38e53158c5e198a137c3ad074e09ba989c31917754c461d683a704ed4c3e31f91a4a61b0eac1d38340a61701640f55309870a225a983c3a10da22192453c1c3114d49be23784bc8c8b19243225255818649ba8fac50b0d9e1d6c0dd9255072247d2982c15d0dce140290dd21b076d4c0e0a293018da20d5a97fc6010e394bf634e830ca5f71d6c285854297db07145f652f98d16048c17952f78fce1fba97ac27b0c9e0b7a64fc4d1098e327a979d0b700460a3418452f18c16188288fc087039e447a977c68506461ac2976ce9d026a3d5a975c5130a22321a974c323023e1a1417952e78992133c63952e5a5c62d842868ac6a5c7142c28c8ac0a5c3142c50d52df8d9e47da96ec14d030103be07780eb03614b6e0c3918b029e08b296cc03b02254b5e0df83850eba0c9c1d952d5875205440d852d382a20da2968c1530836140a94ec12325394b3e15192a721414b360218116a597174c1155219838e4862964c15123294b1e320867c94ab219452a52c58eb2071428a9276a58706dc3b2851724ed4b0692a90bba176033a95fc21906d12f8e3b281c517c54af641d846895bb2b7406752bb807202ca95cc7ab256f1e8409f52b1a562055c14c52b183164ac414d52b583764952959c6cf0e054a3e947816ea563192428052af905e216a956c0b123154aae13e911ca55309f41ab52a781ca0a62952c12d09754a8e28a8bfca3eb47d438052a18fd221a28fbc75b23ed4a7e0a88184a53b1a2c178529b8132458a94cc7af1065491e923813ea52f048c345916ca52b0a7c1845293a40a0342948c7a902e14a3e3d387f0a51b1fb43e64bfd8bce2ff2945c2070c45439601f90e4a5131ea43805287807e02ca3d2c5190f494a161d087eb0efe0d5c08e827b06114a0e0a384eaa50302740a1c789102903de07b81428e8b1d1438e527f8dca08841b4526d875249b293ec03b24f7463c03952799d5207dc7d752678aaa159433e52598b0e19f291bd21b224548ce0de913b80de03425f8c7a710092fb605d80ce97d349141eb4be38c1602ec8b14bd9829a053c0114bc382a6061a5dbc63f232d2cd60d882ff04d52b763c887b094ab21ec31049d382a24632276ca5517d213b489d8bf104f22b740e4876d13a610fc8968bd893a7141c0c3815317b113b659a8bed04f2274c8f9885b11021e4442a88450eca071456e8bc30bc2179c5f8876d0a5e44b438e871f17c61b3436b86dd176e052c276840b2466025c92c523388922f362c7867c978718843058bcc96e7183405c885510b645043c8888122ce499c0674a5597d22fb452a8bf116e609b45e1876513a6071456e852f24660edc45688050ff62f640a986db246d2dce5b98276a4bb1cdc39f871ca41b1e2443b4b7396e629545f88be917da1d944e981c515ba07243b6925323e6141c8dec0b10c02462c0c3871d029e1b64117824e94ab2fa45f6876513a6071456e80b1237a09b45e1925d031248341b98bb702a222ac10c80e506d22954878833117c6142c456525d84da2f0c283925ca37b2fb44e98b7304ee1d940e281c9237a49de92991f2a4eb1b7438e527381ce045a938c6970ea549be3088452a4db1b841b386458c8a1d4a935c61104ad49a60e4918aa4cf08f4310526580620282931c5db045d49863728368a37b141c28591bd030d497e2f0871ca4af02e43069162a457) (q (ReplayFast.packedGroup 6 0x26c29f80c118e612946fd81af1aa204d41fe8cea835f1d2439d80c10a7e026c9738c850d92317402693c71c3a0f14405853d18f631cc22e80bd094e12944088851102a1e2416a811502c206bc37585270a5e38920d7c04d05aa2f5408a853f1bf6475c62e853d18f64f1c70e8cb90e9a06bc2998c870d9e10bc71284dd1c1a4f541358b870c22115c41787330de6371a217c16102fe214c3f940c1901620d402693c71c3a026c65c873b0a7e14cc3a4853d098e134462c8c7118ee1b246b88c790a1638942178d7f1aa20b540608a131b2a18e42334d7f83820f1406c8131017a1ebc43092fa9ae3026c263853f09a231dc41a804d278e38743388bd11426119c31c8d950182354407c8b07034206a4649c52f0309030602690ad01ca0302509c04d278e387406a80d901be35446ca90ad0183045c17a803b1ae207dc675404d8182013421c8de486b3131c64240c19c6a01346f283591a4203046498a13155710847064a13942610d47124a1380fa0fe46fd83c1007a0f1c29f853d09ba38748a593c91b2a354415b80d7005a059c08487970ee6011c03940c18182383402684211bc9030667580c1142638923bcc83b0ef1284e04d8c93026a137455540c1809a03021acce3506b212646a843599c6a4f2423f8e1c809b38d49f580371c6a15fc1eb881110d60134316835914264f9c3314853a7aa214a217c4e7029638349ea842f086235fc71891711a41284e04d8e35009a18b42bf83d7101620d41ac80d90992119a429c42f086235fc7188d21047a4caa1acc09b0a7e0d64424c4d125cd0d6671a804d0c5a4fa42bf83d7102221ac40a87890cba198c1ac88491c621bdc6e348499aa2389415188491097058408a4849888e10bc3f9cd211c1a01f4050838f1b8d0d6629e84dd0a261bd47068e3127aa10cc2e8841f1afe348403a909d014101369f48e350afe0f5c408886b10161f5c40a809b197214fc299853d1c3a0f348a58d9527ca18bc3ce857f077e0adc42980d70cca198c0da814714260a24143851309d60dfc08f884910961f9c3f987af25d201341ac4c9381361cec29f87490a7a1b049aa935119254d5629f853d09924d529f4c53f0a7a4fa463853ed8b8e20e441d88271022105c00183d8a2ab016c8aa53eb89421224555caab1aa14fa629e8c7b0e761d2436084c518fd4f9e1648dc6a7cb4f246a85377847a4dda9f1c53d162232042868c86a7af1bec0b58b1108b62c629eac53d2613024c2ee841ea4d7190414f509d8472371a545c6eb0a6129be00b80b2813749ac9ea809b0a7a29bc3758531034206a45458181087a29ba545c7490e7642743648a8b27ae49ac04d93091b8d4f5e29e8aa9097e2a52984c2d5061e193c3a181a908b62a5c525930906f229ec535833d21b60d9a935c73b0e924f943608d51213a2aae9e48e1c813729bc9f1852f155635449358e310a0e108c21e84351c1a34846f285c7005a01f42bd93d707ae2a5c5078a89102a203c0b2878910e643842f4913f0c16026a9f1caab1aa229bc54e93d7018310d46f240bd817a03043b94aaba4d62a2c29e93c91c3a4f8c555845b15394f8e9e48e1d213a29bc29781150ce24f9a84eca8b0a7e14f484e93e2a7cf1d0c39d8718a7cb38d4545873b0e921b0424c93e39536131454b526b887629be5378e250a7a49ac712853d27ca2aa29f0c7ff0dfd49ae28593e694df389429e8a6f15564f845584a7f8a7a29fa6d7c53f0a7a4f0a537ca6f034206a46e3926b1b5e4f8c0c3803f055a43546ca53e39b5e29bc08a4daf94de49ac6e382c51aa129be5378e250e861cec0d081a90e360b540c293ea94df1d0c39d8a6f0e3638949f18e250a7a4fa2537ce250a7a36bc9358a6f27d627e64fc93ed1552146455553ed8a1a144c55853eb8a7a19b48cd8e1d08f629fe54a8a970a1a283a537cdaf24d638943a1873b034206a429e8dc72266061c0c282d327920d9c70e8a6f0e3a10cc706847b09ba2a52537c53d27c629fc537837315554fa65548aab27cf145454a53e3a7c62ac49f2c50f152d4f8e28593e18a122a72935ce250a7a29445278509149536be6d782b91b8d2a7e061926a95174f845458a9f1c492a8621f871c953f14fc29e8a9f0a122a82545c5070a7e2a845458aa30c164f444ce53e18a7e2a4a04dc76501364f7e0dd93dda79e150a9edc53f0a7a142c28a8c70992b14fc29e8c790a1232529ecc4d5107f20fc40653d78942122c71a93d5a78e38729e9c7670c16070c909d213076d4f463b291f3279f481c31143b18ece0ec2909d21310054c260e387690d9e142c1c29309279b1ffc3804883910634840fc820519f646fc65e4d0181ce11e2441cd210aea1cec3a48cf7006a125c1eb881510221e743df886b279a349c36086a7110613b41648d0891071a9c68082a30cce0424684839311054f3667b8d21092e00d42ba83d70b1620543df879d1a02342416281090fea05a411882331a3a33f438a93cb8ba6180a680c53f0a7a035406c80d71a323404325847890df4d2c43753c98a7e14f49e253c78c7e466a9e2c0e708e54f0e1e6914aa7830b8c1434d119a22475c67d53bf96224ef62858b08a7771b9c0ae8368a6f30e2c1bf8a68a5c3171c2bd9378942718dc368828893f3284c9708a1493ef27dc4fc53b9869a08b29dbc5a727454dd603e9374a76b) (ReplayFast.packedGroup 6 0xab406d8cc885cb00ec1724cb199ae46fc6b244a9805e01340248cb1196612a48874cb3a79238143de8813196610d46ec4cb3878a11f48bb4cb1809a38546de93c91c0a18b42b886f70d960b1c3dd886b08fe199262dc873014217c43bcc161151501260248cef040a0132024ce1100760124172d36121f1012603e83c32792387c02682a305ca0b3c6cb802f0fea037c3db8773008e012487c8cee809314fc02580490d5337fc8eb8d7285cb0a8c9e48e1f009a06b43a48db10d520b4c6e583091b2e15dc01787f501be18e49cb87b70ee60d3c3eb80471b020a1c17287791ae51aa66d882a32792387c0268e390ae618b435487f50f7621ac23f86629557284c121823f1b95284e21d800c8a4f174c11644a9840607e429340bd858e02f2206c64105a64e2204ec00d013a00346a2804d012e06840d4853d0aea00c41ea843b1aa6103437581810a61103640788730aea43841228d38813b10d469e400d812e06840d4809d001a35340c1840c88a314fc2cc85971a56475c6a0440d9aae013439d87490d821a9c2488451190a1434587400d813a00342068a1309524f2439d87490a7a1b0455584dd08f631fa555c7430e7614f4710849118fe32142858c8d086e1c5a254c00d013a103450993c90a7e14f45558e2108f612a2555c6a70099284e0268e1515561a9c5094aab8e761d243604a139c2a4f2470284852792381429f83f5269237ba429d29908a520ce29f85990b2e20be6b291d71ba9207e1028cd68f5f016417a877984b607aa26fc3c30fc2037c3bc440d801a0274026873b0e921b042068dd91bd61a9c248845109ba115e9e48ddc88a314f463f440d8e92027439d86c1001a013420686a708a11036026840d0b32165c230440d809a00c42ba848f07ae202c40b8e1508ae1dd41df87490e761b0422884df07be218c2068d750c6b46fc204440d8a7a445c06084c50992103455444df809a118470183fd03fe33ca254c4dd18f6131463844618a7e35d48eb8e0288a3114470a848f279214f471084dd18fd117629f853d1a01115e29f853d0a9e189c9ba8d011c4111463a1873b0a7a126c63f8c850a161c6c64640dd81ca0a7a05ec2b51b0d003604e802f1c5a4f2470c862d009a032c2b98e0900fa0f0c39d853f0e9214f406e8e290b8e1b0423f86a718ee31fc22e84a50f6a02f400640dd81ba10dc6f040dda792386431680cb0ae6382403e83c30a7a12241eb880b102a1e243df886301ba115c2288b5088af14f4118860101421fd464083911b8503769e48e19078614fc254840d18b1032e29f85990b2e35b48eb8df6813b01349e3885301ba032c70c8de108fa027205ec4571bed027604b804d10a6037405e80cb1bc211240188575278e386403e81a1035214f41eb880b106a11849c58d9305a62f4c0c38dc3013a0e3458444618b1601342ba93c71c320f0c29f84a912c631644b0840d09be037c2308d9310c6190416985930cfe17d42b744df906a4f1c70c873b0e921dcc23384570c7237dc6c9805321b64b1c6b682f50d9112a622e877308ae12946fb44578a7e475c6b683fd0092339a228c23f1b85032e05e807d012e112406584a908f64f1c6ee84510aea00c45098456895301f49e384dd0a2237742288575094f00c422bc0a10f1220541ea40cb817a01f49e380cb09ba37742ba803107ae20543c48451014205ac6df4451847e36fa065c53d012e06840d480cb030e2c22065c09708924f1c22b8aaa817b4f1c7028e091bb215d4018848307ae202c41a84a71c22162c05e938b1b1e1904169867f0c6a05ac6de40bd9c124f1c70284831c2200c42ba83d710160f1429f84df103e31cc62e845d017a317429f8c73196a14cc25484a51bde11441fe883313de337c06587ae903f382404b81a10352142c2868635030e2c4231ac097034206a430081871b7a08fc55f44a7812e178422440dda78e01343a1873b0a7e14f421b840307ea03747028e091bde11ec2528c7318e2142c38e8c9481bb4f1c40f84a708f60372253c20519c5037629f85330a7a137463d8c5b18e227b463e81c50176182c3b284a5196637fc22a85c70952129c419882f26ea1ebc399882901ba18d495e481f80fa0f0c9e38e191c52339c6fb85710b8e009c0258597094a0fa4410881b103e209c20b87b308c20032555c53d142631ec5a885190c023202509c53d0a2e146c5af86011945214e9e38097034206a429e8d4d1a8a060c6a484dd10a611ec58448539a9a05ac69c47f58aee1fce01781da8fc313749c546f38c820394169829e813b00bc2bb880b102a205c41a87890f7e1fd410181f9040a149c03e80a10de6370c6df84dd0139149e6de82ad0a4d0276327938b013a149e6b48da71b1e036e17a90da813b4e2c03e84130142105c04e854f036e02ec23480db01ba149c379c16b19ce46fc6b645278a6632c416687e10f59115e01785770a7e08fc6db8dc31b7e36f426e83d71016205c41a93750a9e118c2528dbb23ae07e46b041af8b061fd204dd32b02860f62026cdc70136379402693c71c3a1d0c39d81a1035214f421a8439086e389469081871c621c749eb81ae86b310bc29f835918ed10be29f8848835f01349e38e1d08f6026c6f2853f0a7a31c426e8aaa813701349e38e1d08fa160c01b809a8183014c2ce83e681370f5c02693c71c3a)))) (q (q (ReplayFast.packedGroup 6 0x34079845d086a35b40c1840302ce330c09a8a0e8fbb108c2da842719f600346b693d51ab211742108d650aea00d41eb8427102a33ec3c4807b196a35823edc039007a3432254c1eb08d3096c1b4445d892e11a49e3845d09023772234c57708ba02241e080cb0a7e14f42348d651bd60b2c2468ddd079a452c239919b1b16035400e80190abe189c2b2841f1bb2081466b919d05c644d414387db0aa2096c2e58d7888d300cc2bb845d01e614fc29e84a1236a35d41e6914b08e6466c6cd80d50032157c31382b308d20a1c17181f088d34d2c3ee446180324eaa22ec43508ba4f1c24984991c59117624984811c31114629f882e81130224234435985ea0d0a0b1c1b702ce058c56e408987fa36ec1fe80891abe3442044c08908a2157c2da8577001a0d6401990e9278e12046bf43598a7e14f406a80d908f235fa044c4510ac211841ac83fd01110d6629f853d0c5a18bc6bf914b106502266b384610ae611442af855d019616d42548359001a1ecc688845d011235fc6f783c510c6172c2e38d7d19d637fa1accd711ace016423084a90fae0b2c1ac81eb006615cc12d8d7d2676223c3df885f1b7512a62b9888909520b2c99d44519ae620cc2288d709b03036424093729ae745546b38059035a1d2413d8d73061207c2144c7d710c60a242e293b89ae745546b3919d245e12a401982b30aee09446b38d5f1a22096c6be823500f6076c3db90d30fae08542a783589abf359c6a9c0590f2f00e403944a99ace16d425440cb8b2616642cb80cb040a336c8aa87971abe20ca3cbc5930b32165c1028cdb22aa11443cb8d5288a345542284d5f855a36ea441c2f5053a00649d148338a7e36023cbc0cb0b2e0ae46dd454d803207c21acc2e305ea363406b828681970d642cb85990196118435387490b6a1cec3608d8f15350d663a485b50e76032c3608d8f06b111466b380592745032e2cb859901964f1c6bf40cb9b1e14fc22880cb17aa0fe62638bd08197032c6c783f90b32165c234c20519b50fe66b985970b3215342c985b507f2359c8ce805927460b8c6c680df050e1f743cd8469095346fc3d944698066041a228c0cb1b1e35cc2cb85990a9a164c16a82d108a200cc06c8469020e1e5c3eb820519b60fe46b38d8d27824672234c13519b60fe401e91ab1acd032e4198d8f1ae6165c2cc85450a9a152c29e85b51b4e032c23487b311060b54254803717aa2f4c6af85b70a16203c43985e888d315142a680d9006a469c1eb83591016205441a879d08ce11a408484c717aa19c49754da78a7a369c06c8035234e0f5c1ac880b102a20d43ce84670212131c0b08bd50ce214c26d3c00d0f6634446d2c2d51b2b05fc08a4d8f8b2e16646c78461278e36546bf847d1065363e2cb85990b6a11fc24c8d8f1afd36562cb85990b6a4f1c6bf848108f6003406584431a21363e9e487b29b0336348eb8d5c9aff14fc6b591d71be5336e29f8cdb23ae330a6b9c5990b2e35c61018d529abf15141ea4d538a7e36948eb8d5e9a2314fc6884d51859e43526a2c1f9040a330a696c2cf01ca348601f81169a03021c1154cf78ba633ae125883095572aac15382b91b0d2aae6ce82ad1b05220e006843f11051ece0068cf70f6610fc6a947b3801a33dc6908d011556355c675804d08a215dc1e187b3102634b469e8d31806e0f52696c00d087233da555cd011555022629e8089083d34062e385c91a8a4f546964aab9556003467b804d1a0210e469e4d019a0234862138d449a0310f42bb8451078a00dc1ea880b10c618e469888171a9a137420b80811a5a080c0fc82051a6a34ac3d78cc099d714fc29e862d0c5e35249e18d3099bf071485e4cc58ae24d6265cce1109ba387a652cca51641220e44184371a1932d611c8c5b82d60282555d3c71a91284e28986a98a3231ea1e5c6f50cb902761df849b26ee43fc8bb400d809a027400683cb1aa512a629f85990b2e1aa21e5c20503f233bc8df8d72801b284c00693d5013a12a40268aab079611446a481f91a56172403d85770406081469a8cc100b232d42118c5a996b0f148698863042a18e41288d3105ea07aa659c097049d316e6a685c9005e15dc29e878310e2316c99543cb9556284c006804d079614fc29e914b1a6232cc2108d3c996711440178577077e0f542e4880b102a434c43187bf230a0a048874cb1902a1e249ae4aab942600349ea809d095200bc0268577155605846584aab942600349ea809d095200bc0268577155632c69958789102a08140fc83d5084232c2555c00d013a284c9ea8097049e2aaa652cca50a1a32a262dc5f10a26146428d8c7a95572aac9ea84a90e861cec29e84230e3a370c62d8b670a1a2d8262dc53d0a264b8c5af4aab8b924f54254804d0aee025c3a1873b0352093c1b4842108461c7462d816b155637842f8839106fe4e7262dc02f26562aec563878706f21ef48874aab90e221dc86987bf230a0ddc8874a13801a4f540268d2d27aa08140fc8cc5237e3562254c243046a360204ec425001901261eb814301410036659800d013a284c55580490952171c03e802f009a15c462d910f05460b941028cf30d96334a659c00d013a284c5558049009a15c401784a900fa171c6598c5b8a7a1ef43dc878718b532ce0268049040a443c10181f905460b946668cd31986) (ReplayFast.packedGroup 6 0x4cf6096830ca6774cf499d8adaa67b03e407d8bd6a67703f458640a3a676028c55c533b81f203ec5975333867a1b0a994cacb01f62e7a950c3a30d164a8497c5313824e11da981c28b23294bae08f8cc2a3c7140c27e8157232520263b491e310114ba63f382f298eb131c63a52e78e4204ba971c4cd09a22d5a877d0ef0f6d1bb6376886487d716741f552df82ba055423b52d1825a0c2a95ec029006e39e2952d3330f7145de8bb8b5ca53306e41c58896a4df051c94892b2a47b03e409f522ba762397c1598e8ca4230b2c25084a88f4b1d6c3d24c9d994e2acc2638c9ca3d701840f851e7a2320c328ddc5290e2d46a68d48ab31912133465351b5950a314c2668c48a357019489a51a9a3522ab42658a98a35313442678c8294df003c537519b94521314512517789a213245ad4b5d945a2d942638b5ca2ab039414e514b965e2d6432a8b56a2530074059510181de11e2051c0fd157d027e0518003013d43be06c8772a1d305441b350cd912a21fa32bc65b0cae2da2084c10900160282044c0d7011142f600b822aa16b023c11550ad8aae154c17a93a3213b00641504e358c724e5a718c1b72375389611e91a89c3b15ec8804d198d2e34624bac48312e932d603d8cb4879715e41e54e1180620f52706c57921dd382628592de841b0df410647a586f21e92702c4951ab11cb6260872c8d5b071435644a98b0612a2701c57523d537fe01883d6992b4f6c64a4dfb8af643826fbc23b265137ce28692ea9bdf070c9084de5872648f26eac1c523cd371e1d291289a63160c6984da7847a35926c7c0372735363634b926e9aff0dfc9814d7d8a564b426b9c1b9245535c61df917691530efc4544831848e20c2404c769101135a629e90b49acf160c24e84a89acb01ec8664d5f8b2e0fa26acc57f07ad34662b6856b2172008c1f784ba9a2b00ec08b4d118d3e4a9267dc5a10b461d4a675c5a72749330e34282f0996f08649dd4caf82a6140264cc6df02a611b429585009923175420f4be980be06c256ac33b03d92a96322829e91cb07341e485b12271238e47188e50add25d626e87e10a4a20e64278838915b25d4263897e90db06fc557481f903e21b45dd80f914f521b607f80fb148d207e5068acf01fa2bca406cb95017228023edc36d06e22b623bbc36d06e22b52396caa5155e2a942618c988d5b02e485d91f28c6b1da445645338bce1d6431044e98176182c22a44d78c8219da254c03717d11136043822c885f1dac36043e1839244ca0c1c60b27a1058e2408499092e207c6f540898c5e0a1a027c04f278e0f8404484351c3102261f08163009e16d404480f3001a10d468e40898112013c25284350b6a1ecc22e816307c214fc0d081a91a3a060c58381651b850f860448163009e16d4217847b094a141c29f81a103521134583818301e600341f084dd08423452226c47b094a14fc1f0850d18e510be2838163009e4f1c0d081a90b6a346400680f308ba060c2018ce3026a29fa1f0c53f0a7a129423d8c7082c710e4027c5b5009e1ecc044805107be18d207ac4a5263d032e168829c809f03d40288caf00b201a43ed845d011215d401a83d71022210440a879d10161dd421784a5009e136435780cb09524f1c6c880d70566469a065cda900e6004c1f0404f80a211743ed8035011215d41eb88150f3a03d425280cb095a131402740cb8216040c15180d501ae0f846c88641053a0afc17a8da8809f1f6c22e80890aea00d41eb880d0eee032c2de876501ea32bc40587750a7a06ec0b18191009e21b422680bb09ae14344f644d78a86135c42a884509d1058e0dd80690a66058c2a1885510b621143c880d109ae051c275872d0efd135e29e899e82c71434299853d278e27b465b8162885f117404480cb0a7e14f41f484d709aa002402786ad020606ec217850d0b763242217c53f0a86216c3c880d113390f8629f853d0c7e11e207ac051195e14fc29e80f50c7e11e400991aa81eb32bc3ed845d011215d401a83d7102a1efc4058051198610bc2528e191aa6346440b83c1084610ec7028e1f082a01f488783e101ea1dca217ccc3195e1f6c22e80890aea00d41eb880d0eee01a4099880b0eea032c1f4804f0aea032c29f842f18e616f43b2854310b61e4406889ea9987014465780590fb611742ba803507ae204442080f30a7e06840d4853d0a0e10bc66184d318e214345838183015a01ca661c50708ba03cc0288089034206a426384a51aa64cf468c4caf81120f7c2da84088fb702241ef85b508121f6c40fd3c71bb91f6e40f845d01b215dc0198caf0fb646ac028481f8b6a003468680511aa6207a657d0e91b6d20ce3208678905f4efc58544a985a212a23eec2b3058a361a254c7430352190417a829d0536006425444e7858a0afc6ce44e5810e096c1134467a6262e7a225c00107ad01464178d650aea1f746b480890a7e14f40288cfb087a35b424783d1102221ac2258d6b094a1374638444b8a7e14f42da83cd22964f249e38d5d08961eca028c82f1aca15d404485b50fba35a465780cb0a7e14cc29e800d005a0f5422e880b10221dd441a886b00a235ac1e6914b278e3574225d34f1ae9014606c84a518e631c462c83e908ce139c272844d0896014431889eb18ea07143b2916c905f20bc21c8cfa905f06840d485b5012e)) (q (ReplayFast.packedGroup 6 0x2d048588bbaa11f423c84354a78c1651d2a52c5530aba180aa51c6010e3d49be0db8393013249ba9e6c3850eba4f3496b54578b9e180a8f3c12d1a2243ac8c191e6a86319c438f540d8ff61f4a085c04f0099041608580050209502e2c2855d0b9e454c2e153df8eca4f7a9a7c33106322982975d4312819315e3b2875b18ad2bde28b850915ed38462bd8e109c1b00b470652d182fe515a91fc75f28150c8e19192eaa37b184491f4e0580563812874c6e121d146ae36d934ea3371a7c96851838b6246aa6c6c1271b1935f63718d7c90a714ec4294b35875a2cd28bbc52f23790f1e1e391829f3f0cc41998a9a96bb2d748bb919a996332c41ea4c77892a12a2549cf9f03f24122478c72d109231dc64248ad952622b44784a93952623a426489709527134426288e290932124549474f9dc21d3a512ca2316a6131c5a747c1897e1334512420984121f044004ee18482090c11b8ee0a9433ecc0fc9074a7eb4fd4875549f811e0d6c076815ea93b0dec58e549b8b42185a8e8c1bf2875425684a91d1092e11f47bc4c7598ea320aa4ccf01046a3fb2a4bcc4515e61434621452da34a14b4865549580b2517a427c84f101d524e76b81651e3d423e847848b1f0152460fc8f76a91f15fc1e8548da0ee07e47da548b9f4e07e482d5091a10e07e47df4f1f9e3e07e47b64ed79dae07e47844fcba12207e47e54fb99f7207e4840548986662aba735ce6b040a07dc7e454878186371a2d5c5ab03d950eea1d944298eb31d454c9485897e2a8a63ac4cd18e9520e5fd831f150152067cd81f71d1d51fe08f8121181d47062e591c1111548263b292090c4151c6a3894429fbf171c2e48fdea8fb141c38e547ba8f608040fa8e6ea8f73a740fb8fa2a8f33be411a8fe4a893090ca245477a8ee3f340fb8ec0a8ef08140fc8e6ea877483ca1d5475a8e2487aa39c7bf03b551c69079440a6af02049ab546f8932395255dc34f157551b63b292090c3938fe1198e3e9cd739ac0fc8ebca8d707dc76d4fa5840207dc7d25469a8ce08d4a2954679c7a07e472451a781b2122c8d35245835e4914698546585c250fc16c546385c20bd416f545b8aee424a7d0cfa128b6080c0fa8e6ca8b7516c74d4fa1840208140fb8fa0a8c315dc2be85832109517e2d59134a8bb16ac1319134a8b707e47324ebb80564542246c48d1caa395c2448e5e891b1234250848b1d75123675b848d1d6151663178664a8af00fc86554559016205c20b54539cfa07e473054518c5a1992a27d44f1d5607e4733544f83ee08147d8544d82260b7a9eec76527b9512e338842e9f1b08140fb8f8c92c31cb44b05449846e38fa9d9d3b31c9509a613493fc9ff31ce43a3943492db3fe4119905c92c325b44b384c512c1511e23e84951d754fde32593f6a87b00cc72a5433846e3f725dad43317694fce3a087390e394f3e3b293cea36b46d49f9943c976b50245da4fef84863c023a7cf03046a3fba3a6c74f0e9a511607784729eeb3dd42448f6aa8871d9c1db543da87a2a02a20c7670c41481e903861ea87f0394089543d899629eaa1dc7670c3950e609a8f48a86f19c43614c7798ee131c54d54358ce21b12260c84909822a4e5498a96a6e744bc9b99194878f0f241e38408a86750240df81b9142950c6a18837307162bb2a18cc3906e22c7aa17c21925a51ea636881450e0513ae36781470a2613aa381c7a90e0550b615082dea85716a430b54298a0e462a4f3c9ab13cd503e3a7874d0bae08bca07808b0361509e4f38391139150963a0873913b714bc97f46258a3618924d5c9ab135a0dfc4ed542386ee0de457f5421872230e24d5c373071626aaa0fc50b15ed50767a482b31ffd506e3009168a83317f42b7541790f21bf29fbc0f108ed0fae14593f706cd014e02983eaa7e34fc41c2838b13514fc64d9838313a92e462638b90971f13442648b8ea6534fc49945415833a0c2aa09c10d0301504610f8094a81f023ca03540d95f230741bf8c5485df047c1774c9d993a503ca068aaca81f13442648c96a81b13145514c1f8b520fca57dc64105392b6e56d8bc1183e0ddc57d540b8ec21d8c6285409838e06ec0e08a0ca80f175c1174aef8aa62bbaa02c2af2009500e8188f49056e3ffa9bbc3cd26ed2bc61b68383070a2bc25daca81036a2be2577c5550c2d2b6e5778adb06e22ed2577c38306da2bba590c383070a2c82a00c085010606c2020c04101654ffe007801101914ff62eb822aa7f7023c0d84a93898a2a4a9fcca1501fe29429fbc1a306114fd6096939b06194fce26884cf18894fc607c80fd15c543a614890e8a7df1fec40253eb81ca4c9a9f4c46d0c994f9e2af85650c2d2ae69f38ab906e22ca29f3c38306da2aea9cbc309060e04a489a50b586ca42d41b3537382b208aa9aac51b26a94b8e9b98a2d25c62d929b9d373272e2d4a9f2c5cd0c054f6e0a893d785160d9a9e0c1cd03a20c1a9dfc5d71a014ee63a087390e314ec62d085c2a51f146c6bf837f028a4a3a9d5c29106cd4e961c88abca73b00fc08943cd879a0f2425a539b83a20f34325856ea72f4dcc9718a22a713028c50e8a2301fe28129bbd0b909754dce26784cb14514d862948502a62712ec98984b4a6b31b3c0a393558e021ea63d4816ea6a3196c276534f8a5a48a29a5c01d003203229a4c28b21ed) (q (ReplayFast.packedGroup 6 0x382608594ca998714fc9384be38c8a0a8254dc2612269288e2c093ae90934b241b386e10cfd06362c18dfe81a7096c9d38830819b03340c680d28ddf02ec94984e882832a6454b899b0282283c0db86ef144621248af876504da494c51b484990922a6c3b78141141e14645f18a9c8ddf1bbc46fc23104e51bbe4cd8141141e1bbc54e8de5152d1bbe54b884915361dbc0a08a0f074e237c4708cc30a0e143454a853d0db61bbc38b866f0cd246243a986932986106c8f146ef8282283c4cd80990bc21bba661c99b0282283c4248a9b0ede44fc1c6837b149629ac33886dd0e3610ec38c484993362a6454b85bb1092060c54448499532266c4248a230282283c54b8de5153a1db404c85070a1a2a5437786db24bd212654c826d10912f8e283850d152a1b6c97f484993362a5c2dd875f146e44ac424950d110a34443fd83df09d22a225b9c6e12755221e36e91688fdb52948bf47cd8ede5402308c5530abe19fa0a0c141153108360f681eb0aba42f20a0c20d1536221c19e8a5d2982292ca8a8a9d03922a24661899b16e6179c511826d01624ab451b818714d618440a086d106f209f43f687cc96e72a5c5f181c5012e2dca661c507152e266c1068a9b2a2a2a743ac94c1149607148f99253146e09b4511838f17f92dce8c5818714d6054c1bc8e091529221e1068a9b0fd31dbc1f046ef97c62a22106d515153a07245b98a23041a29ac1be899b1532179c54b8bfd0a16141c54a8153030e2a2404b8be2841b2dcc5119515153a1d5c0e48a9715321bbc51b820d13351bbe5b98a232a2a2a74a1486ef07c22a642f3873527b62974852827b25a60724a62825d25aa0c842dd811d0c3e330c3f48886a40f481c8f946efa8522dcc5118a990b76545454e85e706722974342830f0eae266c30f887f110a220444a885d0d62545454e868507461d5c54b853523e61bbc544860b0e6550a65b98a2303a6292a5b9c99b152e07140e48a992a2a2a743ab826d146e16ec306925327a24bec058850717862a52106c60d0bce02e40e2820d22c62dcc2a18a6b012e50a2a7ec76f29f954560e4876d2a2e5454525826d03a6288aa8cc76d2a2f45dc139551583920ef4187876d0672530452e8a9b07461a144cd8a990b762a5c54485350ebe182c0c186230a0e21fc43d889510ca1ac4366864f0e35544e297871eaa2314bc0c453fb844e022c9fd550f83be02e4306889f2487490c068550d89a2266c52e87cb146d542e19e86950d91491e195806f037a03e49238e30aa1313c423855078aba159414f9396850f037c14352e7a5ce06c2773c2331dcd52be0e7824ea5034fdc98782d89c5b160c2bb90389c5315742aa85c29bc3158c2ad85c29b87073ca574daba1d642ca194cd112306466a166c329070a19541664d938d2a0c226b6c02d02ca028268ec3a907560b3c14c4ce7837e070c4d0414382860f4a22ec07b0ee501460288de108723472028cd9319ce160c01b845d1122205402881f704021efc6b68dab035e169c8988dc31c59364e01b845d1c51347622e8d1d005e364c6738e29880e014270cd2811121364e6c98e2d0b023474017845d00a210046f08891102a1efc0d78dc3858e370a6c9cd1d005e117402881f7040235b46d58d4d8b4e44c222ecdc3047e090468e843f1c510146026820503f2339c08580511c5a364c6a6845d05961a9c98d4d4da37e35326c9c62f0c5a364c6d78e18aa0b07240c252838a224a0aa81c6930969540619f913282b70eb430a875282af056c0ab4d379b8236d424e8d36a5234a4438054ff81f22f52a7ec33d07c14a260ae923908ea4a22a7dc15d25131b9c1b346258a364a2431254f98b0e19da0abc1570045493692683b297e32fc41d954f78076432a91cc15d24711b7e36f86e30add53d600a80210225431e00890c6a9e714ec29a8c5ca9e3096c8c140038a7614dc00154efa9b2059c41488510a3d53b62e785d109f953ae40c9344a9d300c4a6c882307a9539e29d85370102172c20c484da9ba2134a6f54e58032044a8aed15d1b69538e1288272a9c309048645105848a4412001c81b0eea209c405841300060f52a6cc53b0a6e5362a6fc5370a6a537a41cc5370a7218b424294e11072118aa70c5370a6a1bd4242851ca9bf1bd428e54dd8a7614dc2e38410a68b14ec29c9344a9b7210426a54d980fa104aa6bc5370a720364232484d902e2132a6ac04b07c90a1e31c8286a94714bca5154d38b8e105aa68c60b0a2e4f7a92ac0c324a920260e38808a99f0eac34a8752a6a31a6c25d531b8b024c6a329c65326a1190e32386430ea553362d381f0a99718f431d875282e306dc1c9809902e14a6e0db929aa9930cc43b394bea98f043408791d2a407030c90154c58e76068489946118c22077c44f54c38d221a3c2b754198bee5062a60c76f067e0f8290dc1c3243552fe0e1806f2437486c06854bb8b7e52eaa5ec6db0dae1cfc217866f26260fb489c54bb8b8244e2a5cc76b0e2d1f2e2dd875f017244ac3e58dc6a96f19a421754b58d2612eaa59c10f015a0622a58c5ad0ea552be0e6826aa4b7496c18654ad86f20e1460c52558c224954a068258a66314ec1d28611266209623ccd21b019d04063cc8100a957204c698537d8b164df430154a98c7e11c2858d0b129522cbc1b68b3ea9530e041b78baca163) (ReplayFast.packedGroup 6 0x1a163b2853511a607440e681cf265a557c8d58941214e0624855830f12ae0e846e1925b01e61b54302893314aa1884342887b12ce25743f588d8a44f10dc21285e10176182c978929b110a21ec3c987fb0fd648cc89384e900d20f7c2048de1119e23660e881cf265a46aca6094fd11ce236446b92ab11a9488645a84cd1185259638f955f0e861d04898826b289e069493e8184918309b446948a7875e1da490c9249100a200c3c9888104f2488446080970162259446981cd114e033405a80691b86513c30288dd8b6a188a460d221075e09e446981c7118202d46e18605295e51d2460d221243220143fd924911ba2304913840b118614542848517119a23148d588b691bb48644018881100a1e4c3b481c7297e488c46e52218ed2256c46480bb297e23b24b2c965116d2536266894ca43707340e7852f284a02c4aae49798176486a4b3c8850f2621fc3d081bd00de488491949658a2e230a4afc5171299255628b895492a724241b8894292971d944a58371120202eca5f88ce92971d944a080bb297e236245fc8bf117a0dc445b493f927e257c4a589530c16482428a894c92bf51c41b9860b12bd24fe4a0893f0c1651c2483cfa303f2413a481c90312f2259c484490392ca241c284890292cb143428b896492cf14444b355bf8386510aadec1d1039e0d8c1b281a50e82370aaddc747097156e60e69467a8d6519aadbced303ee3902adac1ab04d556ce00d801500e5529e0e194a6a97f0cc4a5f55b18c165102a57c5e1295d1a063688680ab5f41cc15a9008923b07440e7932c9237180412748d391a62474266891aab5b01cca2755ab8162093aad4c06f1d1d569e39b91c8ab4b39f41a78e88ab47557ca7a55a1837a01bc09f559f84fa01bc74155979f6a07dc757436b82ba0daa391c61304d51c1e2dd95968e0b1c1c3918704ab3b0ce41f055658e7e1cdcab28366ab37475416f52f581e64bd2accc36706c634062ed8d00ab2f071c3059212ab2b096c138559394a6179c52b55918e8e1ce4360558f8d2216caac6c67b06cd562e15a931aaa3f00ac70e507b892a11fc83d54498922123c23d907ea86f144428d851719452f161bf8bc4a82f06ec0dc81b713c50dae0e881cf0dce0daa9d9d3b3070a0e0c58853b397b60e2c56952138ece484a8fcc76b286d47260ce9132a08f51249d949818e821c6a4b9c695061525be21d871a92d31cfc38d4963837e510a18ec31d224523ce195833709d923ae1bf91c8829305248fc48e383360da2470c0b1031120fea0b88568ad71b7438d4567890241ea2b0c47b1ed11566a8f849508fa411a1e6c8eb079a238426688f2879b23ac1e6856b0ab2159c2b0896f11c6258a26cc4d9107e0f4a475c96912de25cc1e68981099e23aaa36c60b28d923ce26588f2a0db41b423e905eab1306f4ac3c06f2a1d25be4b784bf098623aa471c4cd11c55616240849720ad560e11f84a8ab031a543624fe79fce08d477d557f8372051c0b7557d83521d4a9cac0370b064e543f0557b8d2a0c1a996c15106c511ae29c853708d52bc69968af0aaf315ec4485577a2220f5aabac73f0e6a1b12a1ac76b286955cea0a9132aae306fc1989442a8ab02042e59454aadf1cfc38c50bb838a42ec2a15283a55a4a0aab0d561030155b63af80bb0c1616ec8ff556b85fa07c2ab4c1c5241151ae102946aaacf17843105565833644caab1d4771cd61beca27556182a20a82aafc1c907795576853826aaab7179ca3b4e3f9c7e390a889d2b50f4a444a1e6c6930799556607f865b26a9555e3c980ccaaab067c13555539ffa41c411b8fea9ffb08cc1208ffcaaa30a8416c496f92d2238647084d1098e55444b7869312c5554626383cd12c5553e08b8184aa9b045c0c4545d867a1a541d58309060e06b4094945d0ea5552e0a6810d030955263238470a65b0e2c92f4af1a4be2bc499655479eca0b2c83c5411858e4a0a27cc75309f24e9a386c7130e1a1d4a9b5c6730d8d05660ac9410a3ef14640dd91f687930f241f6936b2a1955162e685cf0ea5550e1f693f58d3e4fd2aa0c58b2a7f18fc33f553d8bfe17e42b7553ba676285c07f8a52aa731dac36455378ce61642a9ad3212a6703c48754c97899a325aa98c1272a1954be31f8476aa5b1d1c39c86c8aa5719a4337856eaa171dbca855529950e0de45345527aa4a3d6c24a8f66aa4b125c24c905e98470e446115523824e12e2a90c6930d3e0d1a9d0c76d2741547e81a847f207954767b884911ed5546e24b84951f05545e11582270bb60d9a2d6c5ad0d260fcaa8ac0e71a2947868f08664aa1b1a4c25c55019eda1264843446f87920fb409384b908de15baa6dc0a5218d29ee0a08a7aa70b0d3c9c28216a98b1dac38c873f085d50a610c826aa7b706ec2868542a67b44446985165899a2eea125c5d30496113230ed1650c394c8634f933ca5ef0884372836a88bf0de413e92ab25ee4a721e2c04b078a1dd43b9845f264136ae6d591d6a75f1bdc32f53ab877209e29d3c64308ed4c96a6d881ca5ff163c33f52ad856a0b1c1658f3ca5074a0c15982c5201d4a0e7b382ad1e8d45ce22d872925051eae28b86348647047c3d58322a18308ec2f890c122e54a4e3b69316a4e315542b2867ea4bf4c94578942315cd4296058818698b701f462d4df79bee0ab486987b7221d))))) (q (q (q (ReplayFast.packedGroup 6 0x23d447b8211116608c4375801b039a005412681df1f223ecc142828304fa243c2be801f03be081401481db0f6e1ee43b9886310e602fc025860f0d1217ac6e387d50b3d23de00f81cd03be3b5247ac021039e025c48d48db91b61f62473c6db1205236e00d801506d623660398de111b5234e01081d12b460b5a342c1bb22bd156e3ec81d1039e0084897801b002a15a42ad8943121225f434283771252234403988d912fe37842dd8e7c8d0b07340e788d31f0d156e3ec81d1039e0084897801f0ab6251445e860d0eca459c8a0887b2ace1a122adc01b002a01cc00f855b039a158c0e788d91cc239dc0ef81f903ea244473a85c3067a234446648d9803e07442ad81cd0ac6073c48c8f8d0b8623441b588cd03be3e1413e88b900de2352466c8fb06ee247a342c7d9039e093c3428021039a158c21e84270872506c38f86db2b6623347c6913112063e2c0fd8fe0919b008437581d1039e39fc7398e7b1cee4af4156934c918b077c00f48c3900622044028793003e073ca2089331bdd22d62e590c0914f00c4995402180421f6600f862184a209da30ec6390fb238d21b5c1d1039a24b2010c01f03a2073447b8021119a261c0e288f500de131ca878977264224f2010d5b311ee1874464802112f60dac4a288a71bc21882453c1d111a223b4495806f06560de474188a704fa24e2010c1c5003e02e429a81d10ab607342b186210b862344476892b00de0cac0108e652af6077c49c4021925623b42b1855b0b86007c1d281d100420054898833d245624e40798111023e4ae448e814b128918860e881cf11b61884495837907222514996890a8c43234446c461dab6615a447b86211186231430e88db122a234446584d11169187628586cf003e18343ad81d10042156c2b181cf002a16d42e188d1116a245445c81c10c3a17841278097016222dc0888147255a4a4230ec61d2565230e47b85692b6618843ad81cd0ac6073c1b588bd0da2239c4a08949049e1784220852b116e230c0dd837f028a1c0ca92849711b644c48a78ea0929318841b588bd1292378446d837f016222da4a4c36b117a1b443ad88d1116a245445c81c1016222dc46181452ab125062ad81cd0ac639ac2e188d1122a49e2473c5070a3222dc46ec0b1127d188600f860d0eb6073405c81c524a647cc95a92fb0a0e188404b9257019e17843c99563110a2372310c01f017218340e7824f0bc2188444287932466239c467893f83922f0a499c5e1196524b619e957a923307340e781f71f0d24560e881cf11720de41c888bd265a22da488c1d1039e569247bc8c711d201bc4c188f7122a24a4468897f003600544be807311d23784488491583a2073c1bc839112864cb44844911839a007c0e885bb099239b44b881df264224da47bc8c70036073400a88f711a6243e0398e6691ef01bc47448d3803e006c00a81df03ea07dc49b8073114f156c2b188db1d1e0cf42e14685846215a6a71801f8ab615a40e681cf11a61a144ac88a711ee253c4be860b04da231c48a801f1306180c2f385330e9e3ecc442809703ee555a00fc01b002a01cc34288f7129e234c1368915118e229c010855b003e158c00a88db0b86234448788e9125202cc484811101f2467a47bc8a70d0a256446381c312fa1d9c90f880510061e4c4409222914f1a1446995bd1286229c4a7836f06e60dc448a898324362422453c68511a656f44a1826d122a0dec1be8909114e260a468d4c1125923062dd8622914f234c3b6852f2abe234447b843f214e06246e182d513011a1634288a711822344488892d1bc2005400f80b3003601cc48c492d83a20cfca7a82d6923307340e792e32b7251a411c8f8c92231a1445388d111a623042b680210ab615a4a608911087e10ec2128603214e42ac8d58dc312c211dcadd491191a6229c34288d129823784460801b039a005447b8073122246a4aad92e2922323d4268898891ef07340e7852f2abe4a4c38f874105aa09ac0d2950491a3234c46095bd11a223dc487c52f11a6008400a8919087e553247bc90f11ee24441c688fc91ef0dd41bb88f6921f243c490837b11f1246601081cd039e00540e4852f22d21d0413581a52a9d2346468890f12420df449648d191a20de41c7891091a324641ba8948914f229c47688d10ed2229c464895b124702eca5f48ad8ada07442ad8569039a158c9908913067622b2489c1d1039a4c842b6855b0ad2158cabd88ac91a32544453c68511a209e446981c72b7a07440e681cf114e252c058921b049e178421d893f2156429c198831924b6235a453d5bd117e22f490d837311991a16453868511a1236e0e6944e91a3253446d46858d0a236434288d1244207440e6957b1272006c00a807311da01bc18f8e8e91a3234c342922103a2006c00a95bd128a234449c88d9067e24ac039959f11d923664c284cb12d523460e881cd26420cf464e46858d0a48843b288d304da006c0e68015122602ec30595ad0b6a188c44288d10f2648ca342c55b0ad208c43428603039e1d3c00a801f0166025c91088d90b6a3784a60890103a6248a480c7650c1647f45f648d98036073400a95ac8d0b234c1d681cd0ac6073c34288d903924a4c297896491b31a14118801f039e0054059874e8d0b48843b281c50bc210fc21d8425244e1a144808955227d) (ReplayFast.packedGroup 6 0x257e29e94371632145458a495b92b625944af93c90922355c24e896092cb12142418961886e37aa4afce210936257621b8ddc92b7116c28387430e76255c38d93e292af116c29e8957277a2c2a4abc53d1425253e05d860b0bce458a4a6c6c511e1116e28381a1035214f40c380b1129e116c4a6895312ab2d642858b5092a714542848b60929b253c22d8c95097e06a428381a1030e0614056894f08b632544a689530a16450a4a9c7430e7606a429e8c81071e0e241be8bd31886256c615494da79214f46df8439084e10fc6db8dbd1b96120c26e93ed19024e2c37a8d871262374222dc1a90a0e06840c380b10a7a255422d89530872109c6db894d1b79116e29f853d16b62d7c22d8b5292a7253c4aa89530a0e06840d481850e860e3c1c4837d12ba13742878957185a4f54969495d8e861cec0d4853d17c2313c61a895bab3a0f84874958c92ab253c28381a1035206149e48187016236fc4aa8427087e32e437d824116cd255639d853d16be328c1c783890df22f8462789551c41255e0d485070342061c0588b53030a1cec6de86f9071e0e2470a8bd5188a255616a83e092a714fc29e8c9b1946116c643495193da14544fe494f8a0e06840d481870e861cec550494d89ba120c63d494b8d8223c24a4c62d0c5e37746d78d8a928f11dc31f86d70e3525169bc8a0b06e628321f5c3392aca0fac18487352391250e3b791c91b2525062fa85fb11ad24f6008915a927700e493d49398ce619ac2b74937926e28dc2688b8a926f132c2668a3e926b460c6884933899e1334635493181ca0b4c08b492d8b0600dc24491e09257515469848fda7760a82093c8fd024e12da494cad90a262f82490c0992581247e34986c4923b42647b5491b8eca188a141c1b7050524669c190c3268505c689e8170922b161c33f49118b0a180a3e0ca250f8228a42618b5a80c7018c5f4490f8b8216fc2b7490d8a2649ba485c15d0dce4f5a484c1dd2332169c085490584da45da3f7c7ef05df1f9c17749038156029445d48ff838a47b247ec4b51a221a5c14e41078002002408345638ac6169c2d28067004510c69828431247123ee021927291f3169c0e685870d72439ca6585db0add23de2d494b0879b0f34a9548f5879a54f2476c3cd28311b7e1e686de82af0f340ab48e7879a2f6246dc3cd297523661e694bc91af0f34a6148d3879a531a468c3cd2481233e1e692f2919b0f3488f48cb879a4622464c3cd21b9231e1e6910891370f3444d48c5879a455a461c3cd227122fe1e690de917b0f3485b48bb879a42e2011c3cd004515be1e6856e91730e2c94c87ff0e0922de1bc92aa91671bd42f748ad8c5e562a43bc65b0a2a1c023efc1f91ea91f6606b862f0fbd1ea67c694528ec33b4c0fc8ef68e67069cabe470786661c1a356c49120f51a2624193948c1f0ebc57845eb8ede51722f4d3111c11167e32395088ad31b6c9b0455b805e288a216c1c719cd0d5612492ca86a71a3ca5b43518ed2315a191c0e51a390c761e68251003e474a142c37f0f510a0e289935884a714e4950421186da508a107c14d282502fe75f81351ef500862bd85e88037450444f4015803e005412880210fb20724a8c401583a2073c010912f003e0e940e6855b017e005400d820f128624244638351069e06dc1bb81df017224a46ad88d112fe0c8c474420f841e0a0c29a801b002a02fc2ad81d1039e0084897801f074a251448588c906a20d3c1bb80b9125623444c2832311d9083e00d8569017e07440e78021225e007c306820f049e025c10886ad117a22dc1bb93df0b7622e446888ca842315a400d80210a0e239ca0d420f850a15a200dc01b017e23fc0e881cf004244bc2b4894f12a2007c300824f012e22fc4af86ac803715a40e78021123607440e78021225e02fc4a980150ad2007c04b801b06e20e0c4a289210c1a22fc12688c30d5a0c742839431128d006e05f81d1039e008489788fd06da23e400f890b0c1a15a44a98097002a22fc12688c30d5a0c7428394311219005600a820f017e07440e78021225e250c4848937129e0ddc00d8928802b083c05f81d1039e00848978211002a251449c895106ee24ac00dc33911a500563ec820f04220a0c05f81d1039e0084897801512622334468893b09a2235a00ac1d10036073400a932106d601cc6f08253117a0ddc7d083391171094e3b2801f0036158c92991f302d656e421c83c6842307440e688ff11f60dac99088cf121a1324482420f817e07440e78021225e083c47e88fb06da22b447c420f83a2073c010912f017e0dc41c18931115a248205fc56911b602fc10787d9004223ec141801f117624e43b292530a864f6c28389350db6506a107c0bf050607440e78021225e007c10788bd128a543c10290d6841f02fc14185350ab6007c1d281d1039a23147c8835304fa083c3068253042248644028199023e23b2108c01b002a254449588d111b1083e0e881cd118a3e4413e855b06aa0d4c00f8211017e0a0c29a83a5085a096410787d30fa206641768732885b15a40108601039a007c2ad80c30ad208c401086eb039e093c7d9857d0be221c443b88170f7e4d5c0d78fab085a3e9a142c60100410a0e0e281bb116d083e3b487610eca25444c288d1125502fe2b488db126e156c00f81d1039e00848978943041e)) (q (ReplayFast.packedGroup 6 0x2a961b0822e87a71b7c1e9492992522cda550c76f0d8929fe0aa802294fb4eec9fb43eb85160faa52ac31d04d5288e030805d0361284e078864b273d26162498a0e92ef015c02a859a92cf466c23a4089856e02224b0c01d022d257e0b981b0890b257c2428f7909363da2242c483090a3dc24afcf751ef9257604781b092b71a549994957839247924a6c5851136515a4a5c58b24e2180a4a4c6930d91018e1fe84ba801b0034031493b801a49ea496c00d127523e600688f891ef003447b4909801a551227cc00d09f1233600693a68e1b003438648c5801a4b9a45fc00d27f5223e0068be282b700340ad4889801a5112421c00d15491f7600694008c87003432147b3801a532a3c0c00d28151d4e00694ce8ea3003467d4645801a19123a4c00d25a91d0e00688cc81df0034077473b801a49f2390c00d1669198e006926c8b3b00348c7459b801a440a2a6c00d233114fe00691528a7b003446244e7801a439a22bc00d117d114600690e2888700343904433801a1d4a0d8c00d036110360dc837117e2472a1e9c00d0c8644020d4ca81097e29f20d0c00d02e6438a0b1c00d039a1c2438785f5233215ba038c4cd17b90036038873b0a7e1d244a58407001902f62ce886280e30034203895e809b129409b8a4c801b02f4206804d061e1cec29f8749129a00dc05e804d03ea336c00693c719c611f41e9880b102a20d43ce80f51b02332466082d300e1042e316892c817b0804026405194f62a741b98a6a809b1d44026805119e6258435e895680a31cec29f87490c9e0144660849911e21304360810b0c5e18b405e410b8c9e100408540518b02193c00693c919c618b423f81630cc6223c3df810b001a10cc0288443088232f48878cee8217335c01b810a82c714fc260404d809a1d42083c25b049d01360268960809f155c2e1404d8e861cec0d48749009e0cec026864f08a21b04313862f0c5a16fc0fb81071b2235ac0e893a315aa243c00c8a230541041e29f853d1b5e11e42a68d5c809b041c02686bd08020682083c04f0e761d240b182d50d821004083416388ae24240b144578f661af46ab4451809e0cfc351873b0e92193c36084010c9e00340838029263604e61188278809f1a8c00684330a7e01342da86bd0052100408381a10b02115c4a48663111222343ba879b0f02210c0fb84510096013c69e93c91bba461c252813907d2134c5ef915f0b364f3a22bc6a30d7a0684014800d0866014425491510c4e18bc3168015121e115cac182410466259c2e9844719f9115e6df8daf1b0d06860068deb095206846e8410782c6041c6f58d5708fa4f24710410782c6125423f84571a7901c6006853f17aa2f4426384e6809f00342198135020e29245288a53030601c2026c73b0e920134360895b009d1d463ee8ccd12ba1d446d08909840a10040264751801a160c8d38da9278e36bc6d987511b051f7669a93c91b5236745098da108fa003421980510952560c1208d05088e36c23a8c57f1309139e006853f08d3292c22dca51097e2932206c43300a210d466b410b801a335c8a88cf2817b14fc29e8cc92786338a006c00d12be003422d810a801b02f4151840d1b3637441628d5701ca34540068cf2834310cc0288241047e38e42238d26801b10346e8800d058a355c05e8d9b02160a8c3a181a903ee06846ba400d858a02f46cd8d5701ca0a8c2198051001a4c9c693440d858e02f46c382cb1a7203941518d15058e02f46c3810b081a0bd44bb440d858e0b2c69c80bd1b0e039415192a7053a157c20681ed12ed10363a181a906d2096c4bb41a185ea464423492a6821706840858db3058e36720d6c01d0459042e0d080bd1b0606b43a4840d0216077418590db09cd10362738587034202f46c1864103a20a8c21980510ea21d0c0d6873b0a7e06a43a490db01ca1bcc206830b264e0da46d892c70cfe24246828243079a08843e040bd855a09ec3ee80bc944b26844ce84c5134902f613d80bc942710cc21a8050817b02f41518a131a7210cc028800d1b2a3422509c1a11b3a0a8c35e89fd8b0e262692c855f0b8506864fe93c7061e06b429f87490342284c15c89891b7e0c2c25291d71b75284e4fe93c7034207d415f853f1426475c6a484a51a810686192832b061e1cec29f81a1226629f2511c22506d1284e15f8d2a813708f404d49fd85820ae46e84989861e436c5554987a3b207c24c2c2b723bd24a649485190a162b5a4c1c2372705139e2738d35057234e24bfc4a512e24d4c98f40bd817a37441568d9a92fb4dc462d461d869e18724bdc25b048e09ca4bbcd6103ee334a4b8c4a5222d25ae2c082b528b1259e29f853d1b2e4f0c70f47178cca153c86444338e2e10cc4afc10b03f201324abc10b12b6013222dc6bd12c110ce203871712ae116c4b08671022a257c2194965801e53924b0c53f11e1257e29f88f10d7a257469a813d1981257609a8137199910ce219845b14fd256e0ee8d4488671d0c4ab873b0a0e1c7438b93c70866123c4ae4433886e121c241843312ae180422d853d1b6e376426e895b087e34324adc23f02d62b02219c9570c021c5c22d874303524f54219842b06d235e46db8d3d1a1a1bcc11c816b1576362a38bc73b0e86141c4ab895b0e2d255e22d895f12ae4f8a4afc53d286e257c284850f163d) (q (ReplayFast.packedGroup 6 0x459e3b59166960f2ba4588837315e5283e5858b07098e283a910c5570c05346668c91b711e9470628d828498ff27cc6468b0f121a31fa8d0c01323412bfe8e088f0958f2b1c16282ad1e852b1e80582b31ec51df6445877d26852ae60ce818092ef005c4bb41638bf6058a43bc75b10ed0dbe1b78ab893072bfc563436f87020dba47ec57d1305236632088fc8dc3236c46c409b8062026a148c6e10521032e32080ca8ad71db42b54943867a250a566c6491599486e29c929687930f24a5a4625836a189270cc02b1c3148661c895589093054442451c1aa8634421e1c3c32381479e34f91e68f0317343c048cfa782233a901d0f703ca4e6a8fec2c5058e3d6214bc0c9036105560aa8296994b123c6524a25944a54727a8cf511e96120481a51d3a7764f0a652c49519493d4623e84971ea1472e8e591d3070a0e2c56c51e1a3c22a041958bbea3db0c941958a86a3c30c941988a50a0ff0c249e088bc9a0b34140e683049a6b121c69a907ea3bf157400b91349ba33744198833718a5474e5df839115f1472e58f8c5507062faa8e4cc4b07222bca468d3c111a1471e1e686c4852f005414b8368a37303b40d85181866225148c0429185220d928d3c331063229728c0c331230229da3edd1a70fb62efc1bb8c1c8fb71f6c1c18bb2a34f2be43ed8aec852b0a541b2519f8eba493244bcc87185a0dcc62247578eba4f8444b46558eae1954358429784420a5c1b34bc5978a2eaa611c2111845466645d84b8a31f023c11744a1a37212848e38484a31303bc466518186e2286a41fc75b107e150a661c27b1afd2d266618432958f2b1c9d28b48a2cf235c6c587090865456e51191349aeb054c6ba4ac5958a2d5a8abc3310632287a8a9c325066613b289fd1831f4144e636d8432a23f043408780229aeb069c39981511ae92b1e1c28383158d44269228ea0a20708040fa8e66a1bb4374880c20304023aaa86ed02d040a3a3a7d8d0dd040607d47d850e99ca607dc78e4ac5945a03ec56250e79d620a1c74250e3a29e3a4286fd2a503b51536988854c926b24d499047ff8a1e2d7a37fc75d0dfe1ffc96b429585220a541a050dd9f3607e481650c3802a061c0c4803b11cd430672182351ced3b8e11f82331dc52bde57b9496a1730dec5674f8da89e51a47c6823928d542de16f907b88ea4252566c35f01da0a821b7c36f070e2b327edcef1046a3f6a7f5c36902aa2bc41b24eff9fd608d477f506199a606c2824c0c326613f4eab082de90df3a6410290488b7b15d443785bc9f572a5454b850b15393e7651d81df14c13e3e22181129f17077c9014f878f6619da774cee9046a3f4a7becfe3046a3bda542c8f31efa0c941968a849efb3df42764f859f3a07e481c4f7d866e0ccc5234f799fba08d47794f759f1207e47fb4ee7875206c275fc241046e3fb273fc03f08a12c662848b189cf708dc1208f869c43388473f4e739fb608dc8174e6d846e090473b4e6188864e7271dc2a3065d38e645e83488e9f1d3c11f8ee69c6b154c2af86769c4308cc7564e1f826a27e257ec33706622bf270ac8bb117a1a82704cfe5046640ba6f7cf8f04663eca6f5c32911e1377668888f09bb3176c2194dd1a9122a026e5ce4104863a726e1c23f1df136fe12082431de135e61d4835b1af136f61d5812d0d3e06c41b084329b7751e412182371dbd36de988854d03d936ce45e87488d43168c3504a1b928a286a6d8c7b30c8a0b7a57fc381071a0e3c57f49b1837a26c26d7c1b50509341634e830899df34146774da989a22f526c6caab13f111be68c846f1b191b9637286e1121d36863a891309b3b28ec5c78b949b3742540a04ca5944a3df21e9c3d308652c5e65285190a162c5a6cbc7470e721b126cad53321ed36462d293509b17235c3604d878a32507a6c1c9090c0535e60d880e915e135d648486e89ad716cc2b74d618bf617d434e4cd3802e334a6aec6432325356e99d953b1531355e3b7875292b71dbc4ad4d49944607aa6a2c69d086535063b587529a7b15340f84d3985fa10ca093c18b024d34d624e84848943121425091b89a57173c370856e9987330c34d856e9a4f159411641a98352347653d8c41098e31120d4c1a9099a130c626495192a2142428589f49a1b07044cb4d09827a04dc72e4d05a30204dc71d4cfd8dbe4fa267dc8bb11e133ce077919299df46047204ce799ce127424f903c99cf40dc250904c99c7126c7a94b23990a323428c8b0e963b2c8c28a8b1c944b125c24c849321051a7634e86990add27de4fb8a2499b708b42b282a08bb317642194cd78d6a1aec2194cd3803a04ba666c6450cf5332600a88c31869330646b86c2997b30d439f91f89973021cacc822699670f041e19060994716bcab54c95893641da62dcbdd0c05315e7ab84932095313ea1c8e8e86034c443228301121215ba61ac67118571dac38c4bf18e7e1cd4361417d82fa05dc0d84be98d7e470a2ccc5991f512f8e81882cb1e910a5e14b856e97bb235c29e4bd98a9a07ca5e1c0e500452e2e2c7953e96fb2df45c5899101fe262a5c5c0fb01fa26a25bec99b139a03e44d74109805a1e6c3c3810896c315f42c08f8296b722ec25b4b51805e43ea59ac84109a52bc6322829c95832df461f948717f52aee2ec841e89f713ec399420984120eda555c6df0a05) (ReplayFast.packedGroup 6 0x47aa98dd31b04824c7e0fb8f9aa637178482551ed8a7a1ecc48a438f94b635048f6838f21b94a762f3861ea3930ca40f5918303da04ac9a850b791e628b41968a1ca1331dbc13c50559d321bd474e4a2194421dbc3a98b2706560c4c50f504b9d1e090474e4b27943a0c7c5934ff3a05609048254fcbab6e0914a3d4f2181d20a7a510ca21266537767788243205d35ae747823f1c8134d6a49948a9a2b2c2c622837118592c66a1b8515163131665d9837317d5247637283648f574ecc8e48bba852b0a541d68276852b0a5413c46738566401a14ac29507fa0f2e6ee8348852b0a54349840707fa34441a0944b0546005449e9377007200ec25d819d034612d41188403234209dc12887ab079619cc1688c59030222ac124842508760426583924502111eae2038403052a1a4c1fe8d11096a0d0425d81a3033a005449e9377007600e413b825128960a8c11891a1061e0f2c339866b05a231640c093131156092421284db0ace49147f4877d20a9159e97584cd143625143d58a86879709dc2039241257e4cd416f429587fa0054203829507960d4c2b383410d2a10bc33782770d2a4cfa2b3c671248230d21e5c3cb0ace468468a830f035201a498f850711c210b463a9443100a21749ca931b1fe6283a2dcc385190d159e20191a10796345414a85b926de15842038d3504ed158684c8567092615822b3d0990ace247269ac1a926de1aec1a08695061e141c21e8635049e096ca0982191e422ae4975948a994b1aec3d993c6911b1e4c89345b98682468468a86a3080e0c3cac88277111a06a42168c752886201442e8069080e100c1fe801526364c7c28385b88cbb3fd47d545b98b2216e4123825d04b608640c48d6b160e283c31392b50cb9223620191a1212a41ec23994fb035222342958c01994a2892446c60f2a4d0f2e60091a327be0a5469a824f07fa101c16a9591237e563c92080f3080654dc19d94610d460c3c034844904ee4c248d7942f02a6189c39d81b31f9631d40d4931f288620043d093e3111a52341e594a09f973f2c808c48f092242427e5cfcb1f713fd62638c709fe73fcc95a897913e9300613b8403080e0a54a9b83fd234200541878c0118b319ac4658cd70b72176c12d958f1271300613b82a3046246840349591216e16e4123825b04324c7c9fd850703122c1a2dcd40b049d0a5600a840704ee0a542fb85fd25650a568d085b91a2a09342f0830f087606245da82950d764e1c3d9860518ea51c40d44295849a468468a843b03122ed41a08277049217841fe8403002a101c18780692b22490499d88f5052a31d40d494712886183c30588052a4e21747f945b984ee09242dc91a1080e00ec16a91bf063a564413545b986760a8c13b8251049209342f08231080646841878069084a10ec0c48bb518ea06a4a3894430c16181c400880510061f9c42e888118020b447f9861f26de426462c85b922b24de27f9d31b27aa283a62cc48718b2084c445834f202131667f9847b1fe9300616f90b704f6316494e8c009e2b08fc78a537b9fde41d299fc8cb279d3f2e24a8fcaa4431594910508189524202583d33f160e4dec6255419983a0de462a5057a58219da243d24520b23d6c2439056a827086412f825b10860c32108c2110c1e3062a05c0391aa6295299fd33f160d35ae465826b043a1a746b554018c0209e29fdd24529154fb625f84cd154d4fa664d84c315614f8e44b8051098e04fc9f0c11f18094f7e01d817b02ea24ea53ccc3d099a29e2770cb13098628523a7cee10e9d4f6e2ae919d0e454f5e0fc906ea7ab4ad4631465da91a522c2c1888d0cb94f3e99d853ca79331d4a1d81a8a78f1ba466b53bd83f23ef29d3c2c7055a40529d2c49508fe415a446c88d10260f44a454f21892e11f4a488f20a28706a41c48c79990e450c63c53958eca1d646434f6ba00e0a1c82b4f079ed63c1c0b48ecc9ed705ac0b28f6a821341547ad90591fd23bf4445816702121f1a9bcd25703b5351638787091a8931c663c850b18e12ae60d18ab8a6e31b1c34995032a722e2a9b0c2c5035d47a62a991e8a6b30a7c9f38842a3730cdc18f8b3aa2df00d48b740e981d246e269ac03902e605e449d44a18886045a242c4a1090a127c69a53538d2a1b0264bc58b12121c243014c75992e31d24e7c9d11322131c4e74bdf97ce294c2638bdea6770794ac74abb8e161b6c55d844889f713ec8c4533396560cc450e533195f61904773c0ed01d23b9c14d5327a24e1e549784a2186560c94510531f835218d498dcc7513de31743b38978a5e70cac192831314b54b9e0f288f4a5af2eec96ac331149544e63b69138a597362c963c67f25834f9c3d945d98baa176295ec70b24814ae63a98d3ca5670d4c465916680e3130c03852a58f425682950c5db0bae335a94dc325065629ea94cc3ab0d2a2422660c5fd1981495e01b9256a52f235ca1a52918ed61c6a6a2c3ab1a89299e198831914cd49f698988f0919f1a544675259a4b2469a93dcaaf063e304a937c9391b2d49b602794f8a4b306a49a78331063212fc52f5157a2ae2ce418f8a20992f325ca428aac992f130c64b5257805e00cc766524d82a2463a920c73f0e6a1b02913d22726b548ae0b28108a44f53ec984404f8abe013a32fc6270cbd469e8d38bf9063e29ea911d2451449)))) (q (q (ReplayFast.packedGroup 6 0x56c4636413b8bce187c43e8879142a04ec1c9851b09321c1209dc5e70c3e22143c987a7142a146c0b689a0821704ec0858ab1155a0dac22082691429199e86381130032233c0f84285836e2682134c75913422a3404c81b7129d04ee085826f06d617042df8285066204ec09e8137063e1c0c13486670f9a342445c8c150bce304245cd19b1a2253c473647cd85a643dc9e38c1512263042333c6932aea365c3628d570ede31445fd85e721ee0a2c60e837d1d5909a618f813d06621a3c0d48d092982431c333947b1c4209a447c4667aaea365c3334703a8ae488448893e509ce355c33386930d8a1dbc6228bfb21ee0a3414590eb04f6307494784771afa2be2333c1a90ede1d4c3334441a98209e2142c36b08820a142df810b04de0054825893900de111c50185e713fd111ea3d902f04663f942eb88f888830a14085844125da111c347cc750bce321c2618c9a88830a14085836b0802111c35182a318ea1c0c63c84410bce1dbc74e905320761b1475d868f0c5a465c82247038986326c2f385d1a0a6125481d444198f2450c2f3902e850b1704085826f28ae4f9427382848217042c474836b286a1a54348868f0e7e19c43b58ff904de17044878441269e2a043e682730336067c66485d304d60da495c80192aa111061b594350e7e30d4085836b286a1a3c349873f0ce22a5c17086710882465c2ac4285821624442e885c10e060a142238c74850b0a14223c69321321b12142d3cb066a22e491094570bc20dac13c876f29821b1422384c320f63b8464d9565036a03ec28d8759050a30ca223cc79141e27bc04c890d19de31ec22391e29173111411a8cee8e07170408593cb122248842f0836b0e06320c6548c750d261b143b78c510802156407391a51afa2c6c9ce851b1b5e22e2381c9110b824f2c91085e10b6a100438186930d8a1dbc607855901ce46946be939d233f3f9c6d7c4951ef1303e62e8c450c164742381c0f30ba217848cb8559272a31e43818d7d29da48e450785071b5e30b2381cc79272a31ec3678c0f2982283c0da8df30726051c3814c0f835206fc0d493c9244a0e24394860b233e31742878c6682170daca1a86930d2a042c18f86679812130c607410b86d650d439f8c3506d650d4349868f0e7e19c417086710dd60a8c8cb84410ab2199c74f8e9702163a42333c06f13dd110633884412521198633385490cc14bce7bc948f1fcd489662a8c6d0c1650ea6abcc551aae3052486c5e70eb22432823c32923210dae1b592e306d6074c8238a5109da132c5255165a2fe46dc0ce83bd04f1411e1b581d309da13442678bd49743557c13c4b9b81ba428252fc58f0811296e27480bb2449293e0438a4384be4ff2510d50b04f1260e9798983148e0c64521498386620c7c5cd492984c609ca46aca1d00de26d21b5c36b11aa3e8449490b308124dc43e0492991aa1b1c7d0836b2a5a45f4510950b1a8209c412d87c121ee365493590dd25a64eec4c191cb125218d459548d591aa1acc98885bf0b820054527866914b614f2527c36b149e235613c876f06d62352527c7c1124f245431f83fb2a052356362838f8d261f021b5c38f0ede0e9c1b586c72a5a45f400a950b0d921ecc3488fa1216607b4204825b0b1e235c33f85f50842177a1dac201208d0dae1c788d50b6a074c1b58a5f14a2294c1da955f1496293c50343b583a623541c783a70ede17042df83b50d660dac52f8a511b06564ca3d93c7124d297e18f8ba3099a2e7a489c5e728f50dae1da838f06d6170448987410bd6190452dc8cb04e52936511922c92270e9c2e0836b0b7e47b2480d22d0032541a1dac38f0ede2354aba8d970d8a1d4c34983b508d20c7c5d184c717410ed63b787530d260c4c1958a6114be12fc94d438f91aa0ed4a96917d071e293452383191486350452b838921b90e3e46a83b522fa54b4192831306560e3a1dac8d526220ed44898a5b14a2291c18c8a431202249a52dc331063e2efc5cd84c712022ef21dac5b511aa55d46cb8913149a29445298a470632290c6a08a5726760ed2526c33122ca2efa489c8d5064a0c4c1958a5b12260fec688491391aa0c940d448d584f21dbc0e9891314a2294c46a955f1496281c25f8a4d129216d4527d4d1149123560e9891314a6294413c876f14ae23544a489cf1bca1fa450348d583a6244cac982790ede235498885c10d6616fc6c1947b08d224049e34927949a12fc525491384f21dbc46a931103a6244c26384cd149e19a4337955f124e2f4408a89490d2624042df890f0a7a4f1c48485d728f6480e11b8334949f244c26684c704f21dbc0e98a4f12922f42527c913099a131c13c876f11aa4c440e985c10d6616fc6c18bd112024f1c5eb947b0bce2f6a489c2790ede235498881d31226557c5ea8ad9022a01c407d8949120239442df93c703ee3c6a489cbe70ede2fac2f3891312924f3a489c76f262217043598d831d3a01bc4e849018b82244c8cd832921ee3654875920324d6184c37284e691ab074c36385b50b8209e43b786c50d262f7c9ea8a5111aa235c527955f140e264404c89011491293e52b9593132237949038a070a1635f452753d58ede1b14349807107f21a4c9e7c07117a94f1e85991eb29694cfe891933b9006220494e51ed8d721acc8f65333a1d642cc25a84b70b5e) (ReplayFast.packedGroup 6 0x27fc170413b828212fc09d48e3898e133409e813718e23962386c1130d1e1c32463c2790ede44ccaaa82728e1b1d3c3e68703a8f607d410082431c791a3e2c2826f06d600543478e29009e1fb48bf91c3276209a42d1870d05c20b6407282790ad60ef4a0a82a08d1f0dac2c2826f189e16fc00a826f1b2e316caba836b05c20b6407282790ba61dbc899929911c6223a296c201088f38fc11f90c0827728444ce8aa31bca2a9a089c113118e10fc089813a82db17d42b7413b9f421f340b64113827631042c3852d06d60b5c82587030c82044c71491c30b8651ec2d1827904e62854043822d06ba056c3b694f8822731041b5852d05ae190409d8703002a09bc4878113010e290c54e411384de310409d801506d614b416b8641121e111c98d85bf18820dac33886b902761c0c29685870b6a0054089810b04de09e4a60868f04e629bc36f82632571313e2c386b30d7219c46c1413b86d60054620852d04de0b5c09d86410d661ae4484890e988314b4170836a986f18d48da4c0f844a09ca5eec5870b851a3e347853113f2315c11b8fe09637243c557c5d7153b176c273496792ce4cd2450cd11278d1a3e54e8a7b267e2a62333d031092a408a296c66721ba1a3c3338fa10f9a14b2333c26f06d6199c7148de102761c0c450859ba3ba166c08689108b37021c01f80230b3604ac47848a18cce04ec8258e091142161c8e18a1583ee39ea450c6670276228470494330e06044c50a817f23521c7c7f985e7091e2a7250ac36b0cce04ec38189ff807e519209dc585238610fc09d823f2b6d199e1b586670e061104488d0c7250d228621c87039b7e370c6ee46678b0a17842da8113021609bc1b586672796515c9f284e7080210fc35182a31ad63f9c7bc8fdb0882381424a881110d6198437c8393142e481c4c54667802a16142fa9296888b069413541138226231c2228113087e33bc11f90dc888b044c463836b0226199c7d0870305a61f340b6844512191f3612d82728e0710fc0898fa106d60b640b685d306aa096c4508017051607aa333d0dd0cce1a3e120868e8ccf1b1c338936b279614b621f816d9efa08146b5411382da044c3818241189d10ae07482a0822705b408584cd09a2044c8d9904a86f7431c116411382da044c007803f1b7636fc675947a822705b42df837b021613341b584412196044c333953128f631e42f38c7486f705b41b58335a86a1dac338956e82db0dac2c2816d06f60cd433882e086f716142da810b099a09bc1b582a306f62444910945727964f9427384010856039429682a10ea61dbc3e690eb27ee35f49ce8b071fb51f3626684c718f231d499f8c408a5b4eec1b492d308ee068c9ce950d1fb631e41c98a0e88571334268843f1fce4bcc7bc857f102221ac98a8ee886f71614137836b286a3fe434880150bea2f72085c36b021614b42158a151ba227fc5568aaf0b760c8453083eb14e20dec3e682011d8127fe19b813d063e329c60983eb186e27fc65585e704063b0250ac52d0856231e347824121b910ae296810b06d610ac6e888c70e0a2ab455783210d5616ec5308b3507d629c49be837baabe43741bd8a148e0b04f409b8704918f2c6c5568aaf06421aac2dd8a61166a0b4c4634b3584023b0a58dc337063e304c1f58c3713fe32ac1be90dc93ff557ca4e90dc885710ac556810b155e16ec2968fa121ba08cc11f8fe319ee3bda489c06f037a55b2463d0f711e110ae296826f06d6231c2c5842b066a3e8433681628857231c296810b26fa0dac1698fa108562436478840921ee42ca463c36b05c214b47d088c7086e102448694f1087e467a486d4a508124764a78843f078e4bcc7be8fe7094623a640886a71669231e2968fa1021609bc1b5842b11e2102499981ef095e4a0436d88e9086510ae02188f1266610ac86591ab250117461908a608a5b042c29685d124d91f3655685e715611746085852d0b0e170c2d285a3009e09bc47893130db623a43a8452d8f9a042c4638aad155e14b42008ab10bce24342e88a96921b1aac1008ec491d31db413c48c78f9a042c296840111e246a447485e7118e0cdc09e8c851d8a125475a48e9990e133c65548c7a8f640bc823825b04663f9245cccab0992326a296c7cd021638a41b582e105b203942968dd12abe4e84863939d045a1d3a296c36b02161f3417082d901ca23c4027852d1a220a849d0827890fb47ac25d452d86d60b84296803f0e9e3774a788fca8a5b0dac17082d901ca1c7c296836b05b223c41f790eb0542475446393a104e11f36085804f0fda45fc2d185a5084a23c48db9313034615a2134c7090e1e2d24478416d887e1fb46b5916500de27da09dd103263e35aa085c36b02161b1c134867102da2ac455685e70d1e11045588a97040604ea347d04f040a3a72134c43704d105b61b5810b0d8e19c40b6868f0d2642643644335a7960cd411a843f19dd1c161018e5a82db042c0b6826988123e8413c950b216505b60b6843704d21c0e68492ec84d3042c7d0836b00864374220839321962c2c9998ee082db0dac08586c70ce232a464384c3193625243b78c550662258c40287fb02da31b4134840907be13a4501426992921dbc1ee8fa108824cccaca90cb240505b664384c3193625243b78c55066232a44b18803110225243b78c551952)) (q (ReplayFast.packedGroup 6 0x36fe51d880d21da2982500c4cf099a56845004d57891e1244677ceb703ee3efa4f9c26d075e0e9c0a085e10546092412682310c02362c6ab85b522fe168c2d288f1097612d408e8a7d05be03cc8d4861f10fe21ec3d087e72282568467784d113e5362e0f68d4903d616ac2d78acd0abe35d400780192899338e1678a7d09092dbe6ec93f6956f06248c580dc9113404473544fb8bf217fc300826d07760ee439d8249049a08c427d83471112470c57f488995fe19768c1840889f70e9c00a85e1061e0cf446b8d8b0b6a19745b785b51b7e061c0a990ab214e13eca86944919c513ee4448ab709f536fe08a922296df2e7c5ea8b6f17ae435c4e6465d802a362c8c883a70bc219746e192831a120454a24818702a642ac853888923122adea1594b48cbb00546c585b502822adc00a8d8b2506342408a918b030e054c855845f07f652d222fcc790cba117a55bcdc71b7e062455b8ddd161a26bc9038b0a9bbb391c0fb8ed89bb34eec88c4d099a1256ba6e8cab71cd52b360f68d49159a15326e3d3bb25612ade0c48ab700de391c4174dc394fa12146dfc11523164a9a6ddc2051d1936be907861e9ad741940fc8fa89aaf49147dc909129163b5c2ad86f902d61eec68cc7f707392fbe19f8294975349147834aed963e0de45764b7596ea27545f78beb21ae2ea20a1c02f056a3f5480381432655342616382ad203533de5f58ad906fe2eca3a5c73f0e8e1d2c5a44b0f9dce0a7239dc2950e760ff4688833d11e11f2e19c82948e770a541d383b90f9600ec39d91a1127a468c17281a32982005468c88f08f9709b498583bb080e2c3c151833f0f9529f653e93348f9709b41d3824d046218042ff843b03121f2c82b92228f971f2c9228d34961f33dc1a347cb961e2c345718ac90f9626ba67bc26d07760e9c20380150c0217fc2fc92ca99e723dc2b74c138b7641f2406cc13172a20346e34cef981232145c390ed1905339eac88af12505117e6048c73185a117c63d4ce398ea273c038920714a128661998a18966b2cd42f64489a11e47147bb84891ed92486585809913dd06b62ed835d035a223a43ecf1903fa3d0a282c6df0a09198e0e28920858735f464c856e8557198c16182ab1e79198e7b382a9201d04ee331887d02753326461871892bb022c4ae413b8cc604ea654c0132251329e3ee928698e303944214c57863e2b82627caf31886144c625402189361bd40104bf3830a10f40c045998b2e166252cca5906620c7c5f9452d86ba14b2624ce6d1c41008601083d8935b4fc4a1389ac9883339c7a58ce31eb12ffe9918dd908992cd687f83d4956f25444f74aa385620b2479d4a9d8e7e16ca533c1c50376262a010d0ff0041288670482411ce5287e5538ab1098a2ada50ad039040a3a424ffc2a1266a548a4fcc0ab014a23424a2ce9f05963942494cf9f14f60cdc624490d8c8611c2471c2c1054e3a3243ec2210add1c8616c936705c11c16688887c8e0713b4374c4cb099e2942357c94514362a1c1b88a768b3700642cd46ab80de06f430580bb0eb247fa347ca6717fd14b62ed86e8871f12cc6794335866a39021b5c1f51cd10cd61028ef681d709e41b580eb066a1dbc1c786c8876b491481c436b88020cd407585bf076a0fec29683fb0b7e03ac00a826f06d61f04a5a868f035624e4557872304e51a3e349919b0d8a1dbc8ab43b5866a0ed41fd85bf01d614b645087c0876b03ac1b590e30546491219ac0eb25c50c068dc8a2d0642287a114c7510add089e2c491c282af1a74185413ba4c215ba089c25b041a09c41f5822923be089a085c1e5060103ae07588f1076a055c19a8113021609bc1b58fa10e0a4ccc09d90f70d3e34449a493f721ba1a3c0a0852d09962adc1be8a748d1f46d419991b08277227410690b30812163c99b8703266a0b5a075c33514420cd408983b50e0a3e840ab836b0cd619c4085820d216604ec3499333296a4c4c07588d905ad04ee92c94c10275110625a95a7096d0ed60ab83350226042c1b582d321ba0ed487b88f10ce2542c0d4914306620e2425f8aa6876b0cd40ab8fa106d60b4c08983b5121a2274478858f00864ccc865955f266d0ed61b583351f4242cc089820d0812110421b83b482af0dac0ab82e08a5b07bc89c4157866a3e843478015066a1b1c089836b21ba0b6414586ab0d5e23c4688933306520194a7881ef27ee09840ab803f0a59055ea1f815703921c82357d1b1066246d2355c6ab0d5e2cd2347c3350d1e3e82386c4b911e11a3e1b5868f05c11c0e1de819b23191a3e85983350812044c19a820d06d60b64363889d008623c4a32933307c24cd439a92d2841b096c106459b802e057c51143b592220ed219ac1130d1e0cd42cd8587238651ec12091028b370cd46f08e290d1e044c137836b0e1a1c0ca3d82e10b3639ec0fd8e6c8e071c343478703022523261908a62918f1a74183470d86d61a3c19a870d0b4e38a4418892905c20b6401f80e5119209e413988c707c207240b9909f0e4207c2463c36b066a1a3c4ff870d9c521d3c675825b21790cd6137836b002a28542c3866b066a09cc4658b1b118d0cd61b58a150cd6161c3478335002a1c3413785a70ade2abc139826309ce1b7c220811302160dac488853105ae4fdc99988e313f23ff41008ea8942b0dac386844113ff) (q (ReplayFast.packedGroup 6 0x25863a584b891eb09b41a0417ba88e11f424a81f71f8d05d60bd8175036123b69908b6f21d5226e16282c71ee1225e008896091133a140fb8f92900739a40fc8eb280a310ec02847e393c226bc1b889dc8daf07dc73c46ad9d7207dc7e1468b8b024ce40ed468985be29f484a46598ea245fa324d007056a417a2fec64925a515060d8835f1e4113ee45e830c89f31b6caa442ef82ca3c3a0acc15903b50846833900b0d12416a0acd38d1ed5050ea2486ac812b325482d4091859e0452028c249049a13ec02880950122050c5b78211031242ac07980e505de056416683411f5643ac7fa42cda1e232ba0acc27b061e31146418bd5190e05641d888010f421f8c1668c852a1a31cc54b812109f10bbe12681890646039412482ef06950846124809502862dbc048805109f61cec30f860104220d0487585fc842308445858341022a2a5c17a80f921d1147e5ed850b17a5050e124868b265a093485581610122025402884fb0e76005411885e1061e0d041a58695061a1b5c28f86590a821bfc85485ff1006142c44b814303522224621489798ea31f4444cd110b620b0a0a1d4710e52050c3ab48039896322ca38860b18c51bfea568c4b06da30c232cc2311776292c5d68bdb06e6273403791088a3f31146418a9717aa0eac6438c2d076242a436887fd0dfe1fac32c851f18f60ad488e451f82c2136c28f89ef10a201bc4088dff1d411b5e948889b085d1a2e048809500a2187c08a92828c3f2f5456985190c022f6a2dcc5090a2a2f92048c051012a13ec124809116de5122177c76b2522274c3a0884281230244124860105de4cb41d58515091e12442668ffb202a0d3c53b440d899a295a1d5c88928320e141b68c3885df04549418d8a812b014427d873b002a0924126830f081a025413d82cf008a062430085ff0bf20eac19d88d714fa0bbc2dc85fd941e146463c45b9802a54348cc81a303562802177c189188a320c54b8b0b1812258c723880103ee0bba1d5c34905ea2bfa04ac40d00a213ec39d8249049a178418782df0c020eac853810d021e4cb404a833b0b7231e40d48c750bfa150489194711006181444082770c3e09ac2da8647a3b243f22fec75d152e31cc6048c2d12c614e434588010ffa1f9c8a0930725f2448430281dd14aa2e1a2dcc24d215613ec34984bb21661a4c12690ab097609241fd959114aa09da1d5c2df01e61cec12485e1061e25942ff85f907560cec2fe8a0f18f214642dc45fd802a0c3c87e85b90bfa16d43238b070dae235c48785bf19f91b5e7d58c4f162e36bc90546479b0e0d8c0d1950c8bfb4904a278365160d16e65da8c4519062a5c6049443023e20043d084f9ab4227ba1d5c01506921dc41d58dc711e204b447a440d80a21034167848f1449103602884fb04920b7c300840d021a043c2dc833b0bfa014439d8d5700a213ec39d93112892123c24884f91d6e1afc10290868bfb092427d8051081a0934855873b296a42cc6ab45b9849a092427d8051081a0256853801506921dc404a88f089f335741318276812b0eac875869f1a224c8403281ef0046239c27c8094881b024458a8b190a2e4eec2668a1a8123123c248905e80a3191c27d873b04920c3c028834106961a540488d0916de0bdc17a84b90c0249e40d4838518f105662dc8c4481232eec31a8bd480a3191c27d873b0492093411882a311da02440c482cf265a1804028889702b2131c19d840d035231e41b98c28881b42aca5a90b307f639aa0acc30f186d0246118873b0c8e0a8c47684fb0492093420682cf008a17f45838d8705160d2452280152a1a4ccca818693233206ac7358159012216142d28d2a8bfb005418785fd0bee316468a8dbf1b8e4a4419d88d70dae27fc31a81a89b8f0d246e1d0eb11e136fe167939b08ea29f409694631b2239aa62cc6dd05164a441a4440d849210345838d8706ca0d8c39f81a30972291668e8c790716283a476c4a920b110362fb85fd061e09245da82df01e6103400a88ed1b8e4a4492088d71186169425a86351a3910366228c831616510c3b38805081a1e9c61693bb225e31ec643838b2afd191e12486ad1b0e36fc27d86010c8e2dbc6848889099a24d65228a5706e6291a444cc59177d191e1268dc303120b3c30086ad09f61cec49a833b111209340c480e7232e11cc32384252451222685594b521660fec4444935849a42ac00a83490ee20eac47888f5a36e24d447a93209b8709243568d871b7e13ec6e18601099a1aba6e3c2df01ce23b43b592910db6251a476d0c7069223b44784dc384921ab46c38dbf09f618049754d87a7764fdc6c346ad8d5a420c23e908c9b7f41cc24a905891db092489788ec9b17362c28b85150c022b7a6c5cad90a3618045f54d8786ca0d8c32392de99c716ec8954b1f82a613fa58ad2eb277650dc222cb1f0a1e2c52148c01505220d8c465844491eb098c32188f491db4c8409680150bfa17dc34e83ab04ee072c0f2826111da110c0d88cfd02bd2b369af8acc9403109404a49f392ca07aa43fc26b04ed084610891cb27664eec6c38c4a89f71cec124830f07720eec27d8339067e27cc67182df01e627cc13683a7049a17843008d8b111216d4027917f0b46169447891a924fa12ec30f893f023a21fc442887b0f421f9c42e91411aae28046df8a6722bd) (ReplayFast.packedGroup 6 0x1b1c2df871b2aea069a326c04311f6193408b41a7822a16fc2da85e1002a10041fd8425114248a44fd850f0286069c5eb8bc7139a0714a36473b99fa0ae46ce471b9a564b4c2c28bf08e1b1c347b0471395ea0ddc60d470d8566402234dc6af160e13349754681a1561c321d5c3ab099a2892287cb8f0b722fac2878be088af24242c5861108ad121608a84848c3b2e6c5f145f78bee1c4c66041a793a229440de8beb177e2ecc1d586808343069c0d045fb8eb2253a125c2330495067e00a819e8ad70cec467426780ba099a293c69b13cd11be1d3913883a307445e144458eca494a220c55708dd06860cd81a0856f0adc3ec438f8746486a125c2ad0c3906b64178b190889053e21b843f0876042c13c85fb0ba6477439d844104960ee4137814f035a468c16790c70886149c2b594fb0fda251c0a194671cd62c54a2741ad8876042c13c8441077217ec0a7827304be174c8ee824b06720eec13785e105be36c40d6848d0252196438d835b03620e3c0a18d9b0a024b8c8d49395163a31fc26885bb1616321c1c9906e8bf710fc085873b16be09e413785fb23464b8c7c685850b86013c3f693b10b46169489c927c8bf7042c5af844104f2092c19c83bb0876005416f868914fa050497188f1235230a458e85fb02121c6c4f388c2963b1fb49ca8b1d09a216ec5858c5d13de321c59181b5129d1cee220810b04f2092c19c83bb04de4524859873b130e102469e94a5234243e4acd4b5f8882042c13c824b077209cc21d8015296610fcaa58189215624fc70289470e7629543a3870c8e7745248ec424b821609e422083b9077609cc13783470496174c8ee825b04be23c4a9a8dbd10864c82125c24b022a11041a3873b11db23b4478473b868e0bd49418702849711041a3810b04f20ee421d80150e76174c8ee8e4d015a029c6d9824a8e7711041a3810b04f20ee41dd827304de10ec00a8b5f087e1cea5c7c51f17a91cee0c490a72156110c92d873b24422ada5afc3b90776098417e82fb04c606c40a6873b244235d20a7d269030e053c293473b8bf61cec38d916b1185144e5b38b5f0a262b0a220c10b01d609e4137843b08820b848df803b00e6015c4bb91a32abe0f8493492210e6e355a220c10b1cb21c0a085c9b3086e2e3c16c82490bfe17e4300810b04da30e4478844107fa0fec6c54c3988ea0ca453e410b85b2178400a82770ee2042c547c89d151d042e0858e3e971f10dc126843b0bc2014461c81151cd209b49348b8f0e0539a65428a8e987308c44708be309da488c61c4e5981d60b945f14b8f9bd64b3a547d1a9171e182c6308933151e132c5464e4d831249a444b852698c32a2462e84d118c127ee4fd8557232d34ae69592d29c8f02c49ce4e3f851e1a7418588cb2b6938f66ec816b02d23b225d3c07b26562e9c10a4e21871a0e445ac4947a34a48843b689468e770e9c39d856b0eda210a704cb2f15a60e4c5ed4e0591ce061a573c38d06de0dd45734ddd9952426a6eccf492056059c778410b84c6042a6e3c0e522aa17f414c4dbf847e3f6a6d4c5d326e6493a246c1ad086512262448205091930e656989cd14962f5c5e381b71871299e0e08a6697570a7414d80ed23192cae1b78bab21722caa614cee31dfd1c0e3818c2914951a662af8699272d3676160907297c732ac8fe8be28e971cdc3a54d8ba27e10226abc30b0e41345610c80dc9a1312a48114cfda14640aa655c2bf05720b047b342ab8556500a0aac29d02aa0a6a4f3c3ed096926ce21b80509357279c4d589df06e226ca5ded14723ae09aa400c767076e52fc400819525492ebe305860d14692c560b5882e8eef2ebc3bb8bbc93f74f140a98b1484cf099c0f5495192a227ea64acfa9094a3eb25adc0e716b532169cf855f2745313e63a8c4f03511936072864c98b33d6c165905e97230ea414c4b8fa352313c8da459b8b3644d2262cd9d171e131451f4b8f9b3a2e3c5c84067a14e42ac03343678dca0d9a627c42d28e105d608788bb02e9067e469819e987301bcab64c378e524822591c16702d63d8a30fcd8b0c3d27ee4fd89ee95db2bb41bb94209407182c4f449fb9406143c4fd4b1d96462c7428b851b195530a66d484ec984711c484a44c5898a134451c4c19a74a41b2052c0a50156008a071c03f213620ac0718362978b0bd49414b17977630641bb8af2962b465c9e2855f15550a5e51182fb052d1eae0378a3a890b1eac3078d870909067e0d2819f0301150617b82f90a821ccc0d84a7794ee0b1c57fcec303ee3f3a53bc2c7148b08140fc8e70842308448354a25aa520db41c28a76943707e4726460f9436497c3078c229437183c5e2925e940307ac8c891d893031834433420f841e3f4a4b4d3190cc1258e7d381f71d411cee39c89808acf474c88c412981d2223a084c73712d10146084805112c61ad435d86bd0b161cec30086112a824e1c9388641052210246d5812906810a461d3826d258104a69fa830d02520f1a084c96306760cfc02886710cd60b5416882a30d7a162c39d801504920934118830f081242cc13b825111960a44135843b214e10940848567289d258e02889630c020cba4b1c0510b16258c02882d50546162c124824d0462180499b8677087610948ba818904ee09442b0810892c70e9c1dd826d0c0238d47c385f90c2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c8d483df0ece0edc40287fb079225cc2278c6092e7123c50a46c3954650147ac43f18d860fc4aaf8982920727e4855830a8d870fc4aaf8a850ac600543b586950d8619bc481870b118625cc0f28ae692e71a544fc90ab12e5240e3b589da87e314bc1f8473d802a240c55c43f191c202c4300852f0e3e19d4336810d021e180412793f324ba557c2b1801504ee086c12d821d004615bc1f885b2885b180405895112946010c058852f1262163ca1283f5259210b4127873d24ba158c00a86712a724a8429e8ba904b6563a216d0ab24ba12ec47843b7885a0eda5fcc24710fd2f8639b956e8ac702c42b148db802a236a5e1c34b26060d222b1c5630b0e528a2b1c4070c024c441278be12a222f0caaf827704ba086ca5193b10b8638a400a89fd0452043c08690ab0ac52f0e9888bc329452f863009511049e2f84aaf826d29821af444b8c2b27421b641174be1a622093c00a8277043a097c46b85bf0a7908a6388870b0f6608a25e1c9fd05aa0624388870b1b411ac63b186b097834c4c611489b9136316214bc2971a912ea60c4824f112e08ba5cdca5504e5213e42783d697234cac90693828b1b16340a18b90961f0ee45874a939f6a0ad47c84503897612dc39b873f0a06233237fca9304061bfa5c8c58b0b0a2e3e363814e96df1ce41f04b5f821e01122a0c541161d220e2ab855311052b0e2789188957f0cf41944a05940a2b0c2668abe917f22fc1b0808f0bae42d259ec78118b52cae19e8294963b19042b748db91b630aa10bc5c9042d2c662b08a0e962b491481b4b079e1a1bdc77e4af58ed625042fa91c695e342bc81b847d20852b9e3f48276957b1bec2f84aa58802050a064c05501912a8617e81ec953b46f4a068a9e8457176c1154a8fa5c610bc3e04a7f85ea2c3a3ecc2f7114206c2217c693085d1cee2b494a515550dbe1b7873b0fb22caa296c6450a5a10ca538c1651e1527ee36395390cfd279e99092fd07e51cce10182011d6517de38a85f688cf119c192831317f1023e04787330bb62a924d9c07d29a50b7623a82dc89173c947e2848b1f75195e1c18b2e8ca7194c32b8b369357160c8a6497f839a0194011494fa7764e842984947869a1bca476c08f01d20d6c66d48cf84c634e2450c08f06b6349c79044bd8e9612f23a2c64117551cf639e874490df0ab41638e8c905f36a49e547ed83ea3eea3eccb3d06ee2af23aac73f0e6a325a39dcae716551bfe37f8a928e372f0431a8be68497172412546ff83ea3f22289d2e50a251bb630c86ec874f10b41d34285885a1bfc0de89e2836b06d41424719a2360be4a7d46ff885a0e9c5404699846e3fa2340d4770f5208eca2746498e322a7466441279a22049a242d3a70c910e9e0e28d0c82db2e44578414382da00540a186b70d7e0e9c46d86bf0d7a25ba1d3c585021609bc6c14143828612140b6810b04f21ad435d858b002a0e9c48492b304e519364848cf2890b042c0b6814304f21ad435d858b074e360a0a1c16d02861dac920896e8287042c13c816d2482042c21d8425087e5294910864d261a0cf43b789870d821a4c8f184710286050434091a107fa0b9414e8ce70312143c70484848d030f1c0078019022e3742326c16d0216187e19f827882db05b4134c10b04f105b630f814f0216162c139801502da0d1c2fa8d4504be098c476416d8c3e053c085858b04e60e9c00a866d119609a400a816c84d3162c00a855d04d1187e085937d029d17fe29a85390a7631920adc3cd11ae056a0f9c54d03e517e6335890e8a4f30cc2618a7089af0d8c9cc8a7e811708bc8c7808b20c11216804906920c625fc7d7410b9366042a1d6ce53059b08147b141a78d5e01bc4d5419fa7ae3eba085c10b0c02067c0a78e3522fd067e2fc810b0b0a069c00a85bf11ae24e4550810b0802042c00a85850bf2235c0d385bf1272243c16c828f273616d42f083fb08761b1425a81430eaa469c68e842d076e36bc63a410b886e17e4300810b0b16069c126819f1c6a19dc99b84d70c760b5c166826d0d3207b421d8fa10d02468a166c277075a162c26b85e1002a1dc47c38263118e2a3a0cfc5f90216162c00a88d7033e1dbc364419f8492069c126810b0bf2005449c8277033e0b5c1668484890f4d3ca41448585ae29f415182310876149c0c48561234e283c5d48dd8833f00542c5866b11960b4c242848704d6067c8d18fa0890f46fc323448583ca55ea22bc1a5257d042e363810a879321bc10082031d790b362ff85f91c7e0a3c97341a7834e1804197810a834f069c13683a70bfe17e430080150ede235c22b86c4834f18040d3832f029d069e12486010bf217fc0d3824d087609dc1d693870c7a19048ba82cd09ce098cabd898307920624307941d0c3e40aa1e4d38704ee18f41d684e704c6181400a811521560f249c386412af6260c2f08c4e859b09240d38601270e45d432086112a8217e42ff824d087609dca9682cd0312183c21b8485283a158494d44858462187c2439081040640aa166c1152156429c682826b086e261a0d3c0150bf21b1c48785ff11ae09dc300824d049208c421d81a717c6062430f8401244612145dd924917a9069e21d86c70b7e55d400a811505ca1c6c32681a721421cec5b780e5059a2544a248fab0dfe4a6cad441a79b2e0454853826b002a) (ReplayFast.packedGroup 6 0x3443ca891a944b2d2c2f38c6292e70cfc13b45eb848e4772016c02d07aa20543ce84a70016040a2c4c5eb0b123e022f5c9731f0617ac7b88aa51da2090c9228205040607e472f8f591e5228945e2930a944b17ac7b88a2512e63e0c2bd8aa51da20f5440590d319192a965528589880e162472f4aa59f02081472f81f91aa63ca2512c5eb006e3dc22c4c1f704023ca42c48f5893b7205c29884db29a525ce5128e5f040a3e044b98aa51eb125ce51282011cbd17ae20085ea8f03137448c45eb8bd6100c72f45eb840a3e022c4c7810b4e48b40f6801705ea00f42f58f8306aa16246648f388bd7169c0f682f5007a48b400b8f670b122b542f5834f0aaa08bc79c47818b120d346aa825b04c63ce45f48cc9007916266aa85891f061e044b945898b4e17844ed922d03da005c17a85eb15aa15542c4822f1ee23ce411b84071cbe330494181ae95ab169c0f68ad50b8517ae2d381ed05ea2ca43a08aef0b8617ac13b4b298bc22d842038e5f0b4e07b417a8d55165216247b88caf102a1efc7b38241282206ba4edc5e1080e397c6aa825104b6098c4ed8f390b9200a45b082370426434c3db81db05462ca444192829653169c0e685c30dca14fa4edc25b1e72098c1288d5517d200f4594825b1e723b4413185a704a2007c6aa8f6719b6276c6fb8f8299b7096c669c10b049d2ca62038e5f00523d9c16f928304662ca41268f8316c217240ed915904252fa617a93b7215a00645f4888e99930d3c7b34cc196c208147c087bd10261004657c8911ee1321629f80ea944b32bc2038f81079e28947c1814304063d62512ca25080e3e041018f59080e3e048d08f671982003c01c8ed1183607e4922803d1e520a8c6424cc1880e3e04039805903f23ca2657c4031ee125ce2c285a712e64522646c25b04a2369c79c4a2584823d9a49aca2512692e6e0c48a0492eb40ac81490231ffe25d48134b158b921bec70e48c7a38638a4463492da4ba4fcc29e4305a34609be01d8073060a09bc4bb8b9a860b0c14085824f02f205cc1dad31112590c1601d82470806254c85591bf127a330458a83b512620c1258ac24724d209b411743b5848e09242018953080e46fc1fe90ab076e08c401d844926120ed465784b722fa23c21dacbb724e652d4151889d162a0ed48d485bb1f0a3ec4483848f0df63232660c247049217742244b9b807624f48d091bf12a61ce413c9269198208b239cc27907c21ce45cd4cc18aca1554aaf87e90ced254e98893de8fff254c3ff8b66992f14ac0c440498062012263fc49d22dd2af62bd8abc98cb049c23a4c6193de49244f04c5b82a2371c1b14c5984063e12627c25f293530e674f82b51d011b5e36b8f8894e329c47b74c2383f230822a0c6450a813086610824304823b52610cfb3047e3b7260dc23f055a491259ec02f046a4d721d1d52d22cd0e7e1d1839f167129d653a8331066e308253aca75066629a2551ccd312b92a8639f87370a9a2a820b6c73705f205b24fcc76f067a56023e2d17d2a5a4ae23bcd10f0f7a1e1c3db8817005e171c03e8417243a028426d877884470074008822314a91e163e5919c807b00f47cc81f703f22a8c7464227a50612a201ec03d0f8a042c81082271d1a1e144fc8eee807b1f1401e810b2042089c746900f0052096c7ec85c90afa08c4128880b102a203c86987bf10e6084c0ed837911f9089e1138aa3880e407a3e2c227203e1f142038e8c8f8b1f14113901f1b3200f413181cd0b4e276c81087851dde096c7ec823704a22a8c3e3888b084e4062551c7851dde204c4fcd57913f1276e2c28b3d22fd1f163e289db1d191f16113901f007a096c7ec87c52142408411b840515451f16113901f2402169c8bf8279129a17aa3c2c227203e00f412d8fd904a2224c15187c4844f36ec01e825b1fb209441138d530f0a3bba113d0210b3a089a3c2c02f0f092b9e3e18da68f0b15dc6d387c710260f542019014844f080c802403d8f0a089c80f82051d1a016411890f900e64a0c01e8aa3a48a40523c2cc1b18462a8c777802f044e407c2bb8ae71d1a4c2c138878512b642dc8028c390b3a3f64807928320421fd41f887b898732b9c7468059185324f49d4478595461e147774c2385be306e57391bf1d192ea61ab928d113d2b9e1138205203d2a8e113901f1aa636ea4fcc4392029089e2d381ed044e27e4138833905b127e611389f91dde48b400c8e4705bd089e4fc8eef1546408491680610b4e07b457382271c5240544188fd9046e09cc5d480b102312ea67a39283092e12a2573cd9315ab0cf413b4aa38b4e07b4126917f129a17ac13849f9a4623a343e2922d00c2169c0f689f9204245fc19d8d9293f30a8c9188e8d0b4e443c3de881313b62b541138e1120291f163e289f913b7080480247c593b640843e287c7102634c4200901493f3276c04b89f9149b093c13949f993b640841218277245a01742d381ed154217cc6cc833d07720eec526808f281e089c80a874902324a0c92247c584a2096c3e249db8b4e36648bf8585040240143c08973839a042c139826318b51f166d38fd88f0b08fc807459d8806050a227c11900aa003c0d081790b390fc603d87c50f0a21cc8c280a106fe4e0a1e4d30908910ede05883f12abe180421685630a5e4974855953911e246d422484bb0816)) (q (ReplayFast.packedGroup 6 0x76a3ccc1c30f31248e5c3892316f637445648b7f1712270428385190a1a2e345c286db283609ca4e0c9c101762e1c51b806f11fd37465c3892316f6382413981c91ba21dbc8bb88dd1be538264e08a37037a2e1c704854310b61e44037912716fd38263b28b8892472e1c5bf87691382248c51b4e05887210226f9cb8d0a162e126e8c937170d330619292d48bbf2a5ca7f8b0a8b67179c904454da4ba16cc66041f38a9a07cc2b788cb0bbd0d5e88e8357028a2c2262cca05037206dc4db47619ba21d823f6cf8518b21fb26ecc1f504063f326e8c1f504063b6a6ddd01303f23e4a6d9c7592431339e9888ce699834c446604d39a62234e2215d3110855128698884a09b634c447c74aa3a6222a8a1d1d311074524b6988892c917f4c4445f495da6222572561d311158508a69888228852f4c4414b4503a622140a3e2d3110f891f6698887d88a834c442a04dafa6223982476d31111d9228698888a09b534c4473f452da62214b2467d311119d1936988864c9b434c448ad448da6221232045d3110115196698886588b374c442cd4175a62205d25f4d31117d104a69888128921b4c44486417da62205f2652d31119492cd69888b349abb4c446ae4aafa6222aba074d31101d11d5698887549b3b4c449504d99a6224d622ecd3110bb1365698892b896934c445a44d93a6223e1a6c1d3111b610f4e98883d29a7b4c4469e4cd7a622335a6a4d3111a91288e9888a2282c74c440b1400da622003249dd311127523e698888f891ef4c4447b4909a6222422466d3111199231698888c4911f4c444474843a622210a3eed3110fb9190e98886428f674c443d94751a6221d42077d31101dd14fe988853e8a7b4c4429e44e7a622139a228d31108a1110e988844288674c4421941b1a62206c268ac2fd04b6023a642c26329292c6e9888173223e05e400646a9a622073c58d41ad835a37cca1b86a9190131c698893e70c852f6615f8f6c97570ddc1134b51a62225741174afb975644ba4bbd31105362bec36e80190866232c5ec46138c2649ba47ac68f06fe2962157c2af05621622419d311190920be12f882e8e3320cc54d93110d7e0b3c29f8c710dba4c4416780e502da0c8c63887190a5920ce98882cf01ca05b44b6883312ee2d4447a804f1c5203741ae949b08652d46167896d106625dc1dd804f1a2a09da4bbd3110fb238a48ee496d87720d2a47ad3110432097c6384833809e19ea3f9c0f9044d0a4e33686750add004e009829320fd19e698892c68ca3220c4194645892a125c2c4402d82ce00b22a9c24521910e6e162803307350eb612493ca859b0ab43f94227844e3d8c02884011eb5089e2da83ad00a2100c7ad4051844e394c322805900a23d941668243046e3b2c0698f2e859b0b347b182271ca6191401b805900a23d942bd8d830aba0f54922880b102a203c10188170f1221cc7a4855304b624f4069822f26163b2c17a94fb255a19449848f5e8ca3171c4bb8dfb16a201f430d8417050649922a9c2cd1ec623d47ae8d8304063d240288f650af600dc1ea880b21a64914151855f0aa6165c1138e530c8a0efc79785c91c3a1bac66286510b1219e46a98f2f044e394c322805900a23d94765824f1b4e09444b64d83859a3d8c47a8f5d0b2e089c7298645245e094412d8f2f00a23d942e48037059a3d8c1138e530c8a01642bd83bf07aa4914405820321a633147a4821327460a0479e4a7f8af64da444548f5844e0ff472946459e3a0b340fc8f62859b089c2038e52844f01a41d6931100d20f3c0288f65059a360c47a827304f23cbc1dc83bb046e43a42d3805d04c644c4a938227095219141518a7e9b070b3403480ea91eb0b34034827304b643a22cec43d049d0b36034820121d23d242d38231079e44c4a93822709520bd415188f503d9089e1e79527044d01461668e5300a23d8c101859d1e910b361668051880e10dc6ba80511e9208047294d75880e355e21b814301d53556131922c8717295c1c58a0693030e944c044d7802a091c05784d69a8b36544bf47118e161c442a647df8fbe3c6a2b3c1270acd2a9612082331e6d25b655281ea8d331a644b64d279a4e3d94767816b1ef534e614a83b9127534ae12285c700fa43249068d6c9a4f349c0b481651e21349e781816720e10bbe177816902ce3c02177c2ef20dd34760b28f110dee3c4a686c12127c1167e2cf90949a0b07240c047178dee15e438b4cfd80b601ca11ccf5b04723cc2679c6f70af217249c1887121a61f5c679434f869e22d2679c62f270902f61e080bc99cf0bec6a4469984821a62666c60d16d9332697487ce9183183412c445d8ebe230213fc27f08b933062b788c312121c72657c86b1161329e17a80ca849715f41254c4f8dee1982220c56508810c8e1918ccc9537175c627444fa622113a4bbc57b22191d0e9888976834306940d043a7a6221d0a0b6c74702d9017602e8a9a850b0e9c14241b5837606d2646c03f0166257e0bc931112bd2fa61518ce6888b07142224b358b0e47b2480c90123212aee2bd8b348277005409d43a987523faa2dcc709157515b61d79180888315b42204367802a0d9a28fc5b90a3d2f169888ca6923b005448e48dd8a5623725b0c3cd29712ca619d832895df440ca404ad59c7a376477a81651ea52a9619e82708f2b) (q (ReplayFast.packedGroup 6 0x63c3938535126605bc3d388a50e0231b2499c53b0a6a309442785350a5214ec1bf8c6c904348e4015864f0e56064c0c787270a7214d46398c33127220842958932927348e429a8539186600ac327872b0326063c39393ad163e326c499cb7b162517fe29d8c668a03431406f441d85a653ea1f6c53b0a6a108c20e85ff07da14dc633841b12b23174235802b151a24cc49c83cd179604546368501127e30fa280c02b0c9e1cac24793cc883b14d429d853718ce108c20d841d12b231742ff846b079e00ac280863f151a24cc349890f26ee00ec20449338a7624ca280c5370a6a12d4a8184b70e7e068c2808c7b1942133c5544b7b86fe4d52427c53b0a6e14d4633446b804a11ac4278b7b0a7614dc29a8c9718cd2dee69d853b0a6a2c0c0b28db4909f11ac21a8189004a10d442788e902ce05946e048e98a7614d4581484f909e10846a194d9104a20645c2885f87ea34fa427c84f080632fa427c4350842100c6728493171120e611f82c50fe911ae012846b103b0fd41fe8cd5040a2072235c46b0b9f374c20084031bf2081466c446b88d6173a37ccb85107111ae23586f91073101c66a46f988d600ac10081f71b3e35346b145cf88d6173c6f181f9237e358a2e7cb8d08d710842008403032e206c41394d91c16081466e4197a68a2e146744025804a342c21b8d2308420fd42008d131a1e347c42f94dc804b11ac68780251a2e20e40cb8cf5005614dc29c853507f60ff468f8cbb1152202c408883510824e2c2698cff0d46370c86d4025832e33d4015802505aa340c23586f91a1d0096015819719ea20e429b85390a6a49cc08a802502c2160c1eb880b1022205c42088510b9e134c68d86a30a422136375832e9073065c67a802b091e11f468d8d17261e20e42958114907311ac687819719ea00ac16a8d030df3080c1fd8d1e88d7065c67a802b0df2206c4138839091e11f468d846b1a2d20e637c877510164e4237cc19719ea014c5c28cf9237e32ea2e7c19719ea00ac235c63f2726344ca6e843b1a45037e31c80df08d515fe2ba83d6832f065c68d85390a6a124c2e78d0b006a15fc68f857507ae148c4088d0f1082135409a83fd197515fe0cb8d1b0926101c1fd8cbb0afe343a2e7c1971a36124c2018cbb0afe0fd46874197832e10d46854197892e065a291cb871c0511fe2e784e6832f10d468580350846344c21d8c8f1a4500ae23f802b0df2065c21a8d1a832f11fc37c852319ea065c691802b16f6127c42684211a25148e37c847f0a46345c0cb8d2300562dec21a88391a35148e015847f032e1be46918b7b0a6e14d44278cbb086a108468d8d130dea537441494f710a20584291484f88fe1be40158401040a347a37cc439005515fe29c8535026a4c945c24491a5a237d2015c47f032e2dec248802b1a16379c2bf87b722b915fe40b84270a3b53746eb402b98ae31a44748491005633c40cb84270a3a389c6478e068a3b2dec2bf83d7102221440cb85370a6a213c28e86f91b9123a6634847f032e2dec6858de71a4a377a248cc6908fe065c5bd88e91a16379c6ef84911a4b21342138dd6892323a46348ddf09222dea474cb7b092a23a24afc05700aa257a474cd2518d2065c4748e27006e323c68348e9832e2dec6ac8ced006e23a42038e2e9ab32dec2bf94df10a220441e84d2596f631a423f8d1b093600dc6784d07884e381a427c57f109d33c65bd857f08fe065c6918d1b109f213ca6f4cc9805600d465f4c8fa9ba208c1ec4c6988fe065c21e84231a46344c2e394dd102e21c423f81971a462deca708d0690bf53ac41248218a6e14e429a8c9b0a52323a029c53b0a72014a23fcc69032e11fc6f38401080638bc1028cec88ff31a45bd853b0a7211fc40e88210802100c6fc8ce900960f9440d8827082a10847054821903a14ec29c8dd31bc6101c66a804b07ca20843df80270d9636d240ec3f507f6378a23fcc6916f611fc1fa83fd19aa53cc2488ddf084607fc6b1802729e2217a23fcb7b18d21a9c29d85390a6a11fc6e9881d09a620f440b8415084237b240ecb7b092210d46fa447f8d4e14e429a9345104220743df884109a6126423f84911992100c69d8ddf12a7254c8d14cc98b6a102488782050546338447d8cbe98d32dec24a94f298af12545bd419796f610dc62b857f0bc214ec29a84250876065ca748e070936317262bc43f0a7614e46858c57080e0fec66a8dd300960f9440d8827084a53646eb4c5796f6378c353853b0a6a050c3638c6a971b378c1028cd491d314e429a88e8971314dc29a8cdd29de33925c3d111268923a64748d5890bf35dc6eb8db5170e217a398c16b0091065e398853b031e065c393853513d2458c6344b87a1e6539a5bdcb7b1c6e10fc21b84251a4a37a4709858329d12dfe2bd83d496f72dec5bf8de9170e380499e8b84970f2dec10283fb1c652e1629d853929a92dfe5bf84011c652dfe1028b7b99e22dec2018de896f72dec692857d16fe38ac21194e91c252dfe5bd8d251b9e14dc29a86fb02d6148c42888111a612dee5bd84391bd12dee5bd84271c252dee29d85370b8e104440b880b1a612b2616f82e1067610aa357ccc9113d17de357856d18ad04262fb8671021247e21acc35904c614fa3a6c74d269611ca51bc247249a06024e0d5bf27de13a2080c0330202) (ReplayFast.packedGroup 6 0xf8c0be90db13a60c5c33a8555083a19044b682f70e9217ac2978ab682fb054436e89d3062e19d42aa841d07c62f0c1a3916912ae0bdc2f5817c868b00644474317883a190433e82d107c509be384870f04de10cc2c5860104e60fb431f86411ad21c24387826f0866162c300882f25921c5421f8189214e42ac20e86eb02c20fb4131866d24b6225c648831703920d1c8994317868a0c5c21b897515e242c2137c4370e2a10fc00a863b0e1205bc0c48d61083a162c2fa874b0d42050c1378408883b079400a87090ed610744a08432883b0794334866f07da18041394419801a16b2209c07108b50fb6128801f119507963b581e50a5e49d21f2c3b704f107960f283e3876e2e821d3c0b12a21079635e86b5002a19bc33883a707c61c2c46183e507da0a541a081e5082602c40c490ab0de60c32209c6bd0f821046a3b8241289d0fb636c81c929fa09b43e083ed25b61d3a1f6c7c1002a230c36c844d03ce02b44738073030a2314130868087cb1dac13b8273039245da1f1c76b262d0e9e35a876b225a0054334866f0ce20e9c1a083e30e824a4a1f1c76b0d6a00543708432874f4c4c09691e721d6232c9fb843311ca0c320ccc7090e1e1962000c0011301065e00086ec832700048b6416b8002436209ec00115b904ae0009284822f00043d640df80021ec206ac0010331020e000877e80bf000443440538002219a015c00110c9009697188db151d00162a092828007161c3d9856e80030094015800100060fec67440038006001424b813507c500960158003000a125c01a80250afe014c40a81350f7e10fc676800919a1014e0018005092e00d429c853527b215fa015c3fd000300040018005092e00949c888150f7e10fc6dc80091bf900160008025103a0012001c001000600ac42f8d3a8057000c012802b014e431a015c05300be0fd40158025007e432c06a8ddb05a6020a06ac025007e49cc4158ddb01073624280819280bf014c012803f0a7614d40bf8015163649cc1fa8ddb1bbe11ec62e40538002173a002c4391ba5000e0018005004a00fc02f805302f2432a02fc025002a039c01f80010106008ca79805f091e1242029c025007e014c0b990ca80a70094015863f232e005401f80010a6a06c409584b111764b441d38df529b635ec2478db904662d4a002c02529e610f40b540038002000c69f83fd0006000469f800507f6353a002c003197e33246a3847d032e001409e8d32800b00ac29b85391152202c41a846501be035469780cb05ea0fb2001c00500a6000c1f2813d000214e429a93911016204440b88351082214426986a3022e0fec6f84117800214ec29b853908ca118c00580d50a9e189c20c811707f6368a08bc025005614dc29a82d51b4a426c8f781610dd61484683405380060f9409e8117004a00ac29b85391c3636b423e82d52722202c41a805308c90f9608b800107ca10441fe8df88823101c1f2c117000233a41fd8cd8800700dc012819700060f8e29c853527b24e420cbc5390a6a11f426a85370a7220f4420883510224e042314117822e009401f802b032e0a8c16a83e3268e08c4137916087c7000467e8df0832f045c012803f089e01ca08bc025005614dc29c820519c211f49c8880b106a119406f80d5198e0b4c690405381aa3482002c02508fa000e247843d1c2d000600080050006065a002c001000a0f7c015853b0a72104c08b8e1b1a9e18fc8cb8d110822014c1f283e31ade011c2c981f08823000401281170826353c0028e1b08221dd4405939125a2123c711418f85aa545208bc1170821000e2088025031e10f421380028827104424b8523000200949c8880b0eea014c6a98d6e882300042358de308964d12000c46b0002064c4128819083900060128427087a063c00080038eea202c209881b104e14ec29b80030a8e1042209ce0f1c0e15ec24783d080030094213853b0a6e14e45c283e507c6001c000854507aa202c40b8413080e3372225c81b104e064e012843f084e14746f34117a67a4d12004c24126c1001600280250056045c23d84810012112c06f84391bbe064c6c441178896045a235c4390049112e41b8819000a009421c841da68a1be46f14117800a14dc29c94d701be119406a811687db07fc6944117804a00ac004803f022e0b4c21c8d888013009421c8d3a800b14ec29b853908fa0fb42328463000a00221f6c53b0a7220dc41d881910220f8c1f285450895064e16993ea831f10fc012400980121524abb83e482d7125c2478d4a804b14dc29a85ff02d614a41f6846b004a1cac29d8193031e1c9c29a88e918ba31b44f49219013249120b7c58b0e1e17d447b856e82d7009423583ed02de0f3c29d8535160653cc69b816502d6352a1f6c5370a6a14ec6338c9702df13fc01584fd0c7e465c42783ed01e611ac1e7864f0e5614ec0c7853518ba31b40b7872508921bcc61285e12a820b5487b8c03083a2c0c49f8c3f151a0c7c1b98756883b063c39391c082df14d429d8c5d109e00ac3958193031e1c9c2958b0302de486420e8bca89ff00ac27e863f232e213c1f6846b079e1b6c2b48529034611242c5870f0bea00543a5856f0c9a4d4227ec0f307da213c410870109fa13fc39f81a309711c0642783ed247214ac474816f909e14a428380f30056193c395853b0326)))) (q (q (ReplayFast.packedGroup 6 0x16220b8c663256a06440b888568beb48145f645f383921db448245e98a2a49221c9c393037614642f385b30e5247da2edc75f19c517560218db08ba7021c020446b88d6090c11f8eac8b9f077c35745cd892e026a028c2bf057201420e8c03908b6257c0e845cb887e10f438e45ad8da218922c9c07910a515fe2eb85db0a7d056e337815a8adf0864127456baa363dbc24c90888ad3045420e92708aab1a544684549a33635149bb447798e211da2a3d34b01dd08ce6df8edf04663bc22a2cd9d079915060a292a88a77194c8a54539a93208cc11f8ee4841b083412d8271237e437417d82fd05ea0eec1dc895d117e545a29bc0f30a0e059c5cd45238806050c7d841d1802a46b4043817302f207440118cb904ba110a290d2bd185511fe11382bf28390e8e9bd82411e290b0601b83d8854f220c8e142578e2238d206fc0df0fa2095a126c76d077a0674126810b04e60a9c2c58b8e854f00542fa83a3029e1c241538b4911e10a9e1f688f10c7e2582126c6010a4901361879103040243742008ea1009a10ec290824d01d501368818201061e437420082a70582013488442c188023abc1609108854f3ab41188c490486096c7218d01277e20c44198e28809b0a9c0268e8283cb2edc753404d8b4e161c00a86410ade11fc28e867f0cfa1d1c2e681ef0bae35540f287051d46159c08c85231d4e0134113447f8b4e161c00a86410ade14dc29c847f229114e629b82d3044e0a8c2d38ead0afa00cc2c380150c8215bc5ee8aaf09ce39b437181db27ee1ef4753879b1b0114de169822700660a8c2d38587002a19042b787470b9a07bc2eb8d550baa3ab43828e771cda011c6598ea50afa11d404081db21de3a9a291c2a305820afc1538eaf044e3a0c28e8931001e3552290c3cf040243742d385212292148c8848535846203aa291c01505460b041538eaf1d06190457a93868a4308041e78e4321ba169c2248ead0486148416082a71d5e3a0c2c3864101d646bc6694521879e442207ac0f523f64e42234cbd7139a56245cf43d384da08bc6694303822a207c04d42ff8e6e1cfc3a392d310850af615e82bb0b11032600a88cb01910b6e2a7868a83e323d42fb407193362a6453d93d31511000e001852300c217cc2d381f105fe0b6c2d3806103e204b4290846900e204965e88bd5098e292a001c40100c2000c09694cc80070184a6680611aaa0c0c2c381ab033a169c0e68003024a0f4a001c5870006049635c91c28007000c0e681250a6a148c03080a51571000e2c381cd0b4e0c0c21988c30006068c17f853525ee08c4291852100c217cc916826d1ea20b5c3078d088a6b17cc292c40701d5148e8df85f301d6018467580e1035606740e6810b049e02946d745218546018491682630a3a169c0f882ff0be6428228ec5a7039a2cd44fe45118ec61d74656429d853217f414e4005854600145f144d587761dc2074c2e105be03a417b82a0899f460c7354355858a0b1c2c4428180660904162936c848b1d4447b8408846b1ffc4aa8b5282c707143ca409b8136058c21a8f4a82c7026c0b1843b1ead058e04d8163087a3b220b1c1631ca2101c0b18e511e920914018857b013634c4922880f0fbe0a8c5f183f11e5a096c26a922e82c7026c0b184231e9d058e7a482450af601f42e39245094e0e44a8f409b82c63d5c085809b01d5058e04d8e5106aa08d40b180ea846b100426741639d92090c2f0802f1e962dfc9228015040a07dc40a8be31eaa3c6c3df858723863d241278aaf0469026e1aa8ec9005e3d4c0b1840307fa101c3ef8f571e9651847a68f551a62077412183bf091e165c40588151022203c92290d30f12214443985111e5a441c65a9171013633146d3935d0c321b4c0a28281175114461aa8f571ea63d2456a86fb0a4a136c1e44501a9c6369a1aacf5308723d2c21f8f5706aa00dc28084070fbe109c7a7827312f60944796823714fd140621c8f4b1ea610fc7ab835501d5133e1028f5486ab08c41238f491e5a00dc58a42cd98c62a442678c6e846b090c2be802703ee1b2c1668f1b0b123cec2d38b1c82c7058c08587df080a3d2c0b782351e59058e085850106aa321408585010a22077428e85e902c64df228ec70f26f91446085875500b242646ca4501a40248c48a4894d04c642643a94235806e160c212843b087e09cc7a78f531d92094403e85cb046a08543be8ba70f8e14444098dfe86ab0d547968501087e3b221aac93d06a914067aa857708763d4c11a807b08063d2c62087311e9113fe0e4929e85e7077c44f872f05e513f635985d9000512f66558944890300fc221897e8493107438f416f849209e42e9858d0c061db407583bd033624f4116919504f21b744b79133033a0d6c36e85d3039e1c542c58641084a1cec0b793f7097a09cc0ad88f088e711cc24084971d6111ce72a847d1cad0c3623993c3121a0064092945f06191356388861089a700c42bd87bd0f721e1c4098873114e0f6428d93828963540c31f93128923078c2b5446b9c96090472144658f76153c3bd4463805250f222dc08725750d9636e83650897097c21943e58cde19a44658d4087c703e41c18226862f43fc47e429f8cae2d020bece7b1bdd053618b867502fa05341f283170cea05f40a6841d06950536320829f029a1bcc0e48c9282fb) (ReplayFast.packedGroup 6 0x28e1398025846a06040b88693024a04541d78a7b0ede0054136806f0492050c19e80a3044e09f41c68377167e009436e83650e8a36740ad427d8d262cbc55286e10895028e051809919be1b849284249875e29ec0c08125022a08d4136806f02e2005412480a30132337c28386e1049a45a2124c3af14f6026c94d831f173e1b841f28748846b049408a8181075e29ec39a8171046a1dfc3b2824924a64ad2124c115075e29ec3be8bdb00de4a6ca87842f013508d611a8de50efa2f6c7108226846b2cbc39d8b58830304940c089f5046a04545be875b044d08d64f783af14f608d426389ea846b27bc0b883af14f608d44dc826d124618343b7833f024a26bc0c089f50a321cd44a485b527b908d609289af13de06044fa839302e106060c086dd046a1c1461a423583021b7409289af075e29ec39a876f02e204545be89cd044e0e344dc826d12464a6c306872b02860cf4615912513ae36dc35e8afb023e077c792820b04aa081495b87ce830304944d789dd03020656338833f0e91060608a8b7d17562732092c1810fd2050c398812513de05c41d78a7b03920604136892329fa275c0ef860d2982273494d81c10eca27d446e80b112a227b40ca89dd23ca316c105921704a9065613e87ef116d060609294c1139a074c4dc4125839253041d78a7b02e206f43ca872700de1fa4a7e830f028604940c085070e1206141248bdb16b230346188c8106ea4aac631888d0fe1060603791f311fe337c42c8195012e1e84ad080f323ca06240c08bdb16b21eb41ba8c308303107446d8520824b05c41d78a7b0f2a1c9c3f4830f00de0724a6086eb046a47cc47f8cdf10b2065405d80970f425684079818125ba2ae40a987ad144a05c41d78a7b037a1dbcab487290c0a20fc46682c92a1a049211ac6eb0fd253042838185046a074c28f47ad80de23fc05d8b4b17fa318a393c01504da042c49180b90fd253f43b281bd00de562492984c711fe30142838727030a303497d8c068f2b0ebc53d81710f2a09b4a7e89232b1230223cad4c117aa074c5a9477f84da248a3becb1101f22f6a3adc9af07222732217c33d15c6303439d8b9e82e31f7c8d4817117ae27c42178b0d036e2a6494d879b00de0cf4605811f247a1e8c3c8877c82e305c454c8c8909a2320a0b8c795188e0cfc0b8875b191505c63ca8c47190627c42178b0d036e05c495a8b5510b609b43c889230fa22a623adc6710e9110be54c8c830efe317c4f881bd00de449c3c587910fd6216c2688c8918ea10bc2a185070fd253045eb801502860cf43848727030a302c6178c8b116e31f2217c75b0f5a322c0a1842f083a236a3efc795188d1f4605c913a8eff1dfc62347b182e2444a3d6c7690eb6311caaf8c8a8f3704546ad809a885f1074217479595321dfe19889f1038601bc6419123100a1e4c3bec9f1224e317a084c10919791dee0708ddc8ee30ee40e54143886e050a3b1c3b903611d5e070811484ff01ac13f4207a3e6216c3c881c5224e081c0c14755861e1fa43b7913303661d543ac87570eba14643b191f31bca494c593826d14620c7c5b54763938a0c7c4c8475d94a20c7c5d14757940e0c7c565475594a60c7c5d24749849a30ac46d8bf08e770e443f94735836a299c4d84731883a158ca62472b822a2df404d47278dc21074a5c4725840a07e473141058f3a125c082471194322832387c0bb0c16058a384c1c909fe03848c54705867e0932380c85710f221da0b8c51902e106e60dc850d271d1be6007801703c62342376c555234d1b8e8d180ea85bb4dbc16e430196ba466c18046c38d86354c7e8840703f2424a361c40721261b0c0fc8fd08d87101c8498f17237e162420190890ad64e4440a87bf107241e235bc57d28b51a66390829a8c3b0a8c30e45eb84ee336c13c45478406080472444c181ca4b3215eca2b16c613345aa42ab857a0aaa23bc54708ed06160e48153127e03840c2445f87760a5220cc6e5106503860bc8173076a117c0708439014e005401f8d5108122c6c006834724e622f46d589e681c305e40b983b508be3814053801502e605e401f8b1b001a3544690927301c254c41f98dab08324bf41a0876f0d821074308445f89821adc22f80a7002a00fc1fd937701621f02260c45f01624b8a22fc0a7007e08c421f8427087205e40b983b5002a05fc22f84c11c5217ac67d81b0898315fc22681730e320d9a22fc231002a0c3c62495530d3209cc13c848f07f6130435e86b70c3e53f42e085bf11b64ddc62d8aab08be143a260ccfb03620c748d986c309811b4e38c8dc68d8700745ad46af8dee0e72350cf1f058a522a34bc76d22591a2e0e381c513c90ac61588cf287030e0c1c08a0482b71dac0ad41bf866206fa2b4c2411fdd15162b492668a830ddc2a04537812e14da0e7c1cf0a8903d623e80f486cb1db41b244d3847a134a326c1a319cd144639a864c857b0af436144418d2e1102137c7670a210536137814c88c700dc2314013803a004a31dc1a50c7517fe0d285fe834300fc0d04649802a1922340d35317d1198e5fc827887570a8c1d546599bc2231a32bc23d17210fc611d83f0832f186c0cb41bf837e2002094cd790251194e6ec89068c9b1d0456142298b0e08a231dc19b11d917fe0cd88a08bfb06b437f45f788560b7a0c8c03d254e)) (q (ReplayFast.packedGroup 6 0x45fc0cc94a4803f16d400f80c505e607c40388a611f3a26845568a3b062618343ae889f0ce24504558887b0eb244aa038c1f105e61ae403881952266066c00f82730fd20054062864f063e0cac6088ae5174619c42fc8c15004a49fc3ac8bf7028a0dfc2d641f183e201c4266802482c7183405c816283e301c400f8015079607c42df83cd004a0e3c63a41f18d7201c40ca9133033606cc00f82730fd2005435985870b6a157448485d924fe0a844968c750a0e07c2150c0150542141c6c642a183e223bc15043cb8d7201c40ca9133033a1acc1f242f38d7201c40ca9133033a066c00f82730fd2005406291910d66193c1798671004a17e493f83cb07cb0fec25d43cb98ea0e3c770852727d205143ac837f0da23e6c3128f9c871f12fc266899d154e4b1451c42f38b7e0bca1bacbdf139e4f440c18ccc86cb2bb467b42f3832a01c43f480150b6a04540128b350e561e6c04d860509264f4416ed3f901f603f456c42a194ce07c44d18a17156a1ec453941f1975e4f72062c01f0d6606549e085bf272e190448780c504ee1acc0ca86b92ae61acc35c8195245e24040759133033649fa062c6b90d6606549e0801f0b7e4e5c320890f0bb20ca42c38671051a0b4c16e80710fd244cc012819b0a0a14c4200856080e309dc00fc071018a065435986f90f2e03ac2df8251003e02bc05488d10922098c59a40c580e2101c0ca80eb018a042c32086a9049d03160ca80eb02161acc183826311f2093a038c251003e06542c380c50dca139c13283ed04c6097c1ba863f22f2054408a807102b709b429240719306101c03840c5880e065435c80eb018a098c47c94cd0f660064150851d19a6391c16b40c58b0e1acc128801f0b7e09f435c8195071e06ac06380c504ba099427387b3166a1b7c0f884b913fe056a0f8c19501d6334c1368251003e2ef4a54840105e6469c0f8843d0ac107c688f81f122050bce0ca85b5005a0d9486d911f0d360bca1c7c19501d609b42c386b304a2007c2df827d0b6a0dd459a891513064cbc12f863f005a0e3c66983cb07ee307c9b1836581363d441b243cb832a245431f80eb08020bcc058860e871f161c3598251003e16fc13e892706eb094400f866b0bf21aa43914071832a16d404d802d026a01c42008f5086cb04d4038430994e24172179d0291ffe408c07a902484fb19a41f6853c849311242ee8b51260a0f2211ac78b0f264504442845d1236203203fc6b1113201fa0cac6bd0b0e065413e86bd0b0e08d433e8e29049108d635e863f0cda08d2149c57d21bd09f61fd86bd0795092600a858711e21d2c93682930cda16942d0846f24f908d66e18346832b38d42e14167954a089a060c60b0181056e98782d681831d7c311402d81d608c42008e9102b63904018802d0876108c74e8e950af601f42e38e11094e387440581610dd6276a016c0eb005a042c74e402d88023a4474c848f02b6390401880eb0462332c2c385e10af60f64224880b102a102c86987750f120fec7498015032a470c73289710182445c74b84a3095a2edc04d8167023600b464e8049017606f43058592832b03ac11885bf0d7213f454d91371cea09446b2415b9d2210fc21e84271d3a3a6474a857b01d6091c7478e7505021bec1a788b50136251c74040618b0a1c7c124815b00c2158c916800f28c9056e0308195046901862c28be12772056c2ab8061046b08d413b424984b6167211ac58504b6093c21e871e80c3169c2b1826d08de48b48c8859b003201841dc9294832b09b40c0c3392321056e2c2871f274210f42f54125867217da090d11503b5000e0018308821327bc62e80bb004a27bc622817129922a5a051c6e522f900960518025067e06041d78a7b02e204245a9826d124618340ad94350ede009419f83af14f60604051810916a609b449181710c1a056c36286c901720e940379133033604945858735002a4e5464385f924fe30b40908c731652543c60441218da20514090838f01aa30243f88cc31285056e34186950d263024a3f831f0b9d042609280a3124200940c083af14f61cd40b88195190e17ec62e40a3804a0cfc0c083af14f61dbc0b880a30d2608d4491826d0a4a1b22051c02503020ebc53d81250e6a00540b8815b1246283c051833f075e29ec05c860d0eca01bc9298163256a16d43e0810918f1056e13687c1024a283c051c181075e29ec0b88099014601bc66f40a3804a06040b88507014619c4382871e8147379463c4025824a00945078125075e29ec0c08025014604540ad80f907f1056e0b883af14f6056c19e84c71a1a30145e89589248e248c1368b4e82b70ebc53d809b098e4a6c5e840a3822a0ebc0518a7a804b049408a8181075e29ec01280a396162f5407c815b01f20c3c19e8c09023e5684113879f071a45043f28b5305e61dfa012c69303020ebc53d81250e6a1dbc00a8171004a01bc05189231602182c05d91270e1e23fc3c585b50a0e20b44a486c109d2114c0a183df081612d41248b8b08121124136916084931b8438e40a38ede028c11ac0b90c1a01bc0b185b51291028e19e958715c50096092811503020ebc53d873502e208d401289230146180413e80f90492089c19e8377017201bca8788ff17ea141c443427d804a248c1d78a7b157e11a2124c3af14f603e40add29b0135) (q (ReplayFast.packedGroup 6 0x21cc9ab934309c6138475f90d3010215ec2e392e11bf6085c445860b0de2030c85f816b110a21ec3fd91410fd646f412c93010c6602f2082c18d1e020414124905b030e089c2b482bf1ace41bc211819120cd063621e906f030e089c15f81050492416c18781d11acd0416124905b030e089c24b813720ea10ec21f8f0105de0b04082881503190b060c3824900a2416a124c4032201061e880830f030d0836211906683a30b3475f40958076074415193911016434c28381d3031e3c040c38143052a41d404a893d00e60464280926925c63fb46ce822c83a312a40c785390746050c106418f80761d0c0394187a37e3ec204ac3cf012a41dc01d8507028641d416086f5006e204418b886b1fda25ac805829503a20b3c41585ff0772061a088c03b079e141c118818f20ee02548df80731f62006414a845f04da12a415182b50222113c80592691b31063e283803b079e46fc0398fb10a46006402b829505aa03140c783b904da0924127420d841a3ec2225ca2301a510be86e944f028641d41d18ebf0457096c550822a81e703cc123843920b610f4837849d09522b1ca2780d984b608d4aca40b3a0de1274079824700720b3405980d909510b364bd8fb08167091c22d8161007241bc24e8cfd016503661518ac70bfe34e2059c039272220543ce880b102e00dc2bd81d3016645bca6980d701b2136c805906b27860b440934021a0ea15ec83385c720de0f3c6e290770e3e025437a93911022203c01b886b10e6008418b8dfb1fda08c4217822705961994330862b0c521a8c3af816b0c160b32217d1ad03a203847558201205902ce0058075221602ca18bc31707b110660e29237224d0c3657e871085271b2c14987bb0a9e32ba173c64d011e06c206fc3a501bd064e05c805f03261f54173889e8557050c15541f388fe0ae4162809a83df050c0b741cd8b021ada008c01d0022295410d82788323090c3bc4065832210648e681cd040a07cc03281ef061a464412d8688861b518c0f7d095180207bc22582fd1a2210bc1318d55061a13cc51183b904ed112e0f79095232253341318019085e54846ae4065a166073410281f300ca518c0f7c6bf07760d2a032c5b100ba07bc0328ca32166425460084330a22518c1dc834b07f649020e6c64528de3ada0c8c3fd0832473420381430b2206440e6442fa12a3004321843309e22f020e6c1cd03e71914a8041cd80b2328c0e690951802050c642842f2616467412d855f178213bc278845f03e5064684a82a318ca0642217cc010a0e1f2c5958d1109da167c2dd843307761c6a20cc1dd03ee191420c842f080e4242217c1dd03ee10640fc8499080e3db2149c2410dee0a4a20cd46f19dd07d60fa8e7087f3163c08a8545112e212411743f7806232c21f2cc37107d0f36307822687970bdc99843c9871e18d440f43c5822a026c1c7c2dd0bbd0dd62668a8686cf38444488e40868b1a3c1b98a58866b55ec32c432b83be0952193ca1f193e22e218dcc7927da4fa20c5c18b25c50c5634984b086270534169832e8623010c49842f3a8ca0452164c143049a5002157c4db261d05262e38597078215c4431804b0782205c3b983c50292534a155c10b01d508ae043822a854315f40ed427185ea0d149d1422b848e293c138822b077610ca11ac2f507720eec56642298fd245820d9d215255e47ca0c5d4b50f81000e001830682b7151c19a4157a5364b5a067cbb708ea0b62045c08b02b606cc4a191910ede44cc0cd8367003e033c15582df0e921fa420085b5123e062c283840702ad056e045815a836706cc00f80cf080206744fc93348367022c00f85c10b7e1dbc899819b019e100400a86e506d206749cd8221181d022e0d981430116093c200801f019e10f40c5408b8802007c0d980150afe243c06782290286236c045422984da06ca045c33f067a0ee40c58a370115062e60080248117009484a8531031653ec236808a83670094200801f019e0cf419f81b30286549c2b5824103e328742668b3283674a0c0c5819da12a00920c8d527055e191401e82c91e7d04ee23181da819f04ec19f811501c2009419e9363299a1b4c44b8407028603cc00f84010b6a236c0ce80cf03661d3c15e819103e22cb44da8b370d5628720f8c48510de125475741918e9e2354242849503220ab4acb41b38afe08b20cec13b067e045419e86d301c2225c1368cd30afe08bc92683668277007c3b787e9226604540cd840705b203942df85c101d627e46cb813b111d055e5ba83750eaa0d94a4040cf802a1064521891c818b038484d40c184be123203fc355044e0b2cacb407180e22b3c503831b159501c60388a0d06222822038c327062a2b8200fc1950b0e007c8e180c50182466c44e8587003e0304067840100e2031420391c3032a16d487182a32336193c0ab848f00fd055e254931b28f5033e2c3801f131101fe8da91a90c6a01fa060c01f11e101fe14280c100fe280c909407f8182484c9e9872f00fe31aa060cc3f1502314c5fd923f0182433497740c5818a007c936801f0b0e170c2d18401021638a49d8826d002a470c0ca876d045211bc3a883bd036606746c88157019e02a41e4824e819f007c20085b50b72025c64e84c513ee183405c8235019d066606a87d3118101c60858070818b06542924071803e) (ReplayFast.packedGroup 6 0x334a278031004215d4013861b005639dc1ea825b101620544078277102e1e2443982351d06108c15a82b31d4a01f49a090fb1bf60a0ca6940278286009a026c43f1d5a021c02f80510462091c73b843d08723aa47508037017a3abc0448227009a12746b38e8f062e0a8c159944f0dd619447414089887e3ab402882471cee10f475484391d4202f475784271d4a0224241816b1d4d022621f8ead00a2091c73b843d1d5210e475080bd1d5e00dc11880870952022418b40bd806e1bd424d831681130a8c426405188723a8404480bd00a2089c74782cb05663abc74180f101da32a49d58bf281e3017c653944e817b0224151805f00421dec1018e8e8113017c0664087835e050c756805f002a513c066897b017a0a8c0eb8e77010e089c16582b31d5e3a0c35d86b50c820bd444189770cfd021e0a18ead0b92109c752843d08723aa4750892b1c3a136c26e86f51d4e4c3c757405f835e02242008ea1032a3abc24a805f242212a411382a3056a038401f814880bf100475081951d5e12549c8880b0eea050c75680890b060efc1fd8ea3046239b40e98087017a06347338227222e25c402f84a31d4e3a0c07881a0811306bc0e88e4308023a840a181951d5a11ac7578e11242249144058227056a013c86980891d0507462008ea1011609e4669801f04ee096c7578aef092a007c757803701161a8c0a1827708d609e4456824f09523a0c12d871900fd06be0268e8e834325c4753864b2325064621a8ea081130b3c06e834d230a1c6473b405f8fae035c044862f03c20a22015c571012e17242f0820b0b6e00ac0d08ea1149a094471283c107ea3a8a015c619199e06bc31b861b0c66017c3ea86391d4e16d411e802b03f20a8c1598191044e23ec75041af8c4e16d404b85e104163a0c86e944f0056293412782f505460984587827883430efc8ed8e10832f17247508031157506462b886191c220fdc44f8ae6819b4374a27802b02863ab405e80210aee0334721910f0f7221cc8868ea5084244220a6c143030e2932066c1431d5a02f421c9108817b050c235822b1cd900ae86e81431d5a00840fc8577289e080c30c861b0b6e16ec0e88c491cee06440a6825104c602f427680cd005606bc1e181a11d4a0efc2108ea08057050c756861b0c3215dc667802b0d9a335c7578c2b0c56065c49781a0819b1e2c3fe80cd076226d413689c8835f18cc3188e8314263a9a05ed0dd0042080ca27857703f2050c75686190c3616dc2dd814d03a206447218c49017a0cec8598e048343172443187b50f6e1f2486782a0817b09440a18ead03a206447218e770b92333c05e834905ea3a0c0d081af0c6e18cc01541af8786109c75241a18f161ff406683b113c902f613683391376245c59d8a2d019a047c3c7878b0f421f9c05e95a10f6a00cca39414d82863ab40e881911c8639dc2e48c49230609dc75183b9046a0eec74181a112e60ce40f58db7008e1b3410687b7035e0532106c3c10eea218c1f483e70c66094c8248b7883430f04276833d03d635246db804703421b34113803301ae076c3db87750ee60fa41f3808104a649545b541d184b6061c550827709da0ee43b7833d1a9216ac0474191812e178473b8a4d04a2224a0c3c25b154209dc19c83b90776099c2d582e6829b10e4750414990563a0a09ad09d03d5046e8b080ea822316443244105a592053438f40f7848208fc78540f3835a14c4735401d845e0074863942c817b047c343802b0c6e0bc204ec23b056102560a4878281071d3c1278536804f00841028031012e11ac55d85c708463a92010c021012e0414816814320ea15a4041906f004e416c70892451016205440788170f1221cc04a820d006215ec03e94d3268243ec8868dfb0d9e06dc0a38db2812b009c82d8021020a40b40a190751c22203c43988150f12202c40b80970ad2491404a8eab010600c41df809d20ce01f49708415268243ec6fd860b036e01ac85f8773110a1e9c07b409d8106108c83740958042025c082902d028641d42b4808320de009c82d8069012a089c24b84a9041a125c6b888150f12202c40b803125c210549a090fb0e1e06dc07c956d09b10256041895320dd020e04a944f01063fb4a78809c816708d413b409d804e1022041c0950106089c0108097020a40b40a190750ad2009c82d944f1d5600c42bd83bf00f602742699077221e036c805848f1c2238648b8827f101502560418227004e416c088848f0129020e2838105205a050c83a8021004e416c018857b012e3714177849d1ae220543ce87890ad2012408d800b00f201dc08181bd00de012e068878b0262020a013c021086a41bc01382271646025c0c484031d5604d44c2402780421084833807d086a41bc2018eab004e0414816944f016641dc1fa82d501b6419447d900b009641ac23d84de8167008404b8105205a050c83a85690842419c2e3843520de15e437a921d21c20a8c43888fb102e4dd483540219e02109c010843920b50086082902d028641d483380bd087a00840c682270166061c079418d81c246b20c3c105205a050c83a80bd087a008483380b3085d02f67f6843d017a089c83783cf020a40b40a1906700420b543bd8111289e036c108816b855e24aa05ed06f1fda0414816814320ea419c6e28035093a0f64405880f102e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac338841d08661a4c001801708260e3406fcee1097e133450840178ce2107400b81150ed61c2c21986930d22139c3a986690cde037c15d82a50f82055413681ed10f9037e33884130005005e385876b0866005c33780f50ce21d4c3348afb044a088413a4017802e1c2c3b584330d26000c338841d0eee12fc3ed40718ce2107408a40178cde1c2c3b584330d26000c338841d002e0e041b6838304422bac26182cc802f1c2c3b584330d26335c3a980030cde19c420e801704421c4c181807106ee130c53440178cde1c2c3b5843301ea1a4c66b8753000619a4338841d06de2bec10585dd044a4a2400b838d00e20c0a00bca05164a0e7c4db8c5916722d0c5a280b90246051c08b80df108e45ca001c66f0ce210743b58025000606e40e18017046e2bcc58b838d04420a7a00bc0170a0e000c3b581c30ce2009466b8753083a119c18188090789005e012800304d2005a11bc2e904420e020e1c6710512000c3b5947d004a19a433783ed02e2248c20e81c3046e2ed40848c610eca494c34242378386009420e89af15e6375458541c38cd219bc0b883ed1246009420e8237135e2bcc0e1876724ee2c2a11bc0250cd219bc1f68171124606e41c189e103d204220dcc003004a19a43378671083a1dac5698bbb03720e1c1b88b2f175a0884144871d0a0e08da110c75308660ea411080f4846f2f544e683ed124605c40f4c4450d0906e6012867117762734001876b029e2f54a3e8dd4800719c40018bd5004a19c40018bbb083a2b4c36e8bad06e21b6c5e989cd0a1a3752001c6dd004a19c420e800305d22c5a001c025083a2ed400187eb0ffa1fc442e86db02e2042490f89e115ee47ca001c0250ce2107417586dd0ce210740018115046d000e338841d022a502433780cd0db61b74366873f0ed61da41748003061e0ecc402885d03d206e41f18a9483d310740908a0e8007045411381e906ae0b9c001932914b907a653580f915d1000e13d82a9060e000c0f487c485d73114585811507c62a5a174c36d07062ba2173c54125562c22166c36d0706282a164c7ab138502ae0558b5e8587053c46d402d832a00b2160c14f2a250ac60a79292855f053c8b442ab8d863b12082c14f02090a0e1238a4e849b053c34b416982d23472117c8e31871084634f821083df15f488784652439074622291f283330e9417482eb0331053e164810b049a053c09681ab028616341d68603045e03aa0a7c10b029e050c371824d0592042c144814303a254349be82e083a3042c0a180eb049a0744257806283a30b24085824d029e0a240a194b5096e4df415594f705c1053e08582730592488414481d104f253049b2814e83a3093414482c903de52940a1858d27ca074414182790392552c0c4940b01d50a0e910810d021e46949998a54847308e4113424d85120b24126810b2441093614182c9021609a41268471294a0abc6ab840522fe06748d094c125b10a0e14182af85920934134801f0b1619dca608531035a042ca52950b055646740a186fe849b050c0858279049a042c21d842524421634a2b91e2853700945a0416f82de08ca11ccf071d9a08e45024289821635d413f828382862e3a13fc10b0592252a117d3db04e508ae5ed817115a62f546f289cc83cb142c5fe408d8396527c0d840158c2a005200cc3ed04ed005e3b5871c801b072c8eb83fb07ea0ff4187814304fe00343a092410db24af436d80170892025c187827f06a6475c13b822b289e02d43ed8adb045e1d940d487990fc5005e20f9309011a21fa006c76b07ea0ff412283f3002e0064006815f0a524eb420d81e484ff0f341c783c9103e141c58c923b063508ae3b586b50cde08ac1f688f70cc600442dc40e981d206c213ec52b11c1099e14c84610535096692281db271a439a124c32d0b7611743978654841b4fcc106422f845e11ca11dc8cf1a7908de40f8b17044d08be10281f7091502f61568f3e806700cc05e4015802a184a115c01504f9028e00a80a2842300542a440a5802a0292106c0150a9907d600a911e83cb00545b041e1802a13ea0bac01502e9074600a82c2835f00548cc41a1802a38e20cbc0151c29064600a86e4831b005434e416b802a243a0a4c01511cd048600a86e081eb005446b40f1802a234a076c01526ed033600a88c28047005401140bd846e048447e40b3804e08140104089807e0bca043c44d0bae2ffa041c20520a1018600f806080fb1bb4494405f9f42007c7d281f51d3d014661183a2809b03fc5d54027804e3a8402684371d5901360268e4300a23aa402f85e121ba513c066807d044e020c159825b01663a0a03ec0271d42108475280511d520134721805f21ba0334151944f0bc211ac2e388fb1d4e11ec9ba8829102e20ec43887e1115e3a0c06d8eae80a3009c0c8402b80fa4d040b085c71016203c40b8873082e37ec26d8a8a804f0134013846b03de111a013c3cf009a390c02f90dd289e03340a182a31d5a009c754802b032e39dc224825b00be0f3c0268e4302863ab40cb8e77006200842ba83d5101e21cc4598abb0bde3abc2a586eb0b7a1a8c8f481ed05ea489a015c05f21ba050c75680cd289e01347218021005639dca78825b1d4609dc55083b9046a193474182b505663abc11384bb01ea0792013c04d1c86017c86e81431d5a) (ReplayFast.packedGroup 6 0x20543c4879d00d2012404f800b00f201dc0818133009501ce15480d100d201ec9c888150f7e01cc254910f0462063c15242a985460b92152d1bf080e1d8214fc1f91da501ce18280d100d201ec0a79391102a1efc40587750076414c8df80731f46016c81f829f12e2445c82284a3019d0a7e01d8073205e113c2ad8ef8850301a404940d180d201ec0688495091e0a044a9904c850301a418280d084ff0c84531899302c628ca13dc3370ba109d660b831f156509a64d2831f13b1099e3e18e10848b15fc714423f934e179c4d1423b843a1c8a11bc2f504cd08be156803c842b0854a3b422583ee3082110c5310bf9085637b820d948a2bfa0f7cb2b23d103462e6807a816f02dc06841ed9b0604920e7c2f90a59070e4478339108506fe11d826a8373098424041b784b656aa0b7ccb704ed040611f81651ada002c08040a1811609da049c02d0f2e015402b8d53087a109c049807b014208c4123816f0cc61d1ca968063037105be016843d0142091c118879700ae354c8d08427007233f4049816f033606dc03187470a0506de01691a100f60f3c0dc86c7060a06da0dcc3cf029e518439683d10ca61bfc7d8880f1fbe21cc55e416f829e44cc1de87370ede018c19386530dfe1bec7d840a18f2e015402b8d53234224f401c8cfd2576323413c87390452072427f83e1076a113439b81530aca49f203dc07b0127101c016407b808600b40dc8093008600b40a7903b02de38b401780a1035e3f7403d8272835f016412d8c288143010c3f6407b84a2224c2e4807b04a2085486988710f8e1e1c05093830722408a049c043005a053c81d816f1c5a024c0e18ef3037e06bc04d41bf808606fc01641c3848e3f748118427087a40cc81b82810df6026c3c0834f116a246481a9001069a136c07393350c96354c8cd84788127010c016809303733bcc6a987ec8127010c016814f207605bc716802f037240dc0e190230df6024c4be90328127024c71687ed00b2096c917930b26b616bc1a680130736008c01d809a838706e481b802f029e40ec0b78e2d1fba17249958657174e1e1c37586f504a21ef481e910f0fda0a8c308922e837306e40dfd1bf0fd906e604d802f02de40e4211903326821e1c3de8839204505be0dc843f02dd06e681d8241204506de47886c7004a4dbc7a841af82ca408a090c6f5059606ba021c403005b00b47488043086e3a72021c5e1005a3a4482581b71c8200bc02180270242026c188843508423a0474c8e95055a4db2090c02d1d220484013802d1d220a042108e94824310d474c4043808612f474f81b71c8200bc2f0904b005a3a4421a842120aa4d3474a4043805a3a440218e9f080204840138e9b036e39042f0904b0fea1ee4439802d1d2215f437b842121c23a520dbc02d08723a420d7c49f03dd048615190d5045d00b6016814f1d3900b61e781af036e3a642f08dcb005a017c24d8121095106be0db8e99006e009c12086fb035e0c5c2548e75058e25ec02f41b7837206dc24a8e9e837310f40db8e9f1c8235c4407842310e63a542e38553004d06de1e7864f087a00b402f41af891e10f474c4121858e009a016ce41024200b20aacda711261f1c869881310e24e4432d88fc8247093c04582788243090c0ee8e91006215ec1ea92451016205415190d30f121fe40908e7504b609dc01383af058e306c1628e9f1d02026c072926b069a048c9a083991d2a1bec2118e9882470a8c42541218486369c59e88a7017223040db9242805b17847208dcb1d2200c42bd8027024217bc2f691050dd6152c74f802d1d3616f492286a31c75048674894ab10e9045e11391f1004d03fe437802681eb08147dd40df80061b1a032c30f00c901c65dd8a47099a2efa026c00d09d900662fa84e8802f000c3b591ba801b000c0a782c32989000e00f800d002e19c413f888700e2000c20e876b0e3a048420980df009a03d2006c14f00e2006400b86690cde19c420e876b0e3a1b748be812109f200341068e0504f203260838276803319c4144801727e6100c20e8671003e006408a8cd7002e000c09084f90ac100663388289002e19a4337925d13f5005e00b80030cd219bc338841d00320fb40648403080e0454a4a8227092e522a064c6690cde00641f680170192065413b950b0b56513a064c01f2a59006600c870b0ed610cc34884e70ea6005c21a8987289d006600b870b0ed61d4c2198cd709ce1a4420189871f61005e334866f002e0fb40018671083a006406484cd13a20b745f38b71037e56245df8ba30116542a064c0190cde19a400b867107da000c20e8a071322294c52892c31461006606486690cde006400b40c98cd219bc00b808b07da19c43a389fb0ed60ee4064852908ed0326334866f002e0fb43388747011627ec139841d0192000c06f870b0ed612d447b81cf087a045a064c0170cd219bc1f680c904e619c4334808b002e19bc1f6874713f61dac1dc80ff039e045c05780a90a5211dc0d741178e2a093a07fc6690e8e16a4294931281930ddc00180170116542c334866f07da19c43a389fb0b56107408a876b077203d457d8aa30506073c07f83ed0e1614a421a874d048a34d4064847d055a4cc47a040f58a4e12fc2668a6c802f1c2c0018671083a1dac2198cd70d26045400b809b082603fc06f40178e16)) (q (ReplayFast.packedGroup 6 0x2d9a004c9a100d600244cb8013131648ec0264009804a26344d08009133e266c03889a70d9e268c3ac80131316051c53384bf24322674003826d002e022c3b78973129101c60068017134100964cd89a31342004c4c58393134e003400bc4cb1349002600b801313162684004898d13460e4c4d340099342268c00b89a70eb200944c7860d0026262c53392b510b2215442d8895228222040388077132a05743738369041601ec0038079049244ac12a899303fe26940fe800880f7009400b89a71346004c4c58a6700ee2654373815d06d2082c95a88552282242c4c980799346263c306832a80ef4ad442b8879227a21543f585190da20dfc3d28d7f11d645ec97a800680e3004c4c5923b132d009601289a7002f1b6c29482af132e268c0a78017134a26843838998804b2684009898b247609b44cb401380d600344d38013004a266a009c07111ba004a038c071000e074c4c6401380d6004c026c00d134d004e4cf86cf134201c4003899b009a0a14009870125f501364cf804d0dd608fc4c686cf00d6268c4d087650ede09b43f4808b29fa263c18789930c1a077c129899d0d261b0418a83df13323e2c061940d08a901364cf8071000e013432d899a809b268428586cf13461d9437e88a311020132038c07104f201dc4d382c1074e0b541db407793360094038d4c100d726844d284cb1335014e0e482c10a5e053c2f982b12abe1db433a82d5020a4974aa58189296603341398087014e079c011404da5e22662012c013132e17a44d04013932e268c3ac838906e626344ca814f13420a1428a80131332150c42a9141049e082c10c8a9f131d004e4cb838901622632003c013139a001c13b870300260092004c33d00e5001e00480710026001c6608a4b00de10645e34019a2fa007caba400984da004c0048b2e802700240f880070026014c0388077150a18d2009c04d00a601c403b806b000e053c0068019137e275431a924906e6004c4e3401980ee001c00c805300e2071c8af8861100e01ac03c9571146101e603b80070032014c03881c722be218440395bf1baa0134006814f00260cc449a4013861e50bc10c89830e7e004c37c80a5049d013603b80070032014c03881c722be2184403804d13523754adf9153001a55c41c5405384da014c035c04d0012001c03585070a12188403c807b140a0934598407b855e1b6c2f98ad680f31884003806b0a2a01340048adf166e23742874077800e132c27684cd0a2a003452b406b800e01ac00c81d1000d0136003804d00d713344c8404d800e145c02681e90031013600381bb0032145c8af8861100e0134035912300e101ae03b826d00a50136035804d00f201c400381bb0032145c8af8861100e058403d8dd5099a0e2a03dc0711ae6275203cc26d00ef00240f8404d8dd20132035c9bf000e006428b820716d9014e00384cd1461006e03580b68013002400cc00714a613340b840098012003438140098012001c2068bda8013001c00489cb1322182c0e080190b65002637585e7000e002403883892546529c5e340098bce006c0038009240e01e426884ed0116014c1be80208013001c03b8bfd0a0e16ec27687e90e12061400440798a0e001c0e28a49263a17ec04b893e80ef001c1be80770b7613b203bc5e7038a1fa4a7e830f00a647cc2d983e510b21cbc30586090c0e15cc3d087e7124a29245ce806f023e0bc415b813e80a71fa4283850b030a1c245d8401b800e006c56f80530a2a08aa029cadf038a16cc3058ad08037001c6f280990eca2f3c05d90bb0a2e2f6a00cc515139900260038009179e07945e440098c16006444280090a662f9200cc0070eca071442e850f0a85002605d860b000e1d940e287f1110a14cc9788623125e2ee42f285e30742052c36a9235223a014c11e86330b2a006409e85510d4a12ac176868c800f002413c80091666001c1878be713a2006c5f580770fd2294456c80791c6101de03b800680f31e4c44282032539006e003800d00ed002600391e1003600245e5407791e6294200dc9d1037a2942004c07900ee2f9c4e88bb30176182c003830f003613b43f4800d15b22fac1b281450eb21b440048ba30d2a04ac3c5887b2516449a03cc26d13a22f9c0038b71003613b418780a316e227445f38007003613b4006876f01161d744ad87530c2249c430b401b8c161174ab6887b03f6006a003ca51000e274403780791795001e5f389d1000e2ccc0498a5104da01ea049c9d117ce01c43b38a5100de25e45e5407b96e202e4ac4923317461e4c19e88850bb613b203cc9d1037a2f9c3058913224e13b43c9800d110a14cc5f54007800e00b44e8806f14a101de1368b7080e7001c016404b835601741854049a1b65644191403583560f2a00ec01d04da0d22004c60d01720e940cc8192800f0a0400380d100e6053c2038ef900d201ec9c888150f7e026c8278839205d001e003806900f603449c888150f7e01cc04d8009080e0082003c0d102e201a42dd85b707fa024c0038243006a0a7a003c06900f603449c888150f7e01cc04d80091022210440587750b0612a40259025000e40a40f980d100d201ec25482a318c9001e8c384a501f20fa40038048809701cc04d80d100d201ec9c888150f7e00247784035846201a40d780930465002e01a857b07ae) (q (ReplayFast.packedGroup 6 0xc6008814f005638a4292803104b633ac064924d0392288a018c3fb00220064015852500da161c0278031043e012c390403180320044015806d0b0e1494087804f03ea019c063827707c21cdc01840678022006420381f500ce05d4478406d8a4a00442e185a50b460064015810f009e007c018404b80da23c2018c08500621c844b38dc28063087c07688f080570064086810f029e00ac127817f02e605e4852402b84f22dbc0758273237e295200cc14f0022013c4fe82e501d6006404280dd22aa08646f5401985ca03ac018824e8023022c13b801904c2004413c80d9029e072c22180be8033022c00c801f1b2e01f42038011001a00ac025407d84ee09e422b809e8097012c01681a715dd012e00d84870d1e48ec8e7402b8022022c13b827901b216fc2e0869500960cd411d816b051e0452008c0f301b2022c13b801b04f2003400f8401003250bc04280e50022001c14c91190d2a240c07085070212055c31a4011811609dc13c8019285e0fec00f80d901e6365c04280d30802053c4d580110272003420386a3054602ac07880cf03ea155433180670e42363c211862700fa00b4015855922a2453a03ec01b00fa0d1460c40f3811609dc13c814f036d03861d58c1881b3007c01240d3aa06344499a40d1831a0782008c01104ed033613a83371191030e37b8396817f4e7408340bb842a513a052c247014a0a7417f86f8806300fc86a80848057053c829903d1df641041b388150f1200c401540b989ee527a05bc25b1f4102b6056826d00361a2c43640ad96ca07144dd40a78e662852051c9bd00de28ba04ac14116ae13245a74013802628ba036d0f7051a466c0a78d1106520fbc05281068037028c0568095038a006c0368c4b25f6216c3c88c3d017648cc53d406d80da028c04a91b5015a006c053850923e62154422882d099a06a45438a0d09d629e422c84e907be540a036c0a3012a02b400d80a70a1247cc42d88810f222154422882d099a07141a8813902c22a1c53c84e90366060c5f6912700da4bc200dc0a30036029e0b884cd1505006e0518095038a02b41a891b5029e04e405b80a701720a6c62180b10a5635f40d48a7b00363264037878b0f2229e40b59327105a216c90a91f308161bec2248403016502e605180ad014e02540e283510a2a02e42a140b7814602b405380a3012a02dc05cc85b0f22006a05bd1f3256a1454579401b8146025453c80bb0c1648cc53d85152ad2028c04a81c5015a0d442a18855105a006c0d484a314f248545f6818309d226cc2db90d107d1029e1ba8c4a812b028c4f084cd001101b6207806d012a4d02051d1b5014e31448da80a313c630fc05d941702722d1c540806f24661bbc3c5878d07be450489e81090a36130c07d88eb189a307468894b52a0605bc56081a327ee22aa056c00d2369029e0068c54814704e45a38af918a246d44f18a81037a01bc61f91270dde1e3c1ef87a103523444a5a8487023a492c39e406180c2470a04fc279285209da04cc8931fed01960328024812723640384087829e03da042c2d92142001a03dc01712ad01de15f822680d701ac03b814f0e9d01e6130933080ef08c43e6406b887201ac00f823100ee09e46a980790672191a03cc06b1aa610e400f8647046201ac03b8279077209cc1308263067a078c17d82fd0fba06c403c80ad029101e611880171952057c237832e80ef08c409c801709ca354c0a78a2104023122038c2d703e6001a035c23104f209cc020801704c6098401283bb0772001600281ed000d01361da80ea80832444070818f01d5005e0268151010a4aec075819b03462f140ae806b06c2527c00b833f000e290c66b9282802f01340ae815100d6527c00b8085257603ac0cd81a3178a010453781a500e20a8c94183470776290c0ca91e91b7a0f1a038c007009a054404292bb01d60574035949f0336068c5e282df032a01c400b80f280e301340a8806b14de034a035c04d034a05440cd81a3178a29bc0428041257603ac00b80710e820d7c035827304d601dc0ae814f21fa0fac0038005032a10f4563807902ce312470f955280f3001c15e8a050a261c341c885bb16d101de19e90fc80e30134042806b04e606940a88a6f257603ac0df86150e8e068c0208071003e022c03d4071878e361c25c406b809a054404292bb077603aa026c04d01d601ac0e483b480d7046c026c077009a005c03c806b05a20cba035c07700e201ac026801700f74eec0a7894f035a554c9714079ab3209741b1407780d601dc8728d2d06c501de035804d002e01dc1dc81b100f204b44784079832a458465480cb29f60d8c22580f280ef013403b800716e60ce40358a6f195209cc1dc81b1025e01e49dd83690e7e1d0413590b3262501e60358ca914de013403b800706720ee40d8812f077609cc16f9161002e053c2e980d9018212cc6cd84310a6206b497180bf048249e203bc2a325060d1c17b876280e30974139406b887a1c22026c04d067e1dec03581c917e501ae026833f0ef6001c19e876f012e32a4035827307720a0c045825d001a04a434094fb158e193c0e98a050a2601c45148a2723ea28ba038c2bd0e7626f45b3820519bd01ae19f8007067a1dbc045836301961a02026c76f07c2046a012cbe305c2001a00bc6dd0eda172a009cb6909a2) (ReplayFast.packedGroup 6 0x431c1e9404b84e608c40a789ab0016363c0ed87bd102634c401040478112334a01dc025003e005415188df003e00de9228020802b002c003801501360b1486e40319c8a00c475a40358016438c8a7836a8067391475a8da71cf100c68c28e788043002c0534015857201da009d08501323c22005c403004246fc00582a3029e005400984070065004e01091bf006e00c401091bf029e004c203807c806300848df8015080e3b5a009c015010e008401d91bf00160a8c8d0910f0f761fdc0098277075e101c3f682d521221bdc87a839c802700540438031004243e402a91bf00d2097c009801b052a027c03987ed002200ac53a83710619004e00a80870062097c005802121f2016c8df814f04da101c3f6845f17de0b5408890910dee004a018c021237e002c151801519a609e4139825111263dd404592e28043002c151814f2342005492b803100420b8416f89ab052a117c3e583b9075e00d40358c85030e05349bc8d830386334c12887bb0f72083c1a687f7140a0c2401c83970dee2c1c1f88ffa80733bf44498fe8806b00c401a8037880e01ba01ac015029e002c1518031004200d41708295075e101c4d5808726f21eec3fb90871a6a1abc03e403580ca16d4848948b1e3e3b5c03e86a70dee25a49da40218062005400582a3029e24f400f802129161fb469a8ed700fa014414a8bef05a2443c1d787bb0fee0e741ca86eb069a36ec00f8ed7291637dc7ba937f07a608b2010c14f003e5184018801500160a8c034806b26f21ef43c3803500423db48428f09006e01cc09b8100806f007c1688187202637dc7fb403580d600c4005801500d2080c039829517de0ee43c2818719a60af42dd805900d6095c8618ac5047100c600582a3029e0054018801f006601ac922403380a24912018c00b0546053c00a8065095201ac018400b800e002c019840305ca226a019c40305ca007c005800700d200cc039820317b100ce00f800b000e46843508ca700660b143394033817a089a005c00703ae07648d0801500d2002c15c82c5055a01cc14a83b905ca0d5400f8033006e05b401a80cb1656018c4784037809a2b1a019c45f079e053c8d0893d190a01646518ca708663b1c7a28e11101e0fc4795825b011e498c500922f232a07ba005c2e5079e001c0e980690016089c15f82cb056601cc019802103f200dc1fe82950772117c49e80391f22321412d8a011a2a0a5a01cc2950772468493580350196049c1ad835d16562d7449d81b1257e4ffa01bd2830f5e5232019c295000e007c1ff808b2506049c478400b844e001c019816103a6005403482bf05960acc03982951a0a255c0a983cf000e053c8d080371e0a0194aa38dcd001500de1e7814f24d654bc7758d85201a56140054033800e074c00a803319a64e22019c069022d00560348039002a01cc0a180530462091c02b801f052a1e5c6a983b9008e015402d80b1087a10e4a308427006600dc1ea924510160a8c3ba84510096089c0108d6b0b320acc0fc83e91f22159c64a404b901e21cc15182c500da012c04081f90df63c8a036c06d03f23dfa040c8fd1bf63cca019c01500d201cc0298057003e0a543cb8d53087a10e405880550772091c0a1803900de3ee403e8f750df600cc00384510d4100ce0a1807d28c20a8c16a80331e3d01be201948a80973cd40258f7280af1e5c02d8055002a01a403982950772014c12380390162015c00384512506100c0938567033a23c202bc01500d201cc14a805301621e5c02a83b9048e36bc03480730f960a5419f879700b6015c16f8a7d096e23c2029c01500d201cc49e803904f209cc0c791610772005c0b091a10f2e34e46a9831d008e016c0bb806f067e014c0408125088223c2040c279067e0a8c0a1801f05a210e4a30808103aa02ac1208093094623c2055c021044e522c0cf81f918fe035c7c84093a8c201f41ea880b0eea024c7e68d5f1f81024e0fc911721150206922801329163ee437d807da77a4212037c79700b6015c00381d3031500562038203061e01a40a791a10f2e354c02a86530042090415c8007002a01bc03e80df0d8e08a4a608221060a091c049407d861e0c04066826d001201f493d816304d101be187879700aa354c203820300420ae40038015127a00e4a85821111e10056187801b04ee198c199833106321d1c00a86f914c901b60038073028601b46a98027058a0ab41638e5d1d16036c155406d8286001c73794a123420b140628f2680970204405880f21a621cc10b83791bf5011602281968063101c028400980da00340048b9700622902004c27700da01bc51d8a3d001a1dbc0558009124614548f98855105a012c03484bf147228d4349894909d21b0419f83df14be19e2025c06f147a002451d89230a2a47cc42d87910096449c51a406f9246133413b806d001201bc05f8073067e001c49180fd067a06f45bb811f2b421e8c3c89127170102fe18f80bf00622dda05fc27700da02aca85406d80da24dc5ca40ab801201b42da80a1173228fc0378b950e1e2e0a004c9c300620022036c06d0592132c491406d80da16ec05584d100121c3c51a40ab9476270c4898b8080fb09ec19b827e80db28f42688b9280cf3c940fb8e5a809b07e478c404b838a07040044031899a248a015c02b006205cc0bc82470099)))) (q (q (ReplayFast.packedGroup 6 0x9e127802d000e075c0ec800b009a0ab420483df29e2015ca3b946707aa202c40b80270013082c000800b0012489c54e8415202e3e540ff8e86806f496c06389e6805b001c200804d00062f341a583bb052100460ca87572505003e000800b000e0214008801f21ba00b4100800e805b002c1018205005900ce16a858f006635b40b28075072a0e741a686eb280e364a01ac1f7152500c60008ac7040a0012013c26d069500961028ac6802f002ca3b820d01760b6c86440118016009c15c802c801f0ab480140058002002c01382c5055a393a001c001058e08ba000c0010c8200140014001800a000426080010802001400383550099000e00092ff00062f32002c00508720002002c2a300021004005801704e609e41d7800f02860b3c16883b90776425c0e68015009a076c3dd87f7004a061c1318261000a0d348f28395072e253c0084025839a002c84b80150061003e0a7827304a20a8c200800b1f42056c089800e802f0a8c0008401001608c400b83af04da053c01282cf05a2053484b81cd0063076c02680330176519c3dd81651a31009600b826d004a002c00084011f4200ae8e488f0804b000400584011f421dbc8be950b1b6d005e118800b002e0b3c84b82a305a200042008143039a076c3dd886b049e0324026820d006651dca338e0d024234ac735827704be0864005800100560d2417c8025085a13540e7843309e213d4356402b8002002c19d933508521ab2012c2d10016000420081430176083413b825d039a0b3c3b8802506920a3c17b80e9011a02e427986ac804b0a8c351865f1591005e13b80010802002c7d08437020d004669381690dee1622007c011001e010a008c00b0406080473e88931d81003e005815b040a413c4498fe28003004400381d30022001c007801f0002002c00b804f0062096c15380250056187407580e319a500c60078017009e0044003801f000200c401a87190cf603749dd8007006200d40a7800b069609b49d091a521d614ec04a817b19dd005e008800f0002022c01b8017001e022c13c80010022042c083801f004a0394058909a806f0044007808b04f2042c003801f006200d438c8d2d024500d6005807e8063002c57782c700bd005e11b819106b10046007801f0002002c0088143059e00c4118806b0272187c19c83b907760124027825d04be18ec06081250362088c00b80448063003c00f8011059e01941518001006e011c01a8187238642b41a684a90016050c4d5813b0f6e434c3de8251069209b49d0801700f600c450280a306122c1c01c86f724561622025c00b1d6207dc7db4035801e007c00582a300220b3c03284a919de00ec0a189ab02761ee443987bb10d600d2023c00b001e007c008814313560a8c167813b0f7621ac03280010d461afc2df84a9008e098c29f819104e1011e005803b19de313c01f40378016003c00f8011028626ac15182cf02761ee443987bb10d6019417a84a9007633bc01ac717007d004600585350002002c075800f003e0b8401a80110056013c34c8219008d00d6000800b01d609b4007801f05c20a8c1458011005600dc030803518ee017a01bc01b001600dc10081a70cce342201bc0270ada00b2007c00f002b053c035800b0821003e000800b002a00dc003804b04f20ee41dd804d001e014c86d832304c629da029c007058a0d5403c8032801f00dc003804d058a0b1c00a804b04f20ee40a1800104a2002c17a800f28ee015c019820d0f521dec37985c928ce0d341338212809700dc00a800104da012a026c00b0165012e00381430002002c1a082f5289e0b1453b803301ca1bcc062856e8067002c0264013801600cc1028012806f005416782d100ca002c15184a900ae45142044015801603ac000826d006e0054072828900961bcc10c824f014a426a025c0070036002c192802d21ba0b1c0414049801605f40fb8c48801f09743ec40018002003c0a1805301ca012438c80c514990126000800f00a609dc11a83bb000e012402580550626024202bc05703ee03d202bc00b100501560058a768093542c0244053801e09dc11a827304620004003800b00a6007c1aa889b044e4844acb4053801e09dc11a8001000e0146005804b058a013603382051435012e005944e8033002c677803b0d5e00fa000c00f12e6050c15182d1059e09cc1188277075e0ce411a8019009e002c4d5813b0f761fdc43583b908c600241d28065095233bc01d803f11620a4c37b862b0c5218b41cb839d0cc20d340da81450ebe4cd421580011b363da405a813101a900fe0058eb503ee3ef201dc00b12c5006600589ab02761eec3fb886b08c6513ca3b80bb041a0e5c1a69335091212a4149866128a2304a007c00f0076006401f403b804a007c00a400f801e09cc13b81c90076012c170802b046200de15180368097002c327864100be35240a881348077003c13b87e91bd5003e007801f007d003e01d800f04ee053c005803f0116013c8aa80dd06524e8408c8327245a51ec02f86f715dd00fe0058d8a801f00ec1698089007e09dc139814f00760b4c4d582a3075e08c40058d8f03b61eec3fb800f2322022c0278721069a002ca3d805f01862bba007c03f0076002c7d081eb001e50fa01fc27700760a8c16983eb009600fca1f404b84ee09cc025808b1c52) (ReplayFast.packedGroup 5 0x1341dd83b9000e000c1ee83db001e003433f87b304ca098c2508050801f001c200804d00060eec5e6832f0c7a1ecc1588263022a0142004c001046200240088085003e003c151924508720082008c0090162091c11880010016005c21c801105460cec922801b032a0b7c015896521f9006e19d800b0033191c02b4011801200040038011001202c400b82470872001c0eb800d012e002c204804d087a0f7c00c826d003626b45da838507062c8452d8b04802f0c3c00480af016202a412382310002005c00e82a3248a009c2da819505be26ac01581dd00c200b4136801b04de0d245da82e303c6082426b80230052069c0738158805b060413b402b8002002c36b803f111200ec04e8cee804f08c400e82a3248a005c00480af016202a4123804d00ae009c136826106920b8c0f180230396518492280010016110c077846304b2081480990851fee092c83e4027802e08c400e82a3248a015c005865c803b002405880010016001c00e8195000603fc94181f712da2a4c2d3805d1b51007600381d7002e002405780a9048e0004005803112da102421e801904da0d0c0dc81a1006d00660059183099e1ea4a3b80572ac6123c18b4017887200260008009010a007c038824f0016005c7d080b704ee1fa44a189f2802f00040048085003e093c0058fa1016e00aa004c23100160024151924500321a8c4b9824f020e086412f821d002e363c01d803f00ae0a842be819502d61eec677862710d64eba00bc33f001a1a8c151823100161004a27947728ce00bc88787b910e6005c16a8ca504fa1a6a00cc23100120a8c92280010016093c0c380271b1e00fc02b88890542065402787b70f760b7c3eb87f700320d241719321050e465c0254019830e00fc01d800b00ae065467786f7009e09141518231075e0ce400c839702c20d3400e40278012093c0c382310002002c20083dd07b6519c013826d043608740688348804f0a8c0058187080251dc88787b910e61eec3fb87bd0f0e513c13b83af07720eec01680bb004e05841ce402d88020a8c019402780161004a3b857d289e0a8c00082df017617541cb85f103560d342e28b5080130c3c000800b000e009c016824f001a002413681070432006c01c8195000600d407f403980160134204836d070a0f7c61389df138230ea004c027049e00b400381d703b2000400582770142250c026840914020ab41ef805728ee519c1ea8823001100b60138007000210041ed824f001a013400186bb0cfe18f43d9825f04ee250c1fc8db700a1009e00380010016093c0138195048a000c07f928303ee25b454985a7020e33ac6d0924d0231)) (q (ReplayFast.packedGroup 3 0x44112846a802326ac005924503b600fc01d802b19de1eec37b87f7073a0e5c0b0834d06f5003e151800b1b1e518400a81db248a1edc02b90d3030e004a001c00b001a363c004827304a2000400381d9001e0654001848501fe42a41ea81f710162a4c869825b00220ad47f8850120f10046000803d201a05547ea400f800e0764006800904f209cc000800b009a0ab400889430812003c85987248023001c02682ad0012074c15e81d904e6002c00782050b7610244dd80ad07be1bbc5a6400f8016363c00090131d123bb480e83d503ee203c7cb83f104b63f5a006c00904f2100400a8273001a0cfc971400d8802) (q (ReplayFast.packedGroup 1 0xb7c0ca8015248a0062002c001250600140ca80248007002413c83af04e60944000800d00060a8c19f800f032a38a416f801100d64b8a008c00b1b1e) (ReplayFast.packedGroup 0 0x14f00160024075800904f200040058003008210e400280070672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33831 : (runProg 6 (evenMask 217) (s33831,get4 s33831 0) p33831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7568,(R u1 Z3 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R (R Z4899 u72 72) u112 112),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5625 u103 103) u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 Z2799 102),Z6599,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,Z7763,(R u1 Z213 1)⟩,⟨Z1242,(R (R Z5008 u76 76) u112 112),Z1242,Z1242⟩,⟨(R u44 Z2140 44),(R Z5846 u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3017 u106 106),Z6806,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z480,(R Z4158 u103 103),Z480,Z480⟩,⟨Z1382,(R (R Z5165 u103 103) u106 106),Z1382,Z1382⟩,⟨Z2344,Z6052,Z2344,Z2344⟩,⟨Z3200,(R Z6989 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z718 u94 94),(R Z4716 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1511,(R (R Z5484 u103 103) u112 112),Z1511,Z1511⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6344,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7632,(R u65 Z31 65)⟩,⟨Z1058,(R Z4941 u76 76),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5661,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6672,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3875,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1287,(R (R Z5043 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2156,(R Z5864 u112 112),Z2156,Z2156⟩,⟨Z3068,(R Z6829 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4374,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1403 20),(R Z5191 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2371,Z6092,Z2371,Z2371⟩,⟨(R Z3229 u94 94),Z7062,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5515,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6456,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z7340,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7666,(R u65 Z68 65)⟩,⟨(R u18 Z1094 18),(R Z4965 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u102 Z1967 102),(R Z5732 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),Z6719,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4018 u72 72) u103 103),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1303 18),Z5083,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2245 44),Z5960,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3118 u108 108),Z6881,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z618,(R Z4482 u103 103),Z618,Z618⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5366 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u44 Z2467 44),Z6136,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3254 127),Z7101,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4806 u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6519 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3510,Z7368,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7697 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R Z4987 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R (R Z5821 u103 103) u106 106),Z2102,Z2102⟩,⟨Z2988,Z6764,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4096 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5116,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2303,Z6007,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z6935 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4650 u106 106),Z671,Z671⟩,⟨Z1493,Z5411,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z6252 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z7124 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4852 u72 72) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1783,(R Z5577 u112 112),Z1783,Z1783⟩,⟨Z2753,Z6556,Z2753,Z2753⟩,⟨Z3564,Z7430,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7584 u94 94),(R u1 Z9 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4908 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5634 u106 106) u112 112),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2811 63),Z6616,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,Z7768,(R u65 Z227 65)⟩,⟨(R Z1260 u17 17),(R (R (R Z5029 u76 76) u103 103) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2144,(R (R Z5850 u106 106) u120 120),Z2144,Z2144⟩,⟨(R u63 Z3036 63),Z6815,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z484,(R Z4174 u112 112),Z484,Z484⟩,⟨Z1390,(R Z5173 u106 106),Z1390,Z1390⟩,⟨Z2349,(R Z6060 u94 94),Z2349,Z2349⟩,⟨Z3208,Z6998,Z3208,Z3208⟩⟩,⟨⟨(R Z722 u94 94),Z4730,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1515,(R (R Z5491 u106 106) u120 120),Z1515,Z1515⟩,⟨(R u113 Z2570 113),Z6411,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7297,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3666,(R Z7637 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1071,(R (R Z4948 u76 76) u112 112),Z1071,Z1071⟩,⟨(R u102 Z1955 102),(R Z5687 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2914 49),Z6696,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3880,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1291,(R (R Z5047 u76 76) u112 112),Z1291,Z1291⟩,⟨(R u44 Z2193 44),(R (R Z5870 u112 112) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3086,(R Z6835 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4406 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,Z5328,Z1407,Z1407⟩,⟨(R u102 Z2382 102),Z6107,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z7067,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4754 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5520,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7344 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7682,(R u1 Z91 1)⟩,⟨(R u88 Z1106 88),(R (R Z4971 u76 76) u103 103),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u102 Z1975 102),(R Z5736 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2956 113),Z6728,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4038 u72 72) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R Z5095 u106 106),Z1307,Z1307⟩,⟨(R u44 Z2252 44),Z5980,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3122 u108 108),Z6889,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4510,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5372,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7107 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4815 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6527 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7392,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7719 u94 94),Z141⟩,⟨Z1168,(R Z4991 u76 76),Z1168,Z1168⟩,⟨Z2108,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2108,Z2108⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R Z5131 u106 106),Z1350,Z1350⟩,⟨Z2317,Z6019,Z2317,Z2317⟩,⟨Z3175,Z6959,Z3175,Z3175⟩⟩,⟨⟨Z690,(R (R Z4660 u106 106) u112 112),Z690,Z690⟩,⟨(R Z1497 u94 94),Z5417,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z6264,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z7131,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z963,(R (R (R Z4879 u72 72) u103 103) u112 112),Z963,Z963⟩,⟨(R Z1789 u36 36),(R Z5582 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),Z6567,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7434 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7589,(R u65 Z20 65)⟩,⟨Z1038,(R Z4915 u76 76),Z1038,Z1038⟩,⟨(R Z1892 u38 38),(R (R Z5647 u112 112) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7850,(R u65 Z238 65)⟩,⟨Z1268,(R (R Z5035 u76 76) u103 103),Z1268,Z1268⟩,⟨(R u44 Z2148 44),(R Z5854 u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),Z6819,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4266,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,(R Z5177 u106 106),Z1395,Z1395⟩,⟨Z2355,Z6068,Z2355,Z2355⟩,⟨Z3215,Z7032,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4737 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨(R Z2593 u82 82),Z6428,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,(R Z7321 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7642 u94 94),(R u1 Z42 1)⟩,⟨Z1076,(R Z4952 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1959 102),(R Z5692 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2926 49),Z6704,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3886,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1295,(R (R Z5053 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2230,(R Z5910 u94 94),Z2230,Z2230⟩,⟨Z3093,Z6842,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z569 44),Z4422,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u20 Z1411 20),Z5335,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6120,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),Z7072,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4764 u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),Z5527,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),Z6488,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7350 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7686,(R u1 Z103 1)⟩,⟨Z1129,(R (R Z4975 u76 76) u112 112),Z1129,Z1129⟩,⟨(R Z1999 u40 40),(R (R Z5747 u112 112) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2972,Z6736,Z2972,Z2972⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4058 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,(R Z5107 u103 103),Z1318,Z1318⟩,⟨(R u44 Z2261 44),(R Z5987 u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3128 63),Z6900,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4542 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1455,(R Z5398 u106 106),Z1455,Z1455⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6160,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3262 127),Z7112,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4822 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5566 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R Z6532 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,Z7397,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3810,(R Z7728 u94 94),(R Z163 u36 36)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z4998 u76 76) u112 112),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R Z2130 u106 106),(R Z5838 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3004,Z6778,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨Z2327,Z6027,Z2327,Z2327⟩,⟨Z3191,(R Z6971 u94 94),Z3191,Z3191⟩⟩,⟨⟨Z695,(R Z4678 u112 112),Z695,Z695⟩,⟨Z1503,(R Z5427 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6284,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7136,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4886 u72 72) u106 106) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1801 100),Z5586,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2778 u38 38),Z6579,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7443 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7611,(R u65 Z25 65)⟩,⟨Z1051,(R Z4919 u76 76),Z1051,Z1051⟩,⟨Z1897,(R Z5656 u106 106),Z1897,Z1897⟩,⟨Z2860,Z6660,Z2860,Z2860⟩⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1282,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1282,Z1282⟩,⟨(R u44 Z2152 44),(R Z5858 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),Z6825,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4310,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u20 Z1399 20),Z5186,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨(R Z3225 u94 94),Z7055,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1524,(R Z5506 u120 120),Z1524,Z1524⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7331,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,Z7649,(R u65 Z62 65)⟩,⟨Z1084,(R Z4960 u76 76),Z1084,Z1084⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5704 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2932 49),Z6712,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1299 18),Z5074,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2238 u108 108),Z5942,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,Z6857,Z3108,Z3108⟩⟩,⟨⟨(R u44 Z583 44),(R Z4458 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1421,Z5341,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7081,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4792 u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z5531,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2660 20),(R Z6499 u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3491,Z7358,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7693 u94 94),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R Z4979 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R (R Z5817 u103 103) u106 106),Z2083,Z2083⟩,⟨Z2983,Z6744,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5111 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5995,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3152 127),Z6928,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4634 u103 103) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,(R Z5402 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6236,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R Z4836 u72 72),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R Z1737 u38 38),(R Z5570 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,Z7422,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R Z7732 u94 94),(R u1 Z199 1)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R Z5004 u76 76) u103 103),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2135,(R Z5842 u106 106),Z2135,Z2135⟩,⟨Z3013,Z6783,Z3013,Z3013⟩⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,⟨Z1371,(R Z5144 u112 112),Z1371,Z1371⟩,⟨Z2338,Z6039,Z2338,Z2338⟩,⟨Z3196,Z6980,Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4694 u112 112),Z708,Z708⟩,⟨Z1507,Z5441,Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6312,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z7162,Z3323,Z3323⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z4892 u72 72),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u100 Z1848 100),(R Z5601 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2789 102),Z6591,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3604,Z7451,Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7575,(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R Z4900 u72 72) u112 112),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5628 u103 103) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2801 u120 120),Z6600,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7765,(R u65 Z221 65)⟩,⟨Z1247,(R (R Z5009 u76 76) u120 120),Z1247,Z1247⟩,⟨Z2141,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2141,Z2141⟩,⟨Z3018,(R Z6807 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4162 u106 106),Z481,Z481⟩,⟨Z1387,(R (R Z5168 u103 103) u112 112),Z1387,Z1387⟩,⟨Z2345,Z6055,Z2345,Z2345⟩,⟨Z3201,(R Z6990 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z719,(R Z4718 u112 112),Z719,Z719⟩,⟨Z1512,(R Z5486 u103 103),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6404,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3372,Z7172,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7633 u94 94),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z4945 u76 76) u106 106),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5662,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6691,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3877,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1288,(R (R Z5044 u76 76) u120 120),Z1288,Z1288⟩,⟨Z2189,(R Z5865 u112 112),Z2189,Z2189⟩,⟨Z3071,(R Z6830 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4390 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨(R Z2372 u38 38),Z6095,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3232 63),Z7064,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5517 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6459,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,Z7341,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,Z7674,(R u65 Z70 65)⟩,⟨(R u18 Z1095 18),(R Z4966 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u102 Z1968 102),(R Z5733 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R Z6720 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4022 u72 72) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,(R Z5084 u112 112),Z1304,Z1304⟩,⟨(R u44 Z2246 44),Z5968,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3119,Z6882,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z619 15),(R Z4498 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1442 u84 84),Z5367,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2478 u40 40),Z6139,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4809 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6520 u94 94),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3517,Z7371,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z7701 u94 94),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R Z4988 u76 76) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,(R (R Z5822 u103 103) u106 106),Z2104,Z2104⟩,⟨Z2989,Z6766,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5120 u106 106),Z1341,Z1341⟩,⟨Z2304,Z6008,Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z6942,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,(R Z4652 u106 106),Z678,Z678⟩,⟨(R Z1494 u94 94),(R (R Z5412 u112 112) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6255,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7125 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z960,(R (R Z4855 u72 72) u112 112),Z960,Z960⟩,⟨(R Z1786 u36 36),Z5579,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2757,Z6559,Z2757,Z2757⟩,⟨Z3566,Z7431,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7585 u94 94),(R u1 Z12 1)⟩,⟨Z1023,(R Z4909 u76 76),Z1023,Z1023⟩,⟨Z1871,(R (R Z5635 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6619,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7794,(R u65 Z232 65)⟩,⟨Z1262,(R (R Z5030 u76 76) u103 103),Z1262,Z1262⟩,⟨Z2145,(R (R Z5851 u106 106) u120 120),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6816,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z485,(R Z4178 u120 120),Z485,Z485⟩,⟨Z1392,(R (R Z5174 u106 106) u112 112),Z1392,Z1392⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨Z3209,Z6999,Z3209,Z3209⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4733 u72 72) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1516,(R Z5492 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2572 113),Z6412,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z7303,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z7639 u94 94),(R u1 Z39 1)⟩,⟨Z1072,(R (R Z4949 u76 76) u120 120),Z1072,Z1072⟩,⟨(R u102 Z1956 102),(R Z5688 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2917 49),Z6699,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1292,(R Z5050 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2197 44),(R Z5871 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3087 44),(R Z6836 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1408 20),Z5329,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u102 Z2383 102),Z6108,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z7069,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4756 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5521,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6480,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7345 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7683,(R u1 Z92 1)⟩,⟨Z1112,(R (R Z4972 u76 76) u106 106),Z1112,Z1112⟩,⟨Z1989,(R Z5737 u106 106),Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6729,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,(R Z4042 u72 72),Z364,Z364⟩,⟨(R u18 Z1308 18),Z5102,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2254 44),Z5981,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3123 u108 108),(R Z6890 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5390 u103 103) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z7108,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4818 u72 72) u103 103),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5562 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6528 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7394,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3792,(R Z7720 u94 94),(R u20 Z147 20)⟩,⟨Z1181,(R (R Z4995 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2109,(R (R Z5833 u103 103) u112 112),Z2109,Z2109⟩,⟨Z2995,Z6775,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4108 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z5132,Z1351,Z1351⟩,⟨Z2318,Z6020,Z2318,Z2318⟩,⟨Z3177,(R Z6960 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z691,(R (R Z4662 u106 106) u120 120),Z691,Z691⟩,⟨Z1499,Z5418,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7133,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4883 u72 72) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z5583 u112 112),Z1791,Z1791⟩,⟨Z2775,Z6568,Z2775,Z2775⟩,⟨Z3589,(R Z7440 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7594,(R u65 Z21 65)⟩,⟨(R Z1045 u17 17),(R Z4916 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1893 u38 38),(R Z5648 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),Z6627,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3855,Z7852,(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5036 u76 76) u106 106),Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z5855,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),Z6820,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4282 u103 103),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R Z5179 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2358,Z6071,Z2358,Z2358⟩,⟨Z3217,Z7033,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4738 u72 72) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,(R (R Z5503 u112 112) u120 120),Z1520,Z1520⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3397,Z7322,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3688,Z7644,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1081 18),(R Z4953 u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1960 102),(R Z5694 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2927 49),Z6707,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3959 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u18 Z1296 18),(R (R Z5054 u76 76) u120 120),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2231,Z5918,Z2231,Z2231⟩,⟨Z3099,Z6845,Z3099,Z3099⟩⟩,⟨⟨(R u44 Z578 44),(R Z4438 u103 103),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u20 Z1412 20),(R Z5336 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2401,Z6123,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7074,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,(R Z4767 u72 72),Z758,Z758⟩,⟨Z1629,(R Z5528 u112 112),Z1629,Z1629⟩,⟨Z2645,Z6492,Z2645,Z2645⟩,⟨Z3465,(R Z7351 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7687,(R u1 Z104 1)⟩,⟨Z1145,(R (R Z4976 u76 76) u120 120),Z1145,Z1145⟩,⟨(R Z2001 u40 40),(R Z5748 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,(R Z6737 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4062 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R Z5108 u106 106),Z1324,Z1324⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5988 u94 94),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3137 63),Z6920,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4550,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R (R Z5399 u106 106) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z7114,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z4824 u72 72),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5567 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,Z7411,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3813,(R Z7729 u94 94),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R Z4999 u76 76) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2131 u106 106),(R (R Z5839 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3006,Z6780,Z3006,Z3006⟩⟩,⟨⟨Z459,(R Z4116 u76 76),Z459,Z459⟩,⟨Z1366,(R Z5141 u106 106),Z1366,Z1366⟩,⟨Z2328,Z6028,Z2328,Z2328⟩,⟨Z3193,Z6972,Z3193,Z3193⟩⟩,⟨⟨Z702,(R Z4680 u112 112),Z702,Z702⟩,⟨Z1504,Z5429,Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨Z969,(R (R Z4887 u72 72) u106 106),Z969,Z969⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2779 u38 38),Z6580,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3596,Z7447,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7629,(R u65 Z26 65)⟩,⟨Z1052,(R Z4920 u76 76),Z1052,Z1052⟩,⟨(R u102 Z1905 102),Z5657,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2870,Z6663,Z2870,Z2870⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1283,(R (R Z5040 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2153,(R Z5859 u112 112),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6826,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4342 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5187 u112 112) u120 120),Z1400,Z1400⟩,⟨Z2367,Z6087,Z2367,Z2367⟩,⟨(R Z3226 u94 94),Z7056,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,Z5510,Z1525,Z1525⟩,⟨(R u49 Z2606 49),Z6448,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3418,(R Z7332 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,Z7650,(R u65 Z63 65)⟩,⟨Z1085,(R (R Z4962 u76 76) u112 112),Z1085,Z1085⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5706 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3998 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,Z5076,Z1300,Z1300⟩,⟨(R Z2240 u108 108),Z5955,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3110,Z6873,Z3110,Z3110⟩⟩,⟨⟨(R u44 Z584 44),Z4462,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z7095,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4797 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u88 Z1650 88),(R Z5535 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u20 Z2665 20),(R Z6500 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3493,Z7359,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7694 u94 94),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R Z4980 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2084,(R (R Z5818 u103 103) u106 106),Z2084,Z2084⟩,⟨Z2984,Z6745,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z421 1),(R Z4078 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1337 u94 94),(R Z5112 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6929,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4638 u103 103) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R Z5404 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6243,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z7118 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4838 u72 72),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5571 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2744 113),Z6547,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7423 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3826,Z7755,(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5005 u76 76) u106 106),Z1235,Z1235⟩,⟨(R u44 Z2137 44),(R (R Z5843 u106 106) u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3014 u106 106),Z6785,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨Z1375,(R Z5145 u120 120),Z1375,Z1375⟩,⟨Z2340,Z6040,Z2340,Z2340⟩,⟨Z3197,Z6981,Z3197,Z3197⟩⟩,⟨⟨Z710,(R Z4698 u120 120),Z710,Z710⟩,⟨Z1508,(R Z5457 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6315,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7168,Z3324,Z3324⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4894 u72 72) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5604 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2796 102),Z6592,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z7452,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7577,(R u1 Z5 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4905 u76 76),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u100 Z1860 100),(R Z5632 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2806,Z6608,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3831,Z7766,(R u65 Z225 65)⟩,⟨Z1248,(R Z5010 u76 76),Z1248,Z1248⟩,⟨Z2142,(R (R Z5848 u106 106) u112 112),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z6808,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,Z4166,Z482,Z482⟩,⟨Z1388,(R Z5171 u103 103),Z1388,Z1388⟩,⟨Z2347,Z6056,Z2347,Z2347⟩,⟨Z3202,(R Z6991 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R Z720 u94 94),(R Z4722 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1513,(R Z5489 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2568 113),(R Z6405 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,Z7294,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7634 u94 94),Z35⟩,⟨Z1064,(R Z4946 u76 76),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5683 u103 103) u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6692,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1289,(R Z5045 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2191 44),(R Z5867 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3079 44),(R Z6831 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4391 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),Z5316,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2373 u38 38),Z6099,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3234 63),Z7065,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4749 u72 72) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5518 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6460,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7342,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,Z7676,(R Z87 u82 82)⟩,⟨Z1096,(R Z4967 u76 76),Z1096,Z1096⟩,⟨(R u102 Z1969 102),(R (R Z5734 u106 106) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),Z6721,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4030 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1305 18),Z5086,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2248 44),Z5972,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3120 u108 108),Z6883,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1443 u76 76),Z5368,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z7105,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4813 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6521 u94 94),Z2700,Z2700⟩,⟨Z3521,Z7385,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7702 u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),(R Z4989 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,(R (R Z5824 u103 103) u112 112),Z2105,Z2105⟩,⟨Z2990,Z6767,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5123 u112 112),Z1343,Z1343⟩,⟨Z2312,Z6015,Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6943,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,(R Z4654 u106 106),Z688,Z688⟩,⟨(R Z1495 u94 94),(R Z5413 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7126 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z961,(R Z4857 u72 72),Z961,Z961⟩,⟨(R Z1787 u36 36),Z5580,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2766,Z6560,Z2766,Z2766⟩,⟨Z3572,Z7432,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3633,(R Z7586 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨Z1025,(R Z4910 u76 76),Z1025,Z1025⟩,⟨Z1885,(R Z5637 u106 106),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6620,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7839,(R u65 Z233 65)⟩,⟨Z1264,(R (R (R Z5032 u76 76) u103 103) u112 112),Z1264,Z1264⟩,⟨Z2146,(R Z5852 u106 106),Z2146,Z2146⟩,⟨Z3042,Z6817,Z3042,Z3042⟩⟩,⟨⟨Z491,Z4182,Z491,Z491⟩,⟨Z1393,(R (R Z5175 u106 106) u120 120),Z1393,Z1393⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨Z3211,Z7000,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4735 u72 72) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1517,(R Z5493 u106 106),Z1517,Z1517⟩,⟨(R u113 Z2573 113),Z6416,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z7304,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z7640 u94 94),(R u1 Z40 1)⟩,⟨Z1074,(R Z4950 u76 76),Z1074,Z1074⟩,⟨(R u102 Z1957 102),(R (R Z5689 u106 106) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3884,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u18 Z1293 18),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2198 44),(R Z5872 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3088 44),(R Z6837 u94 94),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4418,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1409 20),(R Z5332 u103 103),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2384,Z6112,Z2384,Z2384⟩,⟨(R u63 Z3240 63),Z7070,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4757 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5525 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6483,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z7347 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,Z7684,(R u1 Z100 1)⟩,⟨(R u88 Z1118 88),(R Z4973 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1990,(R Z5739 u112 112),Z1990,Z1990⟩,⟨Z2961,Z6732,Z2961,Z2961⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4046 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1311,Z5103,Z1311,Z1311⟩,⟨(R u44 Z2255 44),Z5984,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,Z6891,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4526 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,(R Z5395 u103 103),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7109,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4819 u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6529 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z7395,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3794,(R Z7722 u94 94),(R u20 Z153 20)⟩,⟨(R u88 Z1210 88),(R Z4996 u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2121,(R (R Z5834 u103 103) u112 112),Z2121,Z2121⟩,⟨Z2998,Z6776,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4110 u76 76) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R Z5134 u112 112),Z1357,Z1357⟩,⟨Z2319,Z6023,Z2319,Z2319⟩,⟨Z3182,Z6968,Z3182,Z3182⟩⟩,⟨⟨Z693,(R Z4666 u106 106),Z693,Z693⟩,⟨Z1501,(R Z5423 u103 103),Z1501,Z1501⟩,⟨(R u113 Z2538 113),Z6280,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z7134,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4884 u72 72) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1799 100),(R Z5584 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2776 u38 38),Z6571,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,(R Z7441 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7596,(R u65 Z22 65)⟩,⟨(R Z1046 u17 17),(R (R Z4917 u76 76) u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1894 u38 38),(R Z5649 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6628,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1274,(R (R Z5037 u76 76) u106 106),Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z5856,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),Z6821,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4298 u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1397,(R Z5183 u112 112),Z1397,Z1397⟩,⟨Z2360,Z6072,Z2360,Z2360⟩,⟨Z3220,Z7034,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4739 u72 72) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1521,(R Z5504 u112 112),Z1521,Z1521⟩,⟨(R u49 Z2596 49),Z6440,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,Z7324,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,Z7646,(R u1 Z44 1)⟩,⟨(R u18 Z1082 18),(R (R Z4958 u76 76) u103 103),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5698 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2929 49),Z6708,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,(R (R Z3974 u72 72) u76 76),Z300,Z300⟩,⟨(R u18 Z1297 18),(R (R Z5055 u76 76) u120 120),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2236 u108 108),Z5922,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,Z6846,Z3101,Z3101⟩⟩,⟨⟨(R u44 Z580 44),Z4450,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1413,Z5338,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6124,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7079,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4785 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R Z5529 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,(R Z6495 u94 94),Z2647,Z2647⟩,⟨Z3467,(R Z7352 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7689 u94 94),(R u65 Z115 65)⟩,⟨(R Z1151 u24 24),(R Z4977 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2002 u40 40),(R Z5749 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,Z6738,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4066 u76 76),Z406,Z406⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5991,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3140 63),(R Z6921 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4622 u103 103) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R (R Z5400 u106 106) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6166,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z7115,Z3264,Z3264⟩⟩,⟨⟨(R u20 (R u18 Z876 18) 20),(R Z4825 u72 72),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5568 u106 106) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7412 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3816,(R Z7730 u94 94),Z194⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R Z5000 u76 76),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨(R Z2133 u106 106),(R (R Z5840 u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3009,Z6781,Z3009,Z3009⟩⟩,⟨⟨Z462,(R Z4118 u76 76),Z462,Z462⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨Z3194,Z6978,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4686,Z704,Z704⟩,⟨Z1505,Z5430,Z1505,Z1505⟩,⟨(R u49 Z2544 49),Z6292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z4888 u72 72) u106 106),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5591 u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u102 Z2787 102),Z6587,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3601,Z7449,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7630,(R u65 Z28 65)⟩,⟨Z1053,(R Z4938 u76 76),Z1053,Z1053⟩,⟨(R u102 Z1906 102),(R Z5659 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),Z6664,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1285,(R (R Z5041 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2154,(R Z5860 u120 120),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6827,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R Z4354 u112 112),Z512,Z512⟩,⟨Z1401,(R Z5188 u112 112),Z1401,Z1401⟩,⟨(R Z2369 u38 38),Z6088,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3227 u94 94),(R Z7057 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4745 u72 72) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1526,(R Z5513 u103 103),Z1526,Z1526⟩,⟨(R u49 Z2610 49),(R Z6452 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7333,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,Z7651,(R u65 Z65 65)⟩,⟨Z1086,(R (R Z4963 u76 76) u120 120),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5725 u103 103) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2943 113),Z6715,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4002 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1301,Z5077,Z1301,Z1301⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3112,Z6878,Z3112,Z3112⟩⟩,⟨⟨(R u44 Z585 44),Z4466,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1427,Z5352,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7096 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4798 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1655 u94 94),Z5536,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2668 u36 36),(R Z6504 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,Z7360,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7695 u94 94),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R (R (R Z5819 u103 103) u106 106) u112 112),Z2096,Z2096⟩,⟨Z2986,Z6746,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4090 u76 76) u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1338 u82 82),Z5113,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2300,Z5999,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6930,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4642 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5406,Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7119 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z917,(R (R Z4842 u72 72) u106 106),Z917,Z917⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5573 u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,Z7424,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,Z7756,(R u1 Z201 1)⟩,⟨Z1236,(R Z5006 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2138 44),(R (R Z5844 u106 106) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3015 u106 106),Z6790,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨Z2342,Z6044,Z2342,Z2342⟩,⟨Z3198,(R Z6982 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z712,(R (R Z4710 u112 112) u120 120),Z712,Z712⟩,⟨Z1509,(R Z5460 u112 112),Z1509,Z1509⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6316,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z979 20),(R Z4897 u72 72),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5606,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2797,Z6595,Z2797,Z2797⟩,⟨Z3614,Z7484,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7578 u94 94),(R u1 Z8 1)⟩,⟨(R u20 Z990 20),(R Z4907 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5633 u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2808 63),Z6615,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,Z7767,(R u65 Z226 65)⟩,⟨(R Z1259 u17 17),(R Z5011 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2143,(R (R Z5849 u106 106) u112 112),Z2143,Z2143⟩,⟨(R u63 Z3031 63),Z6810,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z483,Z4170,Z483,Z483⟩,⟨Z1389,(R Z5172 u106 106),Z1389,Z1389⟩,⟨Z2348,(R Z6059 u94 94),Z2348,Z2348⟩,⟨Z3203,Z6997,Z3203,Z3203⟩⟩,⟨⟨(R Z721 u94 94),(R Z4726 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1514,(R (R Z5490 u106 106) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2569 113),(R Z6408 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7296 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7635 u94 94),(R u1 Z36 1)⟩,⟨Z1070,(R Z4947 u76 76),Z1070,Z1070⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5686 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2912,Z6695,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z3879,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u18 Z1290 18),(R Z5046 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2192 44),(R (R Z5869 u112 112) u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3085 44),(R Z6833 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4394 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,Z5327,Z1406,Z1406⟩,⟨(R Z2374 u38 38),Z6100,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3235 63),Z7066,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4750 u72 72) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5519,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6464,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7343 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7677,Z88⟩,⟨(R u88 Z1105 88),(R Z4968 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u102 Z1970 102),(R (R Z5735 u106 106) u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),Z6727,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4034 u72 72) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1306 18),Z5087,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2249 44),Z5979,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3121 u108 108),Z6888,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5369 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6147,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4814 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5559 u103 103) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6524 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7709 u94 94),Z139⟩,⟨Z1167,(R Z4990 u76 76),Z1167,Z1167⟩,⟨Z2107,(R (R Z5828 u103 103) u112 112),Z2107,Z2107⟩,⟨Z2991,(R Z6768 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),(R Z4102 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5127,Z1349,Z1349⟩,⟨Z2313,Z6016,Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6944,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R (R Z4658 u106 106) u112 112),Z689,Z689⟩,⟨(R Z1496 u94 94),(R Z5414 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z6260,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z7127 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z962,(R Z4858 u72 72),Z962,Z962⟩,⟨(R Z1788 u36 36),(R (R Z5581 u112 112) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,Z6563,Z2768,Z2768⟩,⟨Z3575,Z7433,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7587 u94 94),(R u65 Z19 65)⟩,⟨Z1037,(R (R Z4914 u76 76) u106 106),Z1037,Z1037⟩,⟨Z1886,(R Z5639 u112 112),Z1886,Z1886⟩,⟨(R u63 Z2824 63),Z6623,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,Z7841,(R u65 Z237 65)⟩,⟨Z1265,(R (R Z5034 u76 76) u103 103),Z1265,Z1265⟩,⟨(R u44 Z2147 44),(R Z5853 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),(R Z6818 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,Z4258,Z502,Z502⟩,⟨Z1394,(R Z5176 u106 106),Z1394,Z1394⟩,⟨Z2354,Z6067,Z2354,Z2354⟩,⟨Z3214,Z7031,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4736 u72 72) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1518,(R Z5495 u112 112),Z1518,Z1518⟩,⟨(R u113 Z2575 113),Z6420,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,Z7305,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3684,(R Z7641 u94 94),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1075,(R Z4951 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1958 102),(R (R Z5690 u106 106) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2921 49),Z6703,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1294,(R (R Z5052 u76 76) u112 112),Z1294,Z1294⟩,⟨Z2229,Z5890,Z2229,Z2229⟩,⟨(R u44 Z3091 44),(R Z6838 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4419,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R Z5333 u106 106),Z1410,Z1410⟩,⟨(R u102 Z2394 102),Z6119,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R Z7071 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4761 u72 72) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6484,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7349 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,Z7685,(R u1 Z101 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4974 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1998 u40 40),(R Z5743 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4050 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z5104,Z1317,Z1317⟩,⟨(R u44 Z2258 44),(R Z5985 u94 94),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3127 63),Z6899,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,(R Z5397 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z7110,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R Z5565 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R Z6531 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,Z7396,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3799,(R Z7727 u94 94),(R u20 Z158 20)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z4997 u76 76),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2125,(R Z5837 u103 103),Z2125,Z2125⟩,⟨Z3002,Z6777,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4111 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,(R Z5135 u120 120),Z1362,Z1362⟩,⟨Z2326,Z6024,Z2326,Z2326⟩,⟨Z3183,Z6970,Z3183,Z3183⟩⟩,⟨⟨Z694,(R Z4668 u106 106),Z694,Z694⟩,⟨Z1502,(R Z5424 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2540 113),Z6283,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),Z7135,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1800 100),(R Z5585 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2777 u38 38),Z6572,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R Z7442 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7609,(R u65 Z24 65)⟩,⟨(R Z1048 u17 17),(R (R Z4918 u76 76) u120 120),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1896 u38 38),(R Z5650 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6659,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1280,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1280,Z1280⟩,⟨(R u44 Z2151 44),(R (R Z5857 u112 112) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),Z6823,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4307,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1398,(R Z5184 u120 120),Z1398,Z1398⟩,⟨Z2361,Z6079,Z2361,Z2361⟩,⟨Z3224,Z7036,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4740 u72 72) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1522,(R Z5505 u112 112),Z1522,Z1522⟩,⟨(R u49 Z2597 49),Z6444,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7329,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3699,Z7648,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1083 18),(R (R Z4959 u76 76) u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5703 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2930 49),Z6711,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3978 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1298,(R Z5056 u76 76),Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z5930,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,Z6847,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z581 44),(R Z4454 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u20 Z1414 20),Z5339,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6127 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7080,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4788 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5530,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2654 20),(R Z6496 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7691 u94 94),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R Z4978 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2003,(R Z5751 u120 120),Z2003,Z2003⟩,⟨Z2981,Z6742,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),(R Z4070 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5110,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5992,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4630 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R Z5401 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R (R Z4831 u72 72) u106 106),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R Z1736 u36 36),(R (R Z5569 u106 106) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,Z7420,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3817,(R Z7731 u94 94),(R u1 Z195 1)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5001 u76 76),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2134 u106 106),(R Z5841 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6782 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z465,Z4126,Z465,Z465⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2330,Z6032,Z2330,Z2330⟩,⟨Z3195,Z6979,Z3195,Z3195⟩⟩,⟨⟨Z706,Z4690,Z706,Z706⟩,⟨Z1506,(R Z5439 u112 112),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6311,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z4890 u72 72) u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u100 Z1847 100),(R Z5594 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2788,Z6588,Z2788,Z2788⟩,⟨Z3602,Z7450,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7631,(R u65 Z29 65)⟩,⟨Z1057,(R Z4939 u76 76),Z1057,Z1057⟩,⟨(R Z1923 u103 103),(R Z5660 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6668,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3874,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1286,(R Z5042 u76 76),Z1286,Z1286⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4370,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1402 20),(R Z5189 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2370 u38 38),Z6091,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3228 u94 94),Z7058,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4746 u72 72) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5514 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z6455,Z2619,Z2619⟩,⟨Z3432,Z7339,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,Z7658,(R u65 Z66 65)⟩,⟨(R u18 Z1093 18),(R Z4964 u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5728 u103 103) u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2946 113),Z6716,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4006 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1302 18),(R Z5081 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2243 44),Z5959,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3115,Z6879,Z3115,Z3115⟩⟩,⟨⟨Z586,Z4470,Z586,Z586⟩,⟨Z1433,(R Z5356 u106 106),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6135,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4799 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),(R Z6512 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,Z7361,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7696 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R Z4985 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2099,(R (R (R Z5820 u103 103) u106 106) u120 120),Z2099,Z2099⟩,⟨Z2987,Z6747,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4094 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5114,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2302,Z6000,Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z6934,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R Z4646 u103 103),Z669,Z669⟩,⟨Z1492,(R Z5408 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6248,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7120 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u20 Z922 20),(R Z4848 u72 72),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1765,(R Z5574 u120 120),Z1765,Z1765⟩,⟨Z2750,Z6555,Z2750,Z2750⟩,⟨Z3561,Z7426,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,Z7758,(R u1 Z206 1)⟩,⟨Z1241,(R Z5007 u76 76),Z1241,Z1241⟩,⟨(R u44 Z2139 44),(R Z5845 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3016 u106 106),Z6791,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,⟨Z1381,Z5147,Z1381,Z1381⟩,⟨Z2343,Z6051,Z2343,Z2343⟩,⟨Z3199,(R Z6988 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z715,(R Z4714 u112 112),Z715,Z715⟩,⟨Z1510,(R (R Z5481 u103 103) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6340,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7170,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1854 100),Z5607,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2798 102),Z6596,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3615,(R Z7567 u94 94),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33831 ok33831)
