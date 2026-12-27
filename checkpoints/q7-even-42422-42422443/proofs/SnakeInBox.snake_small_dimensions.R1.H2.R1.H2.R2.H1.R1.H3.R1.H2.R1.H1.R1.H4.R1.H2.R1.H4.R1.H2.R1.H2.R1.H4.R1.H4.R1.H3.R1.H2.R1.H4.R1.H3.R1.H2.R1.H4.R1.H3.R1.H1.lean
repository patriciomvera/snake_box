import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s36592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8117414159328276348964) (lf 57349)) (node (lf 16040452263) (lf 1135017070347386952) (lf 16040452263) (lf 16040452263)) (node (lf 15101190289) (lf 1008923970718318644) (lf 15101190289) (lf 15101190289)) (node (lf 7986913395) (lf 990896932791222314) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 3482023) (lf 1098971775352111146) (lf 11476885643)) (node (lf 135801968418983) (lf 136349106503696) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 1135020369486250062) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477940) (lf 909834883244310596) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1515671) (lf 107214597963804) (lf 882808886963765308) (lf 1515671)) (node (lf 1564847) (lf 123158993305628) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1004411577682149384) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 1099008059235991647) (lf 2105591) (lf 2105591))) (node (node (lf 1315079680977813508) (lf 107214866432052) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933166948361) (lf 119860189937736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361844068057160) (lf 846766896274964516) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3391773) (lf 6936723446222775697420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106663500660870) (lf 3277139) (lf 7748542328248197529636) (lf 106663500660870)) (node (lf 32439150206995) (lf 1135020366734786638) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 1117004870257147962) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1004418177570586674) (lf 16846315699) (lf 16846315699))) (node (node (lf 112159850864778) (lf 3375485) (lf 882803389405626418) (lf 112159850864778)) (node (lf 1531963) (lf 8265123208911926280208) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 8043744299713359953998) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 136352529055772) (lf 990895278289256508) (lf 51129237069837)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 860277698176778252) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 6789167505832317108232) (lf 8658067569) (lf 8658067569))) (node (node (lf 1035927981531652258) (lf 878304194132918326) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 136353267253326) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 990896932388569124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 7305757406889440149516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 9002812839971183280166) (lf 10134560903)) (node (lf 64325255864371) (lf 1117012567442522202) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728709) (lf 1117004870659801152) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 1004410481391730744) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 131952334995523) (lf 7305757431078695960632) (lf 7600842263877932630150)) (node (lf 7010609527555859234970) (lf 927837185984806940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977997) (lf 9298239996915272777818) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329235005) (lf 1004418179181199434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 13422362659) (lf 9002920943954426413126) (lf 1269911)) (node (lf 15369609413) (lf 14630469684) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 882782499154460684) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 8117396129536604045320) (lf 17248952545) (lf 17248952545))) (node (node (lf 15771984011) (lf 927843788759089210) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 819750793317351470) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980517101) (lf 860290894061338662) (lf 16980517101) (lf 16980517101)) (node (lf 3391797) (lf 6789149506826970382372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907719) (lf 3178857) (lf 9002902911963730853926) (lf 9731907719)) (node (lf 65424767508531) (lf 112159849938960) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215052822) (lf 8043708267617806041160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 891817742196850748) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 963877532305375248) (lf 8707755016679445807160) (lf 3422773267)) (node (lf 11658900736126696767516) (lf 900825483422728220) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1827035) (lf 860277697908342792) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 1062972121699680338) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092321) (lf 16644333688) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 123157785346106) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798663) (lf 1062926485121916940) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 891787498916200456) (lf 3211529) (lf 3211529))) (node (node (lf 1941693) (lf 981891934036115520) (lf 1941693) (lf 1941693)) (node (lf 12322920488879339945998) (lf 1008911876090232884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 8117369123332002562084) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 7453367401470543560740) (lf 548869)) (node (lf 1581231) (lf 123158993854560) (lf 1581231) (lf 1581231)) (node (lf 16175079629) (lf 1135030259721961524) (lf 16175079629) (lf 16175079629)) (node (lf 7986896947) (lf 1098971775352168490) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 3178869) (lf 7748461271151486107698) (lf 1155085)) (node (lf 9076653869361651826838) (lf 963849490866274320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 1117010369023246422) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754200477880) (lf 1004418178778546244) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101165808402568) (lf 109964249595932) (lf 7748524327043827548220) (lf 101165808402568)) (node (lf 11806208975238779568160) (lf 1117005965339246620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843811) (lf 945830694914506760) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 7231754255613330292744) (lf 2056439) (lf 2056439))) (node (node (lf 15302172834) (lf 13691805748) (lf 15302172834) (lf 15302172834)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 1004410480049553444) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 7231925394598193938444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 9002956954059747770404) (lf 2483134469)) (node (lf 63225878437907) (lf 1008923977362178134) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512453668972421186) (lf 9298140900131284402234) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 1004423675128807474) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 3539325) (lf 891810588660383794) (lf 3154255887)) (node (lf 67623924883483) (lf 12214255644) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029609626) (lf 9298122896727891165262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 108858027212870) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 11678277678) (lf 9003002003250161090620) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 119858445107246) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 6789203534629336137736) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400875) (lf 963870386754863158) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 136353804124246) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 1062939679261450276) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260715) (lf 9002857861673805905932) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 33538930286629) (lf 1080987068958376032) (lf 33538930286629) (lf 33538930286629)) (node (lf 2007261) (lf 8855446067257749012544) (lf 2007261) (lf 2007261)) (node (lf 8121147479) (lf 101160975851576) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 89619861766160) (lf 8117414170323392626744) (lf 10035172900632860393480)) (node (lf 9224227823600260169882) (lf 109955995041820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 9298276029010826690656) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792886373586534460) (lf 990902975072010314) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237135) (lf 1671203) (lf 9003002008747719229510) (lf 1237135)) (node (lf 47834057990151) (lf 16912449588) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 1004411577950584844) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 7305757404690416893960) (lf 3162371) (lf 3162371))) (node (node (lf 1548459) (lf 1008913531397734458) (lf 1548459) (lf 1548459)) (node (lf 14832738501) (lf 8265069182209072152622) (lf 14832738501) (lf 14832738501)) (node (lf 15906676941) (lf 1004410480183771174) (lf 15906676941) (lf 15906676941)) (node (lf 3473719) (lf 7231889378995314442276) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3309929) (lf 7231952432688632627242) (lf 1138699)) (node (lf 65424633258007) (lf 95667175669776) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 8043744296414825070664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1004418178241675324) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 8707773031077955321912) (lf 1237015)) (node (lf 139101174472891) (lf 1116998268757737500) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313305) (lf 1004393985495842824) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445872513900345000124) (lf 120952655151192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100813457) (lf 16912769148) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 109964048269376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1099000914021089292) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 1062924286098604040) (lf 3178765) (lf 3178765))) (node (node (lf 15906349197) (lf 1080971125838446656) (lf 15906349197) (lf 15906349197)) (node (lf 13893197967) (lf 981894675969933364) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 860290894329774122) (lf 16040714415) (lf 16040714415)) (node (lf 3547567) (lf 7305739405685070168100) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 8707745998485074772004) (lf 155659)) (node (lf 1581201) (lf 136353133650040) (lf 1581201) (lf 1581201)) (node (lf 15101141137) (lf 9298023804341949300790) (lf 15101141137) (lf 15101141137)) (node (lf 111830139851395719213236274) (lf 860290894866645042) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 7231970451485188653106) (lf 9887580933094851559428)) (node (lf 66524279136309) (lf 8265006115321614434320) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 1117012568046501978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1004423676336767044) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 113262784528412) (lf 9002902924058358759484) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1080983764853276700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 122604674023432) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 6789140484234552836104) (lf 2023663) (lf 2023663))) (node (node (lf 56628003266567) (lf 117660831105076) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 15034056800) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 909832139095752740) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 9002812825677532119052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 8707854084876131860516) (lf 1006706695)) (node (lf 133603213631667) (lf 1135024766928781398) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698602707) (lf 7896107289032050409536) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 1098983324385181746) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956875) (lf 3441023) (lf 9002920932959310135346) (lf 9731956875)) (node (lf 103916399648923) (lf 1671196) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 8265123247394833252438) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1004423676470984774) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 548916) (lf 8707755023276515573828) (lf 221207)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 8117369107938839773192) (lf 8657838145) (lf 8657838145))) (node (node (lf 10994736881380318601250) (lf 1080963977066709046) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091627) (lf 1099000915631702052) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 8707745985290935238668) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7748479278952925855782) (lf 7305658333200028598407)) (node (lf 11363464596172608782372) (lf 1117024659922944112) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106587207) (lf 927853686846767176) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 1062954527768805432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187983) (lf 864780748316999696) (lf 7453367412465659838520) (lf 1187983)) (node (lf 68723839311931) (lf 123151745187868) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 122607492390962) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180253) (lf 1098989367538212938) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826959) (lf 13825065027) (lf 990907372917162066) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 945832893937762316) (lf 15369543845) (lf 15369543845)) (node (lf 3227907) (lf 8707709954294892953608) (lf 3227907) (lf 3227907))) (node (node (lf 11476967565) (lf 1135014320964337722) (lf 11476967565) (lf 11476967565)) (node (lf 14832738445) (lf 864793387331960884) (lf 14832738445) (lf 14832738445)) (node (lf 7584211023) (lf 105014501244966) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 765702102512386084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 8707691958588081111082) (lf 2885902347)) (node (lf 93696104730989123407757334) (lf 105562780467216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 9150566955237920948296) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131097) (lf 1062954528037240892) (lf 8121131097) (lf 8121131097))) (node (node (lf 5838921751) (lf 1134996725959720976) (lf 9002956965054864048184) (lf 5838921751)) (node (lf 1564735) (lf 963880277192015900) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 1004400582565707784) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 129757338239064) (lf 1056879) (lf 1056879))) (node (node (lf 319523) (lf 878307492130979886) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 765702102982148132) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326221) (lf 6789140486433576091660) (lf 3326221) (lf 3326221))) (node (node (lf 61026049810471) (lf 112163609403464) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214409) (lf 117661435084852) (lf 13893214409) (lf 13893214409)) (node (lf 8657969261) (lf 1004410480452206634) (lf 8657969261) (lf 8657969261)) (node (lf 3260741) (lf 8117396144929766834212) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 891802892078989348) (lf 1335431)) (node (lf 1466419) (lf 1008919579315667022) (lf 1466419) (lf 1466419)) (node (lf 1080977173958426768) (lf 7379562422871689527354) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930116) (lf 3449251) (lf 8707709977384637136946) (lf 1206980094371930116)) (node (lf 136902151184567) (lf 981896878617214992) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 1135030265090900064) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255266907) (lf 1098986074036666436) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 123156241842204) (lf 945859281747066940) (lf 14698111115)) (node (lf 12953526433) (lf 1135039055815114780) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 1062954524547579912) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 738665111585325064) (lf 1958079) (lf 1958079))) (node (node (lf 127005875364007) (lf 123158389325876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 117661569302606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1004418176631062564) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 7748461250260765179916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 6789203551122010554406) (lf 4764852231)) (node (lf 133053390676130) (lf 1008926176385433690) (lf 133053390676130) (lf 133053390676130)) (node (lf 14832787653) (lf 963882483328925760) (lf 14832787653) (lf 14832787653)) (node (lf 16712114419) (lf 846777891391242296) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 10939293724) (lf 1098976173398622258) (lf 13892706443)) (node (lf 102816351084699) (lf 15033171996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567305453124927516) (lf 9298167937122211463254) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732019293) (lf 1098987173548294214) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319063) (lf 12885426211) (lf 9002956971651933814852) (lf 1319063)) (node (lf 11953940559313576148996) (lf 13422362676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827429) (lf 860290892316508172) (lf 827429) (lf 827429)) (node (lf 17249050817) (lf 7305739390291907379208) (lf 17249050817) (lf 17249050817))) (node (node (lf 11745452171) (lf 864793393975787578) (lf 11745452171) (lf 11745452171)) (node (lf 13758980293) (lf 138553498501216) (lf 13758980293) (lf 13758980293)) (node (lf 15906726093) (lf 1004400584578973734) (lf 15906726093) (lf 15906726093)) (node (lf 3162419) (lf 9002956940865608237068) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3228003) (lf 9002857875967457067046) (lf 9740205138888510980100)) (node (lf 11363716799950966136868) (lf 1135043453861691459) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106488855) (lf 1080976074177642568) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 882810542942093372) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187977) (lf 112163273441296) (lf 8707746009480191049784) (lf 1187977)) (node (lf 35738221977629) (lf 900822184887795740) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 134155384815679) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 122609640079442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346525) (lf 15033720928) (lf 1099008059235991640) (lf 4362346525)) (node (lf 113812943986823) (lf 105565599039546) (lf 113812943986823) (lf 113812943986823)) (node (lf 974951) (lf 122604942458892) (lf 974951) (lf 974951)) (node (lf 3318163) (lf 882780299661443080) (lf 3318163) (lf 3318163))) (node (node (lf 1548453) (lf 927847087293972544) (lf 1548453) (lf 1548453)) (node (lf 1695823) (lf 900825483422728244) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1062954526560845862) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 7231925407792333471780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 9002893906963499352106) (lf 11476770955)) (node (lf 101717107859607) (lf 117657408552976) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 9298276015816687157320) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8120901689) (lf 891820491177246788) (lf 8120901689) (lf 8120901689))) (node (node (lf 12282159239) (lf 548892) (lf 9003002001051137835064) (lf 12282159239)) (node (lf 516143) (lf 1135017065582231580) (lf 516143) (lf 516143)) (node (lf 17248821409) (lf 882810539452432392) (lf 17248821409) (lf 17248821409)) (node (lf 909407) (lf 1062970465587028060) (lf 909407) (lf 909407))) (node (node (lf 1368227) (lf 963877534318641198) (lf 1368227) (lf 1368227)) (node (lf 5973286983) (lf 138551351017536) (lf 5973286983) (lf 5973286983)) (node (lf 13282196226605658701896) (lf 860288694903832612) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3490065) (lf 7748371178268217606156) (lf 3490065) (lf 3490065))) (node (node (lf 11142328850567594819598) (lf 1008916280780783688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190345) (lf 138552156323892) (lf 15101190345) (lf 15101190345)) (node (lf 17248952557) (lf 1004413778987139114) (lf 17248952557) (lf 17248952557)) (node (lf 3211591) (lf 7305757420083579682852) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8707709969688055742500) (lf 90117)) (node (lf 16040452239) (lf 113263389466702) (lf 16040452239) (lf 16040452239)) (node (lf 15101173961) (lf 1080981565829988404) (lf 15101173961) (lf 15101173961)) (node (lf 7852679251) (lf 1004423674591936554) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3506545) (lf 6936804531906789441586) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 138548129792016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297288) (lf 981902380201885782) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1153058410315284664) (lf 1004413780731969604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319049) (lf 102265520603164) (lf 8117450201319434911804) (lf 1319049)) (node (lf 1581121) (lf 131955086458908) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 909832137216704520) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 1099008066416705644) (lf 2105583) (lf 2105583))) (node (node (lf 1315106070263537698) (lf 105564055535668) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 4899512329) (lf 123158724870216) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 1004406082002976804) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 7231871351402665394188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3342675) (lf 909817290588504100) (lf 872488965)) (node (lf 63225878454323) (lf 1135020368882270286) (lf 63225878454323) (lf 63225878454323)) (node (lf 50033618214931) (lf 8265069188806141919290) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 105015306551346) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 3391869) (lf 8707746006181656166450) (lf 1171471)) (node (lf 33539064487979) (lf 9298275985030361579536) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 8265105228598277226574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 945864779774967878) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 138549404860444) (lf 1062952873400926268) (lf 51131384569869)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 738667311078342668) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 6936741458422261956616) (lf 8658067553) (lf 8658067553))) (node (node (lf 1035923583015338118) (lf 878307492667850806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455051) (lf 138552290541646) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 990882084351082532) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 7748479264659274694668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 6936804525309719674918) (lf 11208302727)) (node (lf 33538661834789) (lf 1135026963804553306) (lf 33538661834789) (lf 33538661834789)) (node (lf 2007251) (lf 1135019269169315904) (lf 2007251) (lf 2007251)) (node (lf 1135043461982863588) (lf 1004411580903374904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 89619861569552) (lf 7453331383668640809016) (lf 1187857)) (node (lf 9224227824150620029098) (lf 100059182432284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 9298276025712291807322) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 111063492919370) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 13423108168) (lf 9002956972751445442630) (lf 1269903)) (node (lf 1026932878649893058) (lf 15033172020) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 8707691939896383438856) (lf 17248952513) (lf 17248952513))) (node (node (lf 102816082649227) (lf 963877535123947578) (lf 102816082649227) (lf 102816082649227)) (node (lf 112713566560397) (lf 963865983540690990) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 1004406082137194534) (lf 16175177933) (lf 16175177933)) (node (lf 3424565) (lf 6936723459416915230756) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490004103) (lf 3211625) (lf 801734198066298922) (lf 13490004103)) (node (lf 65424767508503) (lf 1008885487810871312) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 8265069196502723313736) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1004411581171810364) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 981874338628845584) (lf 9002902921859335503928) (lf 5570256915)) (node (lf 11658900734477227950108) (lf 112163071459356) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827031) (lf 738665112055087112) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 1098993765584617535) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319057) (lf 16643981379) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 131953878499386) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798631) (lf 1062972117002059788) (lf 7986798631) (lf 7986798631)) (node (lf 3227913) (lf 8707754990291166740488) (lf 3227913) (lf 3227913))) (node (node (lf 1941645) (lf 1008911880586788928) (lf 1941645) (lf 1941645)) (node (lf 12322920488879339913230) (lf 1135012667535654964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 860285396771553322) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 9002812838871671652388) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 7748515306650433257508) (lf 90119)) (node (lf 1433745) (lf 123158994116704) (lf 1433745) (lf 1433745)) (node (lf 15101173905) (lf 7084387493895012302902) (lf 15101173905) (lf 15101173905)) (node (lf 8255332435) (lf 1099000916034355242) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 3195253) (lf 828760193877082162) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 1008885487811067920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1135024767532761174) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754200461496) (lf 107758515585092) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1269787) (lf 13691543580) (lf 891816086218522684) (lf 1269787)) (node (lf 11806492703664705601592) (lf 1135020364117164060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 1004418174752014344) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 7305541231908302716936) (lf 2056431) (lf 2056431))) (node (node (lf 1368103) (lf 113262784528436) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 13826097230) (lf 13490512009) (lf 13490512009)) (node (lf 8255266891) (lf 891817740586237988) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 7305712370893166362636) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 990882084149723172) (lf 4630618117)) (node (lf 92484965266054652776169490) (lf 1080981571400237142) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078690807826) (lf 9298167921729048674362) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867061) (lf 1062954527366152242) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 3359103) (lf 8117459203021131530290) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 12482723868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 8265123242996786741326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 122608834773062) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020239958028) (lf 11677491246) (lf 7453376426261984362564) (lf 10478164998020239958028)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 7231925392399170682888) (lf 8658034753) (lf 8658034753))) (node (node (lf 32438747488267) (lf 963877534855512118) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416439435) (lf 138552827412566) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 1062972118612672548) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 7231970444888118886438) (lf 11208417415)) (node (lf 64325524332597) (lf 1117015863829921888) (lf 64325524332597) (lf 64325524332597)) (node (lf 2007237) (lf 9298167925027583557696) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 105015709204536) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 107212047810576) (lf 8707709980683172020280) (lf 1224996691971784716)) (node (lf 1548349) (lf 13690634268) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 9298276037806919712880) (lf 15101305037) (lf 15101305037)) (node (lf 139105067245805) (lf 1004423676739420234) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564823) (lf 1671331) (lf 9002956974950468698186) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 105565330604086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676901) (lf 909832137485139980) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 7748479262460251439112) (lf 3187075) (lf 3187075))) (node (node (lf 1400973) (lf 1080966176089964602) (lf 1400973) (lf 1400973)) (node (lf 15906480325) (lf 9298276001523035996206) (lf 15906480325) (lf 15906480325)) (node (lf 16980484301) (lf 1004411579695415334) (lf 16980484301) (lf 16980484301)) (node (lf 3506487) (lf 7305676355290286866468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3342697) (lf 7305739408983605051434) (lf 1006739467)) (node (lf 65424633159703) (lf 9664102416) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 9150548940839411433544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147509) (lf 105015977639996) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 9002920936257845018680) (lf 3691175955)) (node (lf 16980091067) (lf 1135012667535654940) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800609) (lf 860280996443275272) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513899808129212) (lf 122610311200856) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15101075617) (lf 16912449603) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 13691781184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 860278799299035172) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 1098953083654438920) (lf 3195149) (lf 3195149))) (node (node (lf 1062952877562298508) (lf 1116999922857476160) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16040714439) (lf 1008916274136809524) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 846770194809847850) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178821) (lf 7453313358275015016484) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 9002893903664964468772) (lf 286739)) (node (lf 1974465) (lf 138552156905596) (lf 1974465) (lf 1974465)) (node (lf 16175079569) (lf 1117004869988712502) (lf 16175079569) (lf 16175079569)) (node (lf 16577896691) (lf 1004406082942500914) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 7453331380370105925682) (lf 1206973497100812292)) (node (lf 66524816023607) (lf 918844284810625040) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 1135026966556016730) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1062957277017636932) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 117660831105052) (lf 7748542341442337062972) (lf 3959644179)) (node (lf 12953559225) (lf 1117012562409111580) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 990896930509520904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 6936714436824497684488) (lf 2023647) (lf 2023647))) (node (node (lf 10847144907794593103878) (lf 119857706909748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 16107798640) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 1004413778584485924) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 6936804511016068513804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 9003001990056021557284) (lf 1543577607)) (node (lf 102266796662946) (lf 1008926169741606947) (lf 102266796662946) (lf 102266796662946)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 1098976173398679602) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956871) (lf 3473791) (lf 945853784188928050) (lf 9731956871)) (node (lf 138001394393267) (lf 13825064988) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1062958376529264710) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 12214255651) (lf 9002902928456405270596) (lf 221199)) (node (lf 1459221259681833026) (lf 12214255668) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 893029) (lf 1004400582834143244) (lf 893029) (lf 893029)) (node (lf 17249050873) (lf 9002812823478508863496) (lf 17249050873) (lf 17249050873))) (node (node (lf 10994736874783047434250) (lf 1080971125167358006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 138553095848026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 860280998456541222) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 891789697939456012) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3539297) (lf 846767995316830246) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 1117024662070427760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254355) (lf 963882483865796680) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986667575) (lf 1062972119954849848) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 878307490117713936) (lf 7748515317645549535288) (lf 9731940489)) (node (lf 33539064504349) (lf 138546787024924) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 122608700391487) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067049149) (lf 1099000918181838922) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627507527822) (lf 14362632278) (lf 1098993765584666706) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820014244) (lf 1004418175020449804) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3252619) (lf 9002857859474782650376) (lf 3252619) (lf 3252619))) (node (node (lf 12684976269) (lf 900827140743299136) (lf 12684976269) (lf 12684976269)) (node (lf 15906480269) (lf 900822184887795764) (lf 15906480269) (lf 15906480269)) (node (lf 7584210991) (lf 122606687289382) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 8117333094534983532580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033517067) (lf 3260781) (lf 8117414162626811232298) (lf 5033517067)) (node (lf 101717107957927) (lf 109960827043856) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 9298140907827865796680) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131065) (lf 1062972120223285308) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237127) (lf 1135014318145765392) (lf 990893079266000952) (lf 1237127)) (node (lf 532543) (lf 981894675969933340) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 1004403881100640264) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007735) (lf 134153237332056) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 900827139535339566) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 123158187999296) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121098343) (lf 1004396186398179364) (lf 8121098343) (lf 8121098343)) (node (lf 3375377) (lf 6936714439023520940044) (lf 3375377) (lf 3375377))) (node (node (lf 61026049810447) (lf 927851487487967304) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101190349) (lf 119860458373172) (lf 15101190349) (lf 15101190349)) (node (lf 1657395039200723052) (lf 891817740988891178) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 8707691955289546227748) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 8117459195324550135844) (lf 1597575)) (node (lf 32439284441139) (lf 1080977171206242382) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080987069697327248) (lf 8043645209526441345082) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16577880275) (lf 891817741525762098) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 3539321) (lf 9002857882564526833714) (lf 9731940491)) (node (lf 16711622839) (lf 1008918476381487120) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1117024662674407536) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 123158389325852) (lf 8117513251714218213436) (lf 14698373275)) (node (lf 17248559289) (lf 1135043453861691420) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 8117306057544056471560) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338427527) (lf 131952334995508) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328513094792527882) (lf 119860592590926) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 105014367027236) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 828739303156154380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3178845) (lf 6936777503711955402790) (lf 4764917767)) (node (lf 1089973376620322978) (lf 1080983768276009050) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443482323) (lf 981896881838440512) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 1004406083345154104) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 1335363) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 138001260109995) (lf 16107044892) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861148) (lf 9298276023513268551766) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 1098987168514957382) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1319055) (lf 12886237248) (lf 990899676335767620) (lf 1319055)) (node (lf 1459221259480481796) (lf 1671220) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 846753702135431180) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 7453313342881852227592) (lf 17249018097) (lf 17249018097))) (node (node (lf 15772016811) (lf 878307492936286266) (lf 15772016811) (lf 15772016811)) (node (lf 14832738507) (lf 136355548954736) (lf 14832738507) (lf 14832738507)) (node (lf 139104396091621) (lf 860288695038050342) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227955) (lf 990868890010189836) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205138888510980100) (lf 3260771) (lf 8707745999584586399782) (lf 9740205138888510980100)) (node (lf 1499191) (lf 1135043458626453624) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1117004871196672072) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130743) (lf 882808887433527356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319057) (lf 927831143100301328) (lf 9002893914660080746552) (lf 1319057)) (node (lf 68723839311925) (lf 981886979388424220) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 860264503768612872) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 990907373118521426) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830173) (lf 15033983072) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 109963645616186) (lf 127008023060679) (lf 127008023060679)) (node (lf 843847) (lf 990868890211549196) (lf 843847) (lf 843847)) (node (lf 3326211) (lf 8707745983091911983112) (lf 3326211) (lf 3326211))) (node (node (lf 1351821) (lf 927848738507571264) (lf 1351821) (lf 1351821)) (node (lf 61028197556295) (lf 112163071459380) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 1062972118746890278) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 7305712384087305895972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 9002902914162754109482) (lf 13624254603)) (node (lf 135802102669479) (lf 119856431841296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977352) (lf 963883583645859918) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 113643749955258445950812216) (lf 891820484734795844) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 1597468) (lf 9003074058645175894072) (lf 14429642887)) (node (lf 1581247) (lf 113263388508188) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 882780300131205128) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 1062972122370768988) (lf 909375) (lf 909375))) (node (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 13691846728) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621361844068073572) (lf 828752497765449764) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3522833) (lf 738667310608580620) (lf 3522833) (lf 3522833))) (node (node (lf 11745452199) (lf 1080973872671359048) (lf 11745452199) (lf 11745452199)) (node (lf 16174932169) (lf 963883575726948404) (lf 16174932169) (lf 16174932169)) (node (lf 1974509) (lf 1004418177033715754) (lf 1974509) (lf 1974509)) (node (lf 3227975) (lf 7453331372673524531236) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 9002857874867945439268) (lf 155653)) (node (lf 131403384971431) (lf 117661435977814) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174915785) (lf 1135024762163740724) (lf 16174915785) (lf 16174915785)) (node (lf 7852679219) (lf 1062954526829281322) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3539313) (lf 7231952437086679138354) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 864770297587728400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1008923977966157910) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 945863679390810175) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1515681) (lf 105564055535644) (lf 9002893916859104002108) (lf 1515681)) (node (lf 35738222010401) (lf 136353133035548) (lf 35738222010401) (lf 35738222010401)) (node (lf 942183) (lf 909801897895477256) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 6789032397843495747592) (lf 2105567) (lf 2105567))) (node (node (lf 1315106069256880132) (lf 107215269134388) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5973286921) (lf 131954818023496) (lf 5973286921) (lf 5973286921)) (node (lf 7315742795) (lf 882810541331480612) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 6789203536828359393292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 945846087607533604) (lf 2483101701)) (node (lf 32439284424723) (lf 981902379597906006) (lf 32439284424723) (lf 32439284424723)) (node (lf 63227757748243) (lf 8265105217603160948794) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 122607492595762) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 3416479) (lf 9002893911361545863218) (lf 1140973579)) (node (lf 32439015923739) (lf 11677319196) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 8855401038958056620110) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 1004418178912763974) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478020867438799962124) (lf 138551552344092) (lf 1098981670956761148) (lf 10478020867438799962124)) (node (lf 614467) (lf 13691633710) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1004392886252634124) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 7231889363602151653384) (lf 8658067521) (lf 8658067521))) (node (node (lf 1035927981061849222) (lf 900827140072210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 123159664394326) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930667) (lf 1004423674189283364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 846753701665669132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 64325524299827) (lf 1135026965952036954) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482309) (lf 8265105220901695832128) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 1004413779926663224) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 107212047613968) (lf 7748479288848530505784) (lf 9346855575561)) (node (lf 9224227824150620029082) (lf 102258474123292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 9150666047623862812768) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658288700) (lf 111057050468426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 13422362691) (lf 990900775847395398) (lf 1564827)) (node (lf 1630279) (lf 16107044916) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 891817738975625228) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 9002839845076273135624) (lf 17248821441) (lf 17248821441))) (node (node (lf 8633913991695749628042) (lf 981886984287633466) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 1008901980485484590) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590605) (lf 882810541465698342) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 6789167521225479897124) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490069641) (lf 3228009) (lf 9002812842170206535722) (lf 13490069641)) (node (lf 30239992635415) (lf 1080943082922541072) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 9150512912042392404040) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 909830485197799484) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 7748542339243313807416) (lf 5570453523)) (node (lf 11658900736126696718364) (lf 963875879145439260) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1827023) (lf 1004392885984198664) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1099000918718709842) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581217) (lf 16644595832) (lf 1581217) (lf 1581217)) (node (lf 127008023044231) (lf 136351925076026) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1098983321835044876) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9002902895471056437256) (lf 3293449) (lf 3293449))) (node (node (lf 12684927117) (lf 1008913531800387648) (lf 12684927117) (lf 12684927117)) (node (lf 13893198023) (lf 112163608395828) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1004400584847409194) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 6936804524210208047140) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 882795692824231972) (lf 155655)) (node (lf 1974447) (lf 131955086876784) (lf 1974447) (lf 1974447)) (node (lf 16174915729) (lf 918836590779252790) (lf 16174915729) (lf 16174915729)) (node (lf 8255332403) (lf 860288695843356722) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 3277173) (lf 8117396152626348228658) (lf 15944059559941)) (node (lf 1515577) (lf 1134986279256490000) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 1008926176989413466) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 122608700555332) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 13691805724) (lf 8117459208518689669180) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 1008923970718318620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876579) (lf 105012487979016) (lf 876579) (lf 876579)) (node (lf 2056415) (lf 630578720528236552) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 117653515960355) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495625) (lf 14362968150) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 891802892548751396) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 801717705391882252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 1062939679261392932) (lf 4630814725)) (node (lf 92487031319406406334308386) (lf 1117010363385823267) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 9298276008120105762874) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329300533) (lf 1062972119552196658) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3154239495) (lf 3383707) (lf 9002902918560800620594) (lf 3154239495)) (node (lf 94905178124558541550600218) (lf 12885426204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 9150593980134220103758) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 990900782491205702) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 426019) (lf 7748524331441874059332) (lf 270359)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 765688908842614796) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 7305712368694143107080) (lf 8657969249) (lf 8657969249))) (node (node (lf 58827831894059) (lf 981891933365026870) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461643) (lf 123159932829786) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 1098983323445657636) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326251) (lf 7748515293456293724172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 7305757421183091310630) (lf 13355901063)) (node (lf 64325255864357) (lf 1117015865977405536) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259268) (lf 9298239982621621616704) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986896983) (lf 122607895248952) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 9002857885863061717048) (lf 1224996691971784712)) (node (lf 35738222026805) (lf 117653515960348) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 122606552866852) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 1062960569982378058) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 1671235) (lf 990902974870650954) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 109963377180726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 909804096918732812) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 846751502642413576) (lf 3195139) (lf 3195139))) (node (node (lf 1941675) (lf 1116999922454822970) (lf 1941675) (lf 1941675)) (node (lf 13758931085) (lf 837769590141796404) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 1004413778718703654) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522871) (lf 7453250307880231714852) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885787659) (lf 3178861) (lf 7748461266753439596586) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 100065222246416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147481) (lf 122608163684412) (lf 8121147481) (lf 8121147481))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 945857082723811384) (lf 5838659603)) (node (lf 16980123837) (lf 112163608395804) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517664) (lf 860285394489851912) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9335178535360133824700) (lf 129755190755416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1335331) (lf 16913031292) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 113262583201856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1004393987374891044) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 9003001974662858768392) (lf 3244301) (lf 3244301))) (node (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 1135017065582231604) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 882810541734133802) (lf 1974385) (lf 1974385)) (node (lf 3195205) (lf 7748461263454904713252) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7453376408669798318116) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 963883583041880142) (lf 1974417) (lf 1974417)) (node (lf 1080987069697327304) (lf 8265069186607118663734) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16846332147) (lf 882810542271004722) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 3375481) (lf 846774592386596914) (lf 1206980094371930122)) (node (lf 66524816023605) (lf 9150485859658302554128) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 1080987069562355808) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1062957271447494724) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 119857706909724) (lf 909830484728037436) (lf 6107389979)) (node (lf 141300197728441) (lf 1117015860944044060) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 990866691188293640) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 7231862342004387381256) (lf 2023615) (lf 2023615))) (node (node (lf 10847144912192639614982) (lf 119859854393396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081278475) (lf 16644669560) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 945860936114782244) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 7231952416195958210572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 9003074047650059616292) (lf 2617319431)) (node (lf 1089973376620322978) (lf 1008926174237950042) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16309248211) (lf 9150485886046581620800) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250566708) (lf 1099000916571226162) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892722831) (lf 3506559) (lf 9002956961756329164850) (lf 13892722831)) (node (lf 103916399583387) (lf 14362001436) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 8855446079352376918102) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 1062958370959122502) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614215221262) (lf 12215148598) (lf 7748542345840383574084) (lf 86441664369572614215221262)) (node (lf 1459205866317692932) (lf 12482723892) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 958565) (lf 828739303625916428) (lf 958565) (lf 958565)) (node (lf 17249050865) (lf 6936804508817045258248) (lf 17249050865) (lf 17249050865))) (node (node (lf 10994736881380117200906) (lf 1116999922186387510) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058123378647646346) (lf 131956428636256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639757) (lf 1004396186532397094) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 8707754992490189996044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133315338247) (lf 3162467) (lf 8117414160427787976742) (lf 40133315338247)) (node (lf 11363716799950966136882) (lf 1135039058432458864) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106587159) (lf 981896882375311432) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 1098983324787834936) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 882806687940509752) (lf 9731940489)) (node (lf 68723570860085) (lf 1135007169977434140) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 107764958093380) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 115461539430482) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1318945) (lf 14362894422) (lf 1062970465587003480) (lf 1318945)) (node (lf 118211393167559) (lf 136351656640566) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 105012756414476) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391))) (node (node (lf 15906349227) (lf 112163072270400) (lf 15906349227) (lf 15906349227)) (node (lf 130306960629901) (lf 963872580610506804) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 990896932522786854) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 6789203550022498926628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 7305793452179133595690) (lf 9597722763)) (node (lf 101717107957911) (lf 13691387920) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 9150593976835685220424) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 1098981670956818492) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1499287) (lf 286748) (lf 1062950674377670712) (lf 1499287)) (node (lf 516155) (lf 1008916274136809500) (lf 516155) (lf 516155)) (node (lf 17248821469) (lf 860290892048072712) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 134148203995224) (lf 1007727) (lf 1007727))) (node (node (lf 417827) (lf 112163273687086) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 131954281152576) (lf 4899528773) (lf 4899528773)) (node (lf 8121098341) (lf 860285396368900132) (lf 8121098341) (lf 8121098341)) (node (lf 3408145) (lf 7305649320498383061004) (lf 3408145) (lf 3408145))) (node (node (lf 11142328850567594852390) (lf 963880284506996808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174932173) (lf 123158993305652) (lf 16174932173) (lf 16174932173)) (node (lf 16175194349) (lf 1004411579963850794) (lf 16175194349) (lf 16175194349)) (node (lf 3342661) (lf 9002839860469435924516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3195219) (lf 8707755005684329529380) (lf 1335435)) (node (lf 30240126951443) (lf 1080977173353726030) (lf 30240126951443) (lf 30240126951443)) (node (lf 1080987069697294480) (lf 9150485882748046737466) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 3187075) (lf 7305793456577180106802) (lf 13758472331)) (node (lf 16711688377) (lf 1135019265948090384) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1135039061183922288) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 119859250946186) (lf 131952334995484) (lf 8707809062073997606972) (lf 119859250946186)) (node (lf 9445602264933595545760) (lf 11677368366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876131) (lf 1098953083654496264) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 9002749773083725561864) (lf 2105473) (lf 2105473))) (node (node (lf 127005875298439) (lf 131954482479156) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519691862294538) (lf 123159127523406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 90166329540644) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 7231925408891845099558) (lf 4765048839)) (node (lf 33538930286643) (lf 1080983770423492698) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810643) (lf 1008918479602712640) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 882810542673657912) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 13086654499) (lf 9003074055346641010738) (lf 13892706439)) (node (lf 138001260109979) (lf 16643981340) (lf 138001260109979) (lf 138001260109979)) (node (lf 1567320846287716380) (lf 9150593986731289870426) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 1099000917913403462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 12885450816) (lf 1098986069003272260) (lf 1564833)) (node (lf 13758963909) (lf 13825065012) (lf 13758963909) (lf 13758963909)) (node (lf 7315693637) (lf 1004406080392364044) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7748461248061741924360) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550758539) (lf 112162669617210) (lf 12550758539) (lf 12550758539)) (node (lf 15906480331) (lf 138554572243056) (lf 15906480331) (lf 15906480331)) (node (lf 16175177957) (lf 1004403883113906214) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 1098955282677694476) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188989884648439812) (lf 3309923) (lf 9002893904764476096550) (lf 1188989884648439812)) (node (lf 31339772796967) (lf 9663905808) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 1135019269706186824) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 1004410481660166204) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 927848735286345744) (lf 7453376419664914595896) (lf 3422740499)) (node (lf 68723839311901) (lf 1116994970222805020) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 630578720997998600) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 1004423677276291154) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346513) (lf 16107462768) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 13691732026) (lf 118210990497927) (lf 118210990497927)) (node (lf 843815) (lf 1004423672578670604) (lf 843815) (lf 843815)) (node (lf 3350935) (lf 9002893888271801679880) (lf 3350935) (lf 3350935))) (node (node (lf 1941669) (lf 963877535526600768) (lf 1941669) (lf 1941669)) (node (lf 43435743043599) (lf 963875879145439284) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 1098983323579875366) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 7748434241857140441124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3408241) (lf 9002920928561263624234) (lf 11476787339)) (node (lf 135802102669463) (lf 123154966773776) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956297302) (lf 981897982155374670) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554745) (lf 1004411581708681284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 10939170844) (lf 7305793462074738245692) (lf 14429905047)) (node (lf 1564859) (lf 117661435084828) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 1098999263142862940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1466531) (lf 1116999921649516590) (lf 1466531) (lf 1466531)) (node (lf 4899528713) (lf 113263120072776) (lf 4899528713) (lf 4899528713)) (node (lf 1621357445350457416) (lf 1004403882979688484) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3391763) (lf 8117306059743079727116) (lf 3391763) (lf 3391763))) (node (node (lf 11745452175) (lf 1080973874818842696) (lf 11745452175) (lf 11745452175)) (node (lf 13893181585) (lf 1008919572671742004) (lf 13893181585) (lf 13893181585)) (node (lf 2105585) (lf 105014769680426) (lf 2105585) (lf 2105585)) (node (lf 3260743) (lf 7748479277853414228004) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7305793448880598712356) (lf 286725)) (node (lf 8781505959233624260750) (lf 119860459233370) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758963857) (lf 1008926169741606964) (lf 13758963857) (lf 13758963857)) (node (lf 7986896979) (lf 1062972119015325738) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7305739413381651562546) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 112159850135568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 1080981572004216918) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905708437688) (lf 945863680263340100) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1515657) (lf 107215269134364) (lf 7453376421863937851452) (lf 1515657)) (node (lf 70922862567481) (lf 138552156323868) (lf 70922862567481) (lf 70922862567481)) (node (lf 843843) (lf 1004413776705437704) (lf 843843) (lf 843843)) (node (lf 2105535) (lf 6936606350433440595976) (lf 2105535) (lf 2105535))) (node (node (lf 10773348927598900822020) (lf 109964249595956) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 136352864600136) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 882795693293994020) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 6936777489418304241676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 8117513238520078680100) (lf 4630585349)) (node (lf 63225878470707) (lf 1008923975214694486) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026183699) (lf 9150566947541339553850) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 990896933328093234) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 3506557) (lf 7748524321546269409330) (lf 1140973575)) (node (lf 67623924949035) (lf 426012) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 9150548944137946316878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 108864469663814) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020239958042) (lf 11677319203) (lf 8707854098070271393852) (lf 10478164998020239958042)) (node (lf 680003) (lf 113261375242286) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 7305676339897124077576) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707295297670) (lf 112163273752630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221707) (lf 131955757547606) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 1062954526426628132) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 8117414146134136815628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 828753596807315494) (lf 11208351879)) (node (lf 64324987412517) (lf 1080987066810892384) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810629) (lf 9150548936441364922432) (lf 1810629) (lf 1810629)) (node (lf 8121147507) (lf 1004418177973239864) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143082815497) (lf 10939924496) (lf 846777890921480248) (lf 18143082815497)) (node (lf 9224227824150619963546) (lf 105557411659804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 9298240000213807661152) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 122609103208522) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 13423370312) (lf 1098987168514900038) (lf 1826971)) (node (lf 47834058006599) (lf 16643981364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 891789698409218060) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 7231970428395444469768) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1400997) (lf 1008908582051905594) (lf 1400997) (lf 1400997)) (node (lf 130305886871693) (lf 927853685101936686) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 882796792805621798) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 6936741473815424745508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960827576454) (lf 3260777) (lf 6936804527508742930474) (lf 109960827576454)) (node (lf 65424633258023) (lf 1134986279256293392) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 9298086864632337252424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 1004413780195098684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10109185075051814371347) (lf 1008895936393117712) (lf 909828285704781880) (lf 10109185075051814371347)) (node (lf 12953559227) (lf 1008911876090232860) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 860278797419986952) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 120959097602136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843361) (lf 16912449571) (lf 1843361) (lf 1843361)) (node (lf 8486466157489772093634) (lf 138550948364346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 1098955282677751820) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 990866690986934280) (lf 3326217) (lf 3326217))) (node (node (lf 15906349221) (lf 1080969474624847936) (lf 15906349221) (lf 15906349221)) (node (lf 16040714443) (lf 963880277192015924) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 1004403883382341674) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 7231952429390097743908) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3359055) (lf 8117450188125295378468) (lf 286727)) (node (lf 12953444497) (lf 131955087138928) (lf 12953444497) (lf 12953444497)) (node (lf 16175079625) (lf 918839889314185270) (lf 16175079625) (lf 16175079625)) (node (lf 7718199347) (lf 1004403883919212594) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 9002839868166017318962) (lf 9887580933094851559428)) (node (lf 35737953558581) (lf 918839886764048400) (lf 35737953558581) (lf 35737953558581)) (node (lf 50033349713947) (lf 1080983771027472474) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 990899676537126980) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 113260637044764) (lf 8707755018878469062716) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1117010363385823260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942147) (lf 74773166751752) (lf 942147) (lf 942147)) (node (lf 2056383) (lf 6567779555349635563528) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 117653516083252) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 14631403610) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960235) (lf 1004411579561197604) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 8117369110137863028748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3227993) (lf 1098968476817227812) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 1117010368419266646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 918844288031850560) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1098976173398417458) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 3408255) (lf 909824987169898546) (lf 5301985295)) (node (lf 103916399648939) (lf 13422362652) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 990900776048754758) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 1335348) (lf 891820484265033796) (lf 270351)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004396184787566604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 801715506368626696) (lf 8657969217) (lf 8657969217))) (node (node (lf 10994520702000933650442) (lf 1008913531129298998) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478226456770) (lf 131956025983066) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639378441600868452) (lf 1098968476817285156) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359023) (lf 882782498684698636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 7453331373773036159014) (lf 13356032135)) (node (lf 64325524299813) (lf 1135030264486920288) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1004423675531460664) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956873) (lf 837759150552727568) (lf 7305793459875714990136) (lf 9731956873)) (node (lf 35738222026781) (lf 119852807651356) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218701) (lf 122606687084582) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067245757) (lf 1062972121162809418) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 13825761358) (lf 1098989367538155594) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 13691699254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1004413776973873164) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 8117414143935113560072) (lf 3219847) (lf 3219847))) (node (node (lf 12684976293) (lf 1135009371618508858) (lf 12684976293) (lf 12684976293)) (node (lf 15906611405) (lf 864791188308672564) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1004418176765280294) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 7748398213060121411620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3195245) (lf 828755795830571050) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 102264245534736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 8265123239698251857992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 1004423675799896124) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5838659591) (lf 1116999919636250640) (lf 8117513249515194957880) (lf 5838659591)) (node (lf 138551351550138) (lf 927851479636181020) (lf 138551351550138) (lf 138551351550138)) (node (lf 106390194929471084095537184) (lf 801715506838388744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872510601273245884) (lf 129749620613208) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 303139) (lf 107214061076526) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 117660629778496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 860280998322323492) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453))) (node (node (lf 25841409253391) (lf 1135014321366990912) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 113263388508212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 882798991828877354) (lf 7584211053) (lf 7584211053)) (node (lf 3227973) (lf 828752497295687716) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7748524313849688014884) (lf 1138823)) (node (lf 131954281660560) (lf 1008919577168183374) (lf 131954281660560) (lf 131954281660560)) (node (lf 1008919579920498832) (lf 9150566945342316298294) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16443662547) (lf 882803389875388466) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 8117414167024857743410) (lf 1206980094170578948)) (node (lf 12953526455) (lf 963882480107700240) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 1117015866581385312) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 1062972120760156228) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 119859854393372) (lf 9002920938456868274236) (lf 12550627467)) (node (lf 17248559293) (lf 1135030259721961500) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 1004423672310235144) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 7305649318299359805448) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 123156241842228) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 16913105020) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 945846088077295652) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 7305739392490930634764) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 7231889380094826070054) (lf 4764803079)) (node (lf 133053122240674) (lf 1008926169741606979) (lf 133053122240674) (lf 133053122240674)) (node (lf 1089990970954113218) (lf 9298059838636526469184) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 860290895269298232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 3539327) (lf 990889780731117618) (lf 11745222795)) (node (lf 138001394393243) (lf 14630469660) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846489067610) (lf 9150593984532266614870) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084797) (lf 1062972120894373958) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319067) (lf 12483584058) (lf 945863679793578052) (lf 1319067)) (node (lf 11953940559313576148996) (lf 12885426228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827461) (lf 1004403881369075724) (lf 827461) (lf 827461)) (node (lf 17249050849) (lf 7231952413996934955016) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550791339) (lf 1135014320695902262) (lf 12550791339) (lf 12550791339)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 860285396503117862) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 9002902897670079692812) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 8707709970787567370278) (lf 40133315338245)) (node (lf 11363716799950764785700) (lf 1135039060579942512) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426915254343) (lf 1008918480139583560) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 1099000916973879352) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187981) (lf 112161125957648) (lf 8117450199120411656248) (lf 1187981)) (node (lf 68723570860061) (lf 864793387331960860) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 14965997631) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 115455096979538) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830097) (lf 14631067738) (lf 1098999263142838360) (lf 2214830097)) (node (lf 127007486189767) (lf 138550679928886) (lf 127007486189767) (lf 127007486189767)) (node (lf 909415) (lf 76972190007308) (lf 909415) (lf 909415)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443))) (node (node (lf 15906201741) (lf 112163273834560) (lf 15906201741) (lf 15906201741)) (node (lf 8707854107422429315212) (lf 1135009369000722484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119)) (node (lf 3178813) (lf 6936777502612443775012) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10403029131) (lf 3342701) (lf 7453367404769078444074) (lf 10403029131)) (node (lf 135802102669491) (lf 113259361976336) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 9298167929425630068808) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658034777) (lf 1099000917242314812) (lf 8658034777) (lf 8658034777))) (node (node (lf 1761431) (lf 1335324) (lf 1098979471933505592) (lf 1761431)) (node (lf 516151) (lf 1117002666804314140) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 1004406080123928584) (lf 15101304993) (lf 15101304993)) (node (lf 1007679) (lf 134155384815704) (lf 1007679) (lf 1007679))) (node (node (lf 1351843) (lf 927848737299611694) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098313) (lf 1004400584444756004) (lf 8121098313) (lf 8121098313)) (node (lf 3457297) (lf 7453223273088327909388) (lf 3457297) (lf 3457297))) (node (node (lf 11142328850567594852366) (lf 981894683016511560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893214353) (lf 131955086458932) (lf 13893214353) (lf 13893214353)) (node (lf 1974511) (lf 909832139498405930) (lf 1974511) (lf 1974511)) (node (lf 3162439) (lf 7231970443788607258660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3227987) (lf 9002902910864219226148) (lf 1597579)) (node (lf 63225610018867) (lf 1117005970372755534) (lf 63225610018867) (lf 63225610018867)) (node (lf 1080987069563076752) (lf 9298059835337991585850) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16846315731) (lf 1004413779524010034) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758505101) (lf 3219847) (lf 7748515314347014651954) (lf 13758505101)) (node (lf 136352328261814) (lf 8265105194513416765456) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855771) (lf 1135043459230433400) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 909835989198389318) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 131954482479132) (lf 9002956967253887303740) (lf 33537051025421)) (node (lf 1597507) (lf 102266258800686) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1099000913752653832) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 6936723444023752441864) (lf 8658067577) (lf 8658067577))) (node (node (lf 819750800901554310) (lf 138551552344116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 131955220676686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 122606553071652) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 9002839847275296391180) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 801731999043043366) (lf 9597689991)) (node (lf 31339638579237) (lf 1117012562409111587) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443400389) (lf 1080976073640771648) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 882806688410271800) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 13691543619) (lf 7231970454783723536440) (lf 13892968591)) (node (lf 138001260044443) (lf 16912449564) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305051) (lf 9298167939321234718810) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 13087801408) (lf 9003074065242245660740) (lf 1826977)) (node (lf 15369576645) (lf 14362001460) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 882810539720867852) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 828737104132898824) (lf 17249018049) (lf 17249018049))) (node (node (lf 15772115115) (lf 112163273785402) (lf 15772115115) (lf 15772115115)) (node (lf 13758980237) (lf 138555109113976) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091597) (lf 846767993639108646) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375413) (lf 9003001976861882023948) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188989885118226436) (lf 3342691) (lf 8707755006783841157158) (lf 1188989885118226436)) (node (lf 31339772796951) (lf 79168327090192) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 7896134315027861192776) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 891816085010505788) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 963859940119330832) (lf 891813887195267128) (lf 5570224147)) (node (lf 68723570810909) (lf 1135009369000722460) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 1004379691844468744) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 1062964968028889170) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830161) (lf 16643981347) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 113262180548666) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927751) (lf 1062954524816015372) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 7453376393276635529224) (lf 3178761) (lf 3178761))) (node (node (lf 1548429) (lf 981890282822516800) (lf 1548429) (lf 1548429)) (node (lf 12322848423038629232654) (lf 981890277923356724) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194287) (lf 1098969576328912934) (lf 16175194287) (lf 16175194287)) (node (lf 3408193) (lf 801730899531415588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3457393) (lf 9002956957358282653738) (lf 13624270987)) (node (lf 100617327796375) (lf 131951059927056) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486510664) (lf 1008919579919646798) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283577) (lf 909834889686761540) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237129) (lf 13086654492) (lf 7748515319844572790844) (lf 1237129)) (node (lf 1564855) (lf 119860458373148) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 891817738707189768) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 1099000919389798492) (lf 2105595) (lf 2105595))) (node (node (lf 1351717) (lf 102265520603188) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 117661166649416) (lf 5973286981) (lf 5973286981)) (node (lf 1621361843396968520) (lf 860290893927120932) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3375389) (lf 9002749775282748817420) (lf 3375389) (lf 3375389))) (node (node (lf 11745419407) (lf 1117002671837872200) (lf 11745419407) (lf 11745419407)) (node (lf 16175079631) (lf 981902372551442484) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 122606955724842) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 846766895805202468) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61403485310a3a14648eb918f23b2154c3f5874b0f4a472483791ff836a0a8411c51c9805647fa401c80321ea463e29881850a9243548eb91d90fe61d643cc854b1fde463c8ae4803830a01a429892031fde154486a832123ae47643f587ef0e961d4c42a88030eda439c042807b20de3e6c0b985870056024c28980c30ab647241c590dea3b30c8419948038b0a06149018fef0aa243541908069002e479487b8531100621541cd83d92416437c2ad83750a2648248ec90c7241b1afc2d6520b8a3614541c5836aa3b305cc0ba906f23b2422a904c3210a6221c43a987ef0665480e2d1818523ca05fc2a991872405481e436889d10a9480e0c290e700f63e6c0149203208e48143d2874b0f224782902c18521ce0214837858702de01a400b851d0a2a06cc0f681a2a407061403d8f9b0052021483785870b4647940bf855302de005c298851b0a2a15748ae87910e962154289832321be0e248e3418382de060a900c16f0052061a8f6c5850b5106160c291eca3e305bc8f7c24f030d4746190833a8eab161c2d44185830a463c87a8755218e47442a890d5005607947cd51d1830a3fbc0148f9b231e43d43aa81df218d463e2a585491fde00b486a47558eaa41bc0c2804521be156c0219047005e463c7f7855121aa00ac0ed8f9aa31f161c001817123ca43dc298851d0a32093c0c187910e961e743d287b9032a06d48c7825b054208ec8454755830a010c823817123ca43dc29891d11fde00b412790d50a9243d43aa8182a3a306142a890d5005648020c2d1ef030a3fbc8e8906f23e248060e88f9aa3e3474483791ef0086411c8f890d5030a3fbc02290df06ea156c191802f0a620cdc3f5874b0fee0d3c1ec85310a9643d419b87ef0ea620f40b891e521ee146c28b91ff0b0a439c1d983b7090a073c86386bf077643cc09184bca3ff14c419b87eb0e9621542a590f50a2647f430286bf2116476486351d1a3de010c82391f121aa06147f7854b21ea011486f83750646479487b85310b0e47428fec3370b5a47ee3f791f9912621c20c2c043208e05c42988184a3e305c42988551030a3fba8f7c04521be47c486a91ef23ef15447f751ef805e011486f91f121aa152487a87910e9621543ce8043208e05c42ad832323ca43dc298851d0a32065412d91f720de161c8f78512a3e31e643ac87f3064614c48f851f7808a437c3cc87590fe60c8c298875521ea152486a91f186ea0cda3aac04521be156c02190470f221d2c3ce802f02e2065412d87970eaa22348f290f70a6247c48fa81c9218d47d612791f38d7e18ca8f8d0f70a3a14648f7c605046e422a8f2d1e50a9e3fbc2a690d5005a47828e9d1d30f4947b628e851b0041475e1b891d6a3d71fcc3ac91e98f3245728f3c3d907ca437c2ad8037069d47963cc87590fe6153c7f7854d21aa00b419085310675478e3aa888d0c654786298915ca3bf06d43d2874b0fd60cea8eec21902ea14c428e851b0a2a392c30285130ab6157486f9047009e0dbc0d291db8cca03f414351d98a3a14641578238a3af005c1c18f3f2397036403351c180ee47028e4c0690aa2152c86a90f50642161c8e58f9b00f6439c8eb83370fd61d2c401839b07b247228ebc0771c9639341c191c11e7d475640191d3913a1faa8e5c55121aa145400f801723a60dd486f836b07ca154486a832121ce472c19d51d38a9643d42c3855121aa0c842a790f723a30cdc3f7875310e216b48e7c6bf239b076486351cb8fe61d643cc87eb0e96200c034858d07360f648e491c31fdd47263f7875310e2153c2a590f721ea16b42d486bd0bda43cc20c84cb0839471e1f2836aa30f01a42a490f50b0a0c942a690f70a62111c22090f321da1af424391ad230e0e728e2c803113a1e428e1c02b02e615140c251c180ea46fe08180ff02a546f631086ad047146ee33280fd08d546e60ad813509de1e1c4568846a36f04d441b88a50f1146d604b91b3900622743b451ab8d42129a2d7c32d235516ae2d784ff0b5546c608291af8202054a8d6c5850b5946ae2cf8085076546a635582c2a34f14bc2f586150e351bbe27285e907dd1bb637686ff0ddd45a603d80a08f4705f48b4475d8eba1e8a3ffc8450ffd46168c287a4a34b22b443d51a3913a200a8d0c74b0fed463e0038005048a463a8cfc7f7113a21828cec5870b0a3f328cdc89d0f4946663fc8804a317161c8c5519781ee054a410c755104146562ad834ea32715448c151918afe218e3a78862a31f0a8c302822e8f7b1d543de47f98e9e1fe27bfcf7f0ce23dea8c6c8071126207a8c5c86d0b5946262d691879006461644e886ca30705dc0c4518183be3fda405c759101545fe44e879c8f771eec8bec8930f4d45ee2ae857ea2f321348bbc8810eed45d607d8020a2e703e4010517181e600828b7c0a9019945b602781a4861f0bcc1874b55a2da0a541478b54a2db2ddc1488b4aa2d70db41f8836ea2d3186411b516581ea04228afd0f9049e3fc27b0c37507060dfc7b0515d82de06127d4d15f22ca45727c3cf871ee6091c7d45165a2ca401411f909aa2cf1c1c37f81bd058d457e8af824b047a09247f15165848209347eb5163890e281a8aed15f22b94586010852b0471457e8af8245049e3f528afcff50486423a8aecfe52106091c866433586420cd28adc1610619) (ReplayFast.packedGroup 6 0x48ae2c6922aa40f0cb490344378c4610da8e4c32d23914a3e29f9200a37b05f48de47f785ea1fda8eec32d23b91d3e191874ea38f13848e351a985fa46a2103c301040d0fbe27283ee86870ca41a144a389c2128a1dbc32d076d0ec619683b0875f0cb41d7428585fe0a12144c2ff05110a2e17f828a85930bf416442c385fa0b0a160c2fd058106960bc81a4834305e40d041a782f2069a119c17d046508de0be8236a51b0cbc21b419f82f2067a1b6c32b06d911be271846e88db138c236446b89c611aa141c2ff05050a1e17f8286846b05f411a423982fa08e20e2c17b03890dbe195836e86d70cac1b5436786560d9a1b4c32b06d10ece19683b2876b0cb41da446789c6119a234c4e308d10c7617d831c89f7137c27d44ab89c212aa253c4e1094d129627084a489531384254527d865649f293bc29b24ed4a2e2a79182a377138c8dd475982fa1d628edc2ff23b5482e2b7920a8f131e2409a41a38a2a49fc0d152898a42190a3e3c8990f8d4a1694286308313068428a8188a50f18c419c92858fe6223a941c04724f647822ddc167021116c62d885bb0a5d4a0608c91aaa4ff010c027838ea4fb013c2b7836ea4f702ec05b802086730c8419c52798a46006c8f0527785fe196c07a8286a4eb135c39884eea4e7133427d5167822e459a938c159059e49be0878126a4db04640588152a4d7056c42981270f0b1fa43c252698d460b0a279c4d709e517662ed85d90a5d499e17f80f50505499642588979132225a931c7010e121b92930c7350b821b9a92fc4e30cc20d6c236525d871e0f941b7525b89be059c39b84fa858b0bf4162525982ce13ea92bc58700da144c0d9885f0f5b1f6c3d6525580860692929c56d0ad21c6a928c1b70585493e2c381730ea51e9639a87a4a49b1ce418e524b8ab600dc924c57f00ba21a43b2c8450ec946960b181088f5f46943d75247815207e23aec5630c12099c28981950eba217a163c2fd058d491617e86a3058d490e38f862b0d89490629b857ea47f179c2f1852e88ff114423f523d82e601b40da523b871e0fac1b7523987060df4897516ba2d60e3a91bc3830a6e0ce291ac7090dfe1a22919c7210d8948c607b846aa45f00ac19d522d85fa185430c82c2a45705cc03981b4867714f419d51df8a7a161c190817300da00ac8ef47f3908a1fca914c13702820422913c54f0c8548962a386df0c85488e28f85210d5d45b62b7916c8f4f0bec3a2816b06391e7e39c86ea8eef057c39684d70ba60be405482a1108e213445688810f0e1ebc455877710fe48840fc80cb019a17cc0d4855d006a01b401185870a6606d43d587a7108a224c3ab88590f3e0054289819501d6193c09a86fd02161a3416352218ba60be405481f690fb228c452887ca43f1c94186521d89ae1cb427841b182e61814151822d0f7606c2906c53b2419486e29f858702e601b490081b32433466c3c8521786561394271836ea42b01cc0d947b9913a1ee2909d2130a8614fc89f5213a02214ec809426f85ee09ba908c3330fd921c61798870866f009c19b520f8656012405f836ea41705e4027820103454826139916ca40f01ec1d852058fba480e45687aea3ff21248fbc8a50f01479e07b8108a3cb1a7c34e852ea3c305e40d151dd80f60eca8b6c17922d9475e17d81e10639473e09980caa39301ec1da51c78d4a10d4253518f89ae058443884f1230f1f94427c851109d21c60b08310900703d40b2829702111fde34d811505551e962ec871a8f3b138417e86ad0e351d8631e86e88eb3188c11b47538a26481c2d6474f8aca00f41a8474ba2ba144602d84658f260cce44f8760830b061479f84650666439c3a5854921ea14c42888fef22ba1e543a988710b0a16b43a5854921ea479487b86bd088e43ca3a5c1851e7e43541c184650666439c19285310e961e643ac87f306711d2e0c28f3f0a223fbc23291e08a2314440c28f3f08ca0ccc87383250a9643d42a890d50b0a0e0c29891fc8d171a8c38d46878d161c0434345118a9643d48f291cf21ed1196013802523ee4352199c3330a36145c23283210646435486f83b907ca0eca232c333030a3cfc298851b0a2e119486a85511fde0ee41d9915d0f221d2c3fb91e707ca0df486f450fa3f21e52232c333030a3cfc1c184650fda1d3c3b081851e7e147428d8021005e0172232c53106710cce0c28f3f0a6201ec7cd80230666435419083830672061479f807b1f36008c29887f30eb21e6423290f50a9645747f744658fd61d2c42a87f70f4a061479f833321aa0e0c190808520de05cc03491e521ee161c8e4908b23ce4772199c1851e7e01ec7cd8023010a41bc0b9801723ca43dc298851b0a2a15442a48fef21ea161c8ae87910f2a1d2c3a9885510e208ec879843921da0c9c30185130ab6437c1c391c684771af42d64185a3ca43dc28e851b0a3214547258185002e01a440185050a161444301860521da422c19990d50aa215247f790f50a1e439c042807b20de3e6c01491e10f221d2c3ce87a5036a481415090470476096c0ca803d21be0e241b6846508c60a22287c1850666461c86a43339006143c0c2853123ae0ccc3f5874b0f4a463c7cd807920de479487b88030c0a422c288850b030a01a48e4c51d0a3247fa8c7c33123ca43dc401860521161444287850b0a0a)) (q (ReplayFast.packedGroup 6 0x4e0e10d82aa8f9b03c43e6538181fa11b29bfc0f708d94df6277937ba4e61b123e6c4db05ea194c10d826f0f9a221a96dc72325b54dd69ba84310e12129a9bcc32f065a12929bbc65304dd4dd621884a508d60e9c8ba5373908e13c29b8c3a7023212a299fc5d10ee6203c99f530ba616204a9b7c77d10314db60788653246d4dae02980cca6d34a940664c278d261a4461352c7898a4b1a9b3c7830fa54d9625a8780a6c70864143532587c60f842ad932507394d8608982aaa6bf024c9aec7710fe94d6e43187eca6b31c3c3754041808200829abd27309dd4b3e35092cea6ab1f6c0888691026a115424841698e6e05a29a9c1bd00414d46268879ea69f20dc424534da5724a429a5c30f02524d263c187e4a68f02ac06553458bda085a9a1d30506714c4e0879312a6831ebc2f9531385ae4c4a99fc37907c54cf60a9827f040d4cee8bb8786a67321ec2f953378e8a13ea99ac7010e121baa999c77110ed4cc632e871aa65f175c1f0532d8c3a1c6a995c5d703ed4ca64318792a64f1f9442784f2a64b202c3c553238056025a990c6ab058d4c7e0b5931d8e6e22aa90fc0a90ba6487a96cc2dd25b14c6e05480ca899f133c27d53198e22081a98bc4b5262b1c8c27852e185ba4b82989c6930559465e2719196a6231c9418786c7261f22343ef530d90b64c2e41384608ed7025c2bf88630ed54c260b09256a54f4a9c2f95307886248c2941c72d25064a4a982c79b0fe94c0e8bc84f2a603480c3b952ffa2e60a2297ec0af07c54b860ac92e0a5f71ab4255410d821a049a04dc09b00414be623892f7868e4bd632980f108c14bce07a8286a5e30e44957c5d1255d4bbe055837d07c54bb605492eb861e4ae406552e98ba64b04973c8850be54b963c288a8a5c718ec37252e1896a495a96fc0f505114b7602191e0a5b74a0c27851cfa39e04a296cc725061d4b5e2e883e0a5ab15bc1b652d3822212cc968c69109254b3e1d084a8a59b14fc965d28f2593143c2d652b382b64aca963c3a1258b046c35684a8a587056c27852c182b24afe397830ea57b02ac18792bb819a4ae63bc87e4a56f1cc418752b58b8a190437252b3a52647fc09452b1909e1ed292bc73124ad4abe05583e0a55b17441a383e2910b1f9c442416982d222aa953d2a709e54aae0208066a55313c4953c84f11054a964078772a547175c0fc52a190421fc294fc2e704714a763488490a53702ac3ad52998292042294bc4ef25071b1c939c88d109149b6949925da2f20332928d2510619495e18792518fca213c278524b8fe61e2a923c7ad0f19010601f804102a51d5e3ab878aa46f04d442e521f819617cc3bd8884a42b150494351fd815603328fac239051547c639184b509dd46e63ea8852a32b188c11c518f8d8a14ec363477785fa1dda8b7c32d24b945860b99256a2b7135c8dc48b7864247f20d1c17903451d760b8875c916b0df492541b1848a06c23a5c0250e9522ce0bc92829163150c8fa423b8a7608ea457c2f3231d22b60be91609157137c93948a589c249b2451c027246d1e9634f87a4913f0be4923489d8602494244cc2f3243d0cee190833a866f0c8419b48938b1a4852440c323232921462a191f0908b195c34047618e661d82115c175045506060b7818086230bcc18841f785f207da0dac173036906ce0b981b2873f0c941cf483982ba45ba278c4d709e10d2e191834a86a30c8c1a8427185ee09c20cac1710329064e0b8819283f30be40fc439b864a0e6a136c2f704d907d617c81f4835f05cc0d7418782de061a117c175045d08b60ba822c8fd30bcc8ad430d85e60c32185c2f306150c261798308885b0c9c216434d86460d321a7c323069d0d4e191835288530c9c214442b864e10aa249c4d909250f8626e83e08efb1fa43be47e78fd21f9a3eac7e90fa91f363f487cc8f6f1fa43db477b8fd21dea09ac85102691e0e4288782902f214440b47db90a220e23bcc8510ef100563ed80148f371f6c3cd47718fb61dc23b3c7db0ecd1d5e4228756908321144204833908a20ca3b7c8450edd21fe440887e902b220440a47b391021eca308c8990c211f0e44c87c2904f226441340e7914a039a446c8a5114520de45288368fa322943e847c1914a1f0242cc8ad10b11d6e456875a906b22b441a4825915a2092407c8ad101d1f3e45687ce8f8b22b43e2487990f2223241fc879107d20c643c88308fb321e43ec483d912620f2403c893100d1db6449876c905b227c416478f913a1e3a3a4c89d0e91206e44e881a8dfb22cc37e4887916e1bf242fc8af0df9217645a86fc90b722c437e485991561bf2308c8870c21144e42d851290af2164289485590ae144a3c7c8550a251e3642f85128f17217428941358f1a04d23c3c78b02691df63c781348eb71e1c09a40e78efa039a00ac75b00291d5e3ab80148ea31d4400a474d8e9a00523a4c74900291e060ad84d709e22124452878124dd4a561f283b6a3df05bc29d91ee85570bd415542ad85ea0ab2248c4d90921118626d846087bf13741ef43e389ba0f8a1ccc32507310e76192839c872f0c941cb442f864e10ba277c4d709dd13b626b84eca5031384940527582c249d2934c2fd24d146ae27091aaa49b0bec926525989be496292ac17924a948c62719230a41315bc904529382be4872948c73110e1) (q (ReplayFast.packedGroup 6 0x87a8eed3eb1585303617e82ff04691ebe9f387af113d11962c991dc843f087c74c8465181a51bc6c24c0d9b5a4fd45a386711b35119610f8e9908ca30340168e9907064d0a606d421181a519c232d4211cf2516c012837d006e119275cc5270c853a6617e82fb27de3ae46c28e1528d6090c74c93d91cb13ae69f78eb91aea511c6bc946d1d7251be6cd94211b164fac6708037004e0dd42ad94710fd6110c8d08d9508a20d42a23c2fd05f6090411e8dad27b235fa75cd46f1d72090c0f09446a8e3508419c83812471511e01694211cc20dd419c944727d633d29ecc6df05dd3ae6a108eb9005a4f62a37d3ef0c4e091c1268e0d28db0bfc17d8dd4a8d736141238e14a68b1e643c9876510c6016c9a2857ca8d300b49a1546585fa0bfc1809464a8cf00b41ba9342843f0bf417f8301043e386ca32c2350a420682a31c03700b9386ea1082ff0602385470d8d75033e00b4021943f19d93ae617e82ff1c364fdc75c546186ea0e0c606545780f20712a29c06d0125087ea299457043e516e9f58cf8843f087c440d3eb1a31087e10f802d28424fac4408cff23420dd4a2cc7eb06714f661ba93d89103508417f8301033e06849f5802f002e147c67f8d0307660dd41ec8880843f00b4190945b02ea1614a2c821f28bf1e34a2ec79b22b9516ea1082ff060215542ad81a7008633faa2cc02d2842061c3cc87f306720dd4606d3eb19fd087e17e82ff0446087c6065457a8a64fac6705453a842514c73c8d8b28ab0e0c9ed5453a89a3614013837d28a300dca27d441067151361be944b806e51260129428a88f00948f5544585fa0c04a21c59f010a0712a1fc383287d51063fa876700b950fe01b9428a87b1e64a1dc76500b950e60128247030150de3c78791030550d62c3878ea86716341cd53f195864fac9f8543186a210b4a17c8210ff94fc638a814b0e0e04f417f82fb0212112c9f8542d8a6a19c445a542b89ba02bc09a542980ba509e199879322b950961ec80c3284717b420c542185fe0c04a0fc56f009e069a72ace550cf219cc7794e559c9619c472a51c98b2647229d2c06f274a025aa0ec0170141506e8e893f30fe950669a48126a82f01bc3cc94158ede025aa09c3e50b5d4d0e9a18186a823156c1a5540f808a0db2a06c0730b1a0e72a05c06f012d50263118234a80f164c2e65405830250066e080928f77000c00281b50f7608ba9fbc61904694fb61678bd69bb301b404b4dd1854637162c3923c9b831db43ca4ac787020ce2562cac7158a0b445694dbb8ce22d1a6dbc37d0ab600dc1a84db38e0e1c543444d6b86ea156c9204d27805a4ed2673c60f01ca10b2561c2fd05fe2b0c9f64bcd8d0a2d1a5e0c8790f2d2b0e9fb8d6b1b8a0bfc17d8ac3047e36dc6dd829f020e19a4673802522ba0c0417d940095870bfc6e8830117820bf45e693f71ad637145618dc103be07840e48d271bb236cc94781ad0f2a37768fc82fd05f616b45e7c6b105dd2b0e17f82fb179e0bf45e682cf158537569fa829e9b8b37146ee85430a8237526e2d4051ad615142258dc4a80b464c6e2853d03ba37626eacd6b232637126e8cdd5020e374467354038a8618149fdc63111224fce3cd81869ba34fdc6b580251ba20bec9fd866927e60c0429c8385030250063cc87930eca218c02f8581268b030c9a24dd5a7f61c1c38a868527e61c1c09e8dd516864ffe22484fa9bab4fec9f9863d08922a9c5a484b51ba94ff68bc93baa7ef4a2c9f993f6a7f74fcc17f82fb168e0a7c6dd93f985262cda9fbcddd05fe0bec9fa8b47053e19cc6dd53f58e0e1c543404db7a7de36dc11f8dbb020e37441c28ce6a7e74fbc6db82fd05fe0bec9f98d6b047e091c1218dbb1bba370414f863d05dd4fce9f78db70e0e0bfc38a82fb251637741208dbb27e31a0414f53ef85fa0bfc11953ed846636da9f5c2ff06024fa6021819ea7cf174c2f953e585b622629f1c2f50d2621629f0d3e117b20b445e953e185aa0b6c60c53df85a203c4329821b051e09bc44c87c50fb94f7639792eb82ba4baa9edc02d27b347ac8ec532d8c424cb29ebc6930d8d4f562a68342a71318ec320923ea6d74dac1c7537b8b2a1732997c0af265d4c5e4108512905312bc348872302b64c5c16f937a904b057c055938909e51bc60558829104a205442383e30de24eea9e9c37f2481119602e8465030d4f4601a802700ba484419a53cf82361ab425353cd8e6618f4342537d8e464df29e5c73d0d094f2605880b300414f1e95c8310a78b043c34982aaa7870bac92253c18cc60a2a9dfc723095e13c29dec73d09f6132c20c534782be4d1a9ddc15f09e54ee63e8885ea76f1e6c3c653b58a8a0ce29d9d2730d914ec62e885f2a75f192c13853ad887612aa87dc6710cf243ea65dc577177d31b665d8c6d08e631c42578c7898db2bc425a8c6c997711dc2388cb3095e32ea237c0fd08dd4eae34892daa753192433d53a78862119a9d2c4b307394dde0789376a74708cc7d453a18fa21f7a9cfd20503ed4ade0b092b6a673216499c51cf82ae1de43c191cea73b02ac0ab9317273745e40655399836e0b1a9cbc0f10ca604d43e5826ea72b4cec0655393886211aa9c8c5470c854e3e01a8194a71b056c98b5367a6ce049a9c5c709237a0a1a9c4c3e1270f205442653858cbe08e23fbc21b0fed) (ReplayFast.packedGroup 6 0x52f627184e109ca0d9c1b4851f002e0edaa5dc02d297347ac8e854b7815e4caaa5ac47b273f20b43f648718e6221c405785d7273d4d462e59350a773024c3b687508d371a6c9dc87f6a9671cbc185530f82c21cc434884af05b64f9498786c4a84f509c02f54ad88ea11dc5d254ab8a6e528ca5694b306721fd43cd94ab0a8e460aa59c02d25163492a56cd591ad219c4a5654b189c613842ff8603251a354aa56d4a30a6e35ac43487f3067200b4a5654af865e10da2a5c54b230552b60ee8d24a957457469254a99a9249f469454a789c21394a52c593075d528e27184e506e20e0c1ba8cdf1a92528602283689ad714dc27184e51ad6352493e8d290aba15fc1b8838306d2011466f549f8e461b22a4ec6ad02360b1aa4dc5851cf314f473c52d5809e4b52a4cc73b0d111a2e39a868aa92f14dc20e85ed23b252569ad857ca9270dfc29b8e04a92300f40c94ceb80de33aaa47c27304655236216800d06a1522ea178428a91319c423c54878d42128aa42c593076551be2cf83b4a8c34ca48ae54258b0a515ca2d94250b51516e0378092a8af01bca1054458ab60df401b834ea84316141cd53f184e606929f5c6a30dcd4e3e2ae938ea74b156c1be857ea69709cc11b534586e60ce2237c66508dd47ce28b851507ca0dac8f7c01707654626037858523120e6a8eec029004a3c223dcc1bd022e0b02117c0e5048608bc3dc8186a3933554753c5451b4300b46d08dac9d3f4a848e84dad8a8a00b48ae4da18f321fcc1bf833899b7041c66d4d958e6213c2615c545005a061a3dcc7b90f21306e0ac934a98230394307842e95b750ac42e489b8fce226a10fd3ef1a423a7c6bf8d750e1e1c1c17f82fb239209146d68adb05aa0a8c10d82cd1ade304410f84490dd52b6e6bf82451b5a1c3c17e8707027a051417d8443089236542538da109f630ac61486eb1d4e306c16c8ada98570bf417d82db05be2b5a614cc29185612c456f51c985fa3a7c6bf93ef1aea34840e58d6f05462cd2759c87910e53ab644d87e706213a9e24286dd078e36842438d909d3f077c6904e998892368273cd1d123f616a2738c8b1178247ba730c3391c4f4a842164e1b89b610b2700c2fd05fe4fda6fbc5870b5a0b5c9154ddd8c0647ca6a2c6730c612b0e06a80668b2b035c05043c7878e472210fc2fd06021654a2b4189a7de4fc410f81890a7205fc70d8ac29a1b161c11d4ceb890e0e72287c50f0b5122061be9462843f087c44083cd19d622046fb81890a72087c561942107720f248ae8d0d0f221e643ca8d451d3e3ab48d1876f1a2747e46c54d0d95864fac6758df7031214e48ae8d0d1a26336a686c1891bee14e48ae879310c61e643b2855b06fa00dc2be85ed1a1a016a689c79523f21e643b787912346087c44083c9077237dc0c485391a26340c6c5d1ad0b0a4e92686c0c319f30c0417d821699d733ac6fb81890a722b0ca10830105f63acc2ad93eb1a320df401b934522b933ae44083cb043d22066fb81890a722b0ca10888100a645743cc87650fe6362c73c8d0d28c522066fb81890a722b0ca1082fd05fe0c0470081871102090c0cf81a127d633d400b851f19f251bc0e2833919d61fbc2c38ddc9c0337dc0c48539158650843cc87f31c02516c5614e058cf215fa700d461067122060c4853902fe2b0c0c38e99110137de56193eb03120094014802d043e33e41e68cda9be7027c10b4de98aaa06826f1c06f0735362e0c4802507060ce20c4cac327d6378c0c48d8b19c2008c6904d8b8312378c8c98d8a9bc7076c8ee8189043e51fc1e68d849b17362c01380231a7d362e67c802b19b5352e69594451a9533fe2ad857c95ab025c99991ac8313062410f8ad51b0a0f2c17e830115860bfc0d0851f033e005c0e2818915aa35bc10f802f2842362c6c293eb19c20df41e68d2100da51946ba8175064615546d385330b0e33fc2f684050b52522ca434cff82ea0c0417d8217290a101c3b49489290d2b5667f81db05fa0c0456182ff0342147c0cf8017038a37b40ee81d905fa0c0456182ff0342147c0cf8017038a37a469594651bc605d4a108df30646155410f870f0e0e381429983c9077238043758df702461b0c2c28adf15aa089c3a94cff99fe389a686ccf906fa39e267fcac327d650846868cff070a3a9a715c7ab0ede3762686c37d06f23432713c17315860c0417f81a10aaa067c0179465043e50840ed81dd03b238ac2f684051c4e521c1518e711cc234e42998587064601b42d4948ba91221b2713c70f0e0e389a715cac328ca087c387870706020bec10b80c3080e521ca458e279c2a34c47088e2b07921bac71381230d862be2a45c17306022b0c17f81a10aaa067c0179421054639c47308d390a66161c191806d28a61da4a44c74904521e3aa43c2fd16b50626a4381891585521e1808ac305fe067c017853728424faca37833928823382a42c30105f6085c061809f28a63482a41c6bd235952061518deca8ff00b40138ce0a8fb149c0e2547b80da01bc6f694451cfd51e601383392422016a10fcac30312087aa3bc7ff0f15491e2c69247245551d60139440a89f009ca275473a3a60ce2a38d19b036951be1ba838319fd06260bc82ff0602062210fd3f1043e51ae29c85371b09519e28f85cca88f0094a3153d990c615ea10fcac327e2)))) (q (q (ReplayFast.packedGroup 6 0x3b1c2208ec11bca4c341c283791a0e536c750530d89be1384981cc71244b31d42588af69bcb138c1c38ea108a24892669c4e309ca15742ad8dcd24fa3a82632d36f07c1305e28585032919108e21183490e912c2629b83830afd1aee055815f0d6b4c0c0664013890e0c946758809101620843c58013085d155e27184e50aba156c274cdc924fa39f2076c4870c0614d41928ceb1012202c43c88210f1618bc214842f0aae15642ad86b50d7603b4986405b9c52344c38284e30e261394340805b1d063a74746867109d231946e48c17090e2c24744837106f2480473e852106cd305e6e4814d09c61c4c2708a41089a10dc70c828b020e305c12e8e40961315740b886710a6a0c942438e8924022c242ff919110a9319674e8e8d0ce214d419284e309c2139493e8e7d0ab631942438e89065e10dc9008e19161217fc28c81750f1e2224318824723063622632c14d09c61c4c2708a41089a10dc9008521020e0a1c92a44e99d3a3a34338806f064a334c38987050d02137c27184d509c2139467e8023070a37946e4927d1cfa0e3c6328c7518e231ac1ee83db09d613a4245848908b2115c91b4de59d1a0e1474e86710a6a138c27081710aba00d42bf886110ce45fc3a48879271e11341978437240238642ff821d0c61016e6898e290a6e00ac8e887f50fde1e6c8fc805b1bca19c476394831b3e060412394dd1c49520e2a594831de153ce01b855b06ea14dc26f84e5292e030ca3c4de5a862379270fc4e309ca374c93e8eaa80b7016c2ae855b250d016e77b837f005614dc8e887eb23463b4c70f87ed10c61fd43b383211bca19dc33686791cae1134900852100b6041ca318d1ea9e3041c1c7405b99b245fc27184d509ca4a1c75e81710f1e16342c4858b110e1edc1b39217071600bc68f857d00b648840c954318a6e14142ae855b250e113401584e309c21394197843723a21fc443c862f0c621af4360943124fa398c75b8e1d03ce091c6c754319bb6370c6dc81e7048e35b2943c4e309ca378493e8ebc9bcb00ac29b832109c613846f28ed323a21fac8d18e1f089a0cbc21b8e3502ea1e3c2c2858d1e0607347054b0989be13941c98cad09622c22900c4e309c24a3270fc4e309c2142c2ff8ceb251a3b926f2c02b0a6e47443f587f110f211340eac5370642138c270832f086e4a342ff85190c5e18c435e86c1230648040b782470f1e38b470f8e130b1a07546f252018a6e0c846c98dab1aee360c0ba878f0b1a07546b94e299a26138c2708eff0a6a4804a188e9129e23b7419784371c523bac946860506fe19c428c9287048e460c6d254f19a263bfc900943108421132a77c0c30bda106aa18ceff0a6a1c1438984411dba1a04775867128620e141bc8d1729b63ac2a18cefb09c6139492084511d6249f4a6d8dd71a2e492601a9248a483138c6359225867a3222900cefb0002001401580231d22345c22094db1dba3bac758860308a20de4a184efb89c613942ae855b1d97375c93e8eb09cdf14e49004d8b890e3042689c44b088653c46c58ecb1df6161c68994c7054248f48ef87ab1d123a0c748880b19d5344e2c3853300da05cc221844b1cde344c7608e831c3e183c01591d10fd61fd440d94f49a27344c744848719d620244108c111c31344e01591d10fd61fd43f791a30ee2344a737ce911c52477ca7982a31b4a07647374ecb8896110ca788d8b00da05cc9208eeb1dba3b2c74883270b1a14dc01591d10fd61fd48cd881b244a531c71480e50c1e10b400a878f08a200bc2aa92171d614906225844329e2362c0368173028e1c349208ec11d8e3a0c29b802b23a21fac3fa881b0f3653bc28594f51c3e531c16381e72386364aa7ac4431d820c9c76384e309ca0394216801508a200bc750836924fa373401a838b1a0d53be40d919b064e01b40b99225298e387c072860f085a00543c78451005e155490b8ea0a48316349208e89090e33ac40688090f5a20846088e19244a531a920c58d0a6e00ac8e887eb2336468c6759225298e388492094ef1b3149060f38e69054648aa912c2a12479362e38681471be237e46fd8dff1c0614dc015848706fe47443f587f50fda1fbc8d1881b0ee2218c8fc8ceb1822362c2818de51c0e186411c82c7244a19a492054f18886112c044870509be138c38984e1039a0f5c77d94f11d1a3a247418e91090e16146418c8d19d611cc4048c9110421a2414d8c110f463862a78d4f129e6071c6d254f3864253bc91754f1864248bc3f791f90fea1dc43f591a3005614cc6c581c729de364a77dc08907ae1c1426f84e30e2613847678efb1de23b8474b84870a6e00ac6418c8d23a211cc3f58c9110361a2414d8c110f4638b2a77c02929db14e48f554eb8fea1dc404b54d389c21394a6954e98a160e72a73c03d0aca0d3aa72c0d7082d1d463a8880728ad538e2c2881f1042201c3f8839d00060ceaa70c045242d46d68da839ca9bf16142438396a9b7138c27294da97e72fd456584b117e55376a5f844ca9b701141c48368a9b30e341a154d7867a11d463754d589c6138427283af0a4e4a32a69c3bf240d53460ec86eaa99f137c27094c4a99b112437354cb89c21394a64c0850b3e0edaa63c6190471529e1de94a6a98b0eec269445d88be1174a61c3dd07b648daa60c8790c5d52fe27184e1295d) (ReplayFast.packedGroup 6 0x4804739928b1a253b8615091de9d9f0dfc760c01527a5344e77b8d131dfd296671691930a661c34382871325161b943408a591d8250c477d4a598b0e05cc29985571d223a7435e8a590ea53b06190858702e63b02739c58702e614cc73983211cde3bec76e86031d83492c9174e738b0e05cc2998e890aae39cc7484e2da32638b2739c3270d7a180c3a94e2da99638b43388dff1d1a3bac737c3211a1a47ec9174e2da99638b46ff8e8d1dee00ac737837106ea52f47554e6f8b0e19a429988b71c0e1ac42ff92269c5b38b49458efe9c5b532c9458d129c0f161c0b9853306420ce43f587ef0f1e47e42b985a89a2714cc74e8e0b00560dfc2c388b70d86076473b4cd9804622d251bca370a6e14d46898e96946f109c6d58a370056381a51bc007084e36ac66c8a370672381e8c98e969a27112c7814a379b5628dc9458f02946f1fac51b8ee1064e532c703817319b2399c27084e50c061e3c2c183b7002e1fac40d91a12306145490b8eb7182e11447784a37a4021dd628c9182884f001c19684e309c214e401484270eea28dc66c8e671a263b8421b84411c5a3a5c22183391e061fd4123879b1cdd399e27184e50aba156ca3a4d1389c213940b785391cce344c2c183af19b200a48ae87990fe60ce41dc8e969ccf00a429c8df98f224572689c32723361e3c91e860f0c060a8471694c71e0533661b894bd1d6e0de4778474b806a1d2a51bc775005214e451b915d0b0e137c27287990f2a1dbc8fc945329de16a251bc775005214e451b8dd919831dbc8f44a37800e1dd42c380290a7205bc26f84e109ca0eec1dc8cc10b5216b42f68e290f221e648cd876f0fe63714a2982a1018610741b883391d22155c68684b3096a3a7451b94c70f1e301c1118e18998300a429c945d10ed28fe66084b1198d1dd600394cb005214e40b784e109ca1dd4a6a83b1075e37ec00b85830a3e0c9c90b8df50ab638a43c887990f1e1fcc30191d11c16112c6f84775a9960ee401485391be238a43cc87f323a1109ea538006802b4d6c19c4013a9d64742003c013087a00547398533000e109c3ba8585147e111c66c8db11b12344c6cf837f116e1afc0e48d8299b339cc2c280070a6610f40b78cd922b937de2288c6a99b30c943c887990fe647447448e9d0aae180c3c74a3f8892004a3bac0071ce6364c224877490230e0c19b4775887a1dd46f287990fe6111c51f4775887a3b0429981071da6180c7228673049a4fea213c013002a39cc299843d089237e400980151ce61614037843d088e20446fb80070a6612b426a91d10fd61fd43f791a30ee247e4a2b839d28b6025c2d485ad0156055c08885ef0be21a4406687730eea203c41a91f707c61244093855b0d7e336422e84269bef14cc74185571d120c949458df69023004c00a84471ce610f4733832510223a2422485570a6637de74e860303b2071c72e8ecf1be1204600980151ce616140378053000e14cc25684df09ca0e0c19b88b70fd61fd43f7919b22fe468c3b891f928ae0e74a2d80970b52044406180c7018a17b42f78449083a0e3c1a283e3102220648fb87b7024e1afc6fb92872656064e2ae80350325399e299843d1bf33b046698327251607640e38ed31cce37e43018ecf8d7e493a003c02b000e111c7414007805200ac7398007088e3622003c5850012001c299843d088e155c744928b1d3a180c3a986bf03b23972739ce73005600a474b91931b5539ce767806f087a3b842238449291a3a5c7818ef10fea1fc429b86030ce21dc43cd8879012e18c43178de505be36ac0ec8e72a91b111c74b853723a1520e3f8883108fd51d675b927d1bb54e3e339824d168d03be1c19474802b004c223948301de005429b948c81df00aca4640158026520ca5c87f5088e4e3c3f5948d0fe221e440d81dd0ee21124190843d095a13546bb8db11b3233346c9817501ca183c608806f091e005421680970126029c07781570eb6367c3bf8671024e091431854b9a906111c8e8948d83ba3622a41c43d089200a429c8447290652e474e5483805214e49c7948323a21fd43cd8e6f049e091c0f08e12a90714e40b7938f088e3a0c74485571c320c9430782471cde1e443c7858d039a37c29c7c447297e11240ee81cd1a2605bc29c80291c521e443cc87f323a23a0c74e8e890aae37c41928603267716343c74e298052379629c915c9a27138c2728d891b6236646c98d73064214dc015860323a205cc2c687eb0f1e341e2ae855b19af35b493e8d8e947f3b047418d07064e228a213c02b0a6e0dd419c87eb2346515c1ee87f50ee2468403784d506a200dc01d809702ae4cec06640ed8e92109c3c7405b89be138c2708cbd19663244238833d18e1004e6898e2900b6379400984410e0a1c4c34080ed0882137c51f848719ae4c3419e8b05992e12c45824cd7870a0de468594db1d4928fe26f84e309c232f46488cb3067a11c498640ed89aa138466b8ef71db2121c6488a3f290603b2009ce291a26016c6f28441271e14d43388ed9090e180c00984e1171d004ea468e1f0aba004aa46c55b0027004ca41c58507963bc29c7c4df09c6138477b8ee5090e4e3c65894d719194e3e27184e108e611dc634833d19054dbe9b786730ce239329b7cef70cf2395a6f2ced326de37943388ec6a6df1c1438986809bcb)) (q (ReplayFast.packedGroup 6 0x946f247bb84e60a7a27ec04300cd109e28484fd1b1e109c6e180d50a72372c021806706e20e349ed8e7c89fb4a2c27e4509871635aa27ec4fd0a4a148c28f83c709c6139494385350f76142493e94db008a35ac6e483710642001c5168dc31ada34bc0b7802d0042373419c80790fd64cec6da47bb89c6138430186051a0210dc6de4509945a363c0b792870a6a13f4290851f078e14240038dc3240234bc6808ea1064e1e3c0ebc58d0b0a37d40eb8eb68a1322246e5853509fa14843dd81071a8a14223ddc247049a36f49a5850889fb538427e8557945a363a27ec4fd1b7a1eec28494e1078e14e42ab824d250e112c73e802d1c3e19e4767455789fa36f429c816f297e340419394e1078e155c6fa8d131cfa109c6e18cb71d42163422592870c0650da689c5390a0d341e016853923a1155e29c94e11b96010c0bc80071b8601e401083291cfa141e016941a89fb53846e58043029a1c4c10c8107050e06921e3c55d0ab60f1c66984fd1b7a141c083850889fb15542ae855b078e334c5168d0709fa1eec2848ed3250e112c70f8da10aad1eeea708ea48a0f1eec11f8e72878f014c0a6813f0212344c1c2855b0aba13f451683c71a0e0094731928723d2141c3f988a30896155a731ca2d1a0e00947338d1309fa141428386711df6228c2ab915d0f2e21e46fd8e629df713f48f54dbd89c613946de4ed38f76093473947bb8ab615743dd8e1e9ce728b468347bb8ab6157473987bb250d3a966e5804327e139ce225855709fa28b47038d069cc7111c77d4e07805a0dfc9a14dbd9c3a49f46dc4d0189c613946e7927d1d49334e27184e51a0249f467447bb8c4e156c2ae87050e261a046dd8e1e8a13138c2728e4324fa36f21e3cd490f0a28b400384e10aaa142428384fd0aba156c68392871b860f1c66987bb1b9636e490b802f008a33a401294390f221e643f981d71b6a01cc3a480e51b9e110419c85568f77138c272927d03ae156c70e824709c20f1c66985050a0637d403981e91cc60a8c0da87bb23361e444284dc389c61394a544d49800e138c2728d490aba156ca548d490aba1e142ad92870aaa381c0eb81e90a721c340a382c7046609cc6e58dc3242e093c017804519d2060c6ffc025287935267038785000e35246b48dff1bc214e40838d1f1c17009401a94289bff13841e38ed3297e3b94193853902de062c13981d7250e08dc70585210bfe163492a878f1a3e1d7ca234d499c0e1e1438287131bfe09cc11b852124aa1a04139823309ca138c93e870d028e39cc16381e91a910f561ea86e309a535260038cdf1e063522739c27304661394271927d000e0abc0eb8d491ce63c0e012942d1ab137fe7038007020e078c6ff4effa2fe1d7a739cd111c5a33da6ffc5391a52356466f86711bfd38b61278dba9c0f28b400381e31a49341e27184e51a0d37fe01292489ad7138c27294a09ac7053438987a3020e0a226a7c4e309c219e469ec45119651e1600381e30f0934be27084e500f60eda65bc4e109ca0f0c9034a2d83b628b2623c4df09ca0f44a724a3786f20dd47464a2d946e12b4003870509be138c389843d1aa634f46b185331a9e0a346b58d49251635a4a5884471a5e350c3408d591a52528c3388451230628b465b8c6b034617c44578209188d35ae69e8d6309ca138c93e8d291a5f14cc21e8d53064e111c2248d431ad2528ca588d2f0fd64762697c55d02e214cc6974d4f9a7a358c299843d1aa60c9c69b8dff1a5205c42ae84491ad219cca5884471a8635ac4308d2f8f1e30a42c28d2f2996353a701c5850f1d37fe69b843d1aa61c14271871309ca49f46a4928b0d0635a43398d5908a22ea2516c55b087a354c19384e3088e350c6ac94a308a215e451688612342206c60b878e9a7b52ac2238d42985305cc2999434946f1c3438281dd29a207740038a3703b635746b186c303b234f2613cf031dfe1b0c73b4a37800e28da51fc237059128de38684df028e13840ed81c703b235741638d2f1a7a30a41518d330eeb1dd411c4855947e2c623c2d4ab0896350a003c007294e28dc213800729961e146b988551b4a309c6c484411b32367c6ff844b1b6137fe29986710c0634347598dfa984f367c7378db10056161c036853306fe22dc19c91df0fd61fd4150881b0ee2531c04b8d770966304452cc4431b312156a658d730b0e14cc2238d890056367c1bf8e2c8f0b28dc299800729961384272919314b210f46ff8e030f0a37c42ab8e8902e6161c193885522c21fe40f683bb07620ebc00b851f242e39f41bc84510e9e47846e44785800e28dc8c98a591c0637fc3c294cb0892382c299802b06fe0ce43f8887909be1384338862f0d6253123c2ca370a6600ac003919314b237fc1bf83390fde47e43fa87710fd6466c1908e03095a1c1426a871309c205cc03685870892381c6e28093116e37642d4878f0d020bd41508c27021e0b5c0ab85ef0be215640938785110d380e6ff850b1c060dfc299802b1c5b22dc35894ce9bff10f46ff8ed90c06112477b4e03887a3a2430184491d3937fe74694cb1bfe0c8429981730b0e48bc3f5878f1a2715742ad8e1e94b3464ca658e2d14b237fc6f8802b1c0614cc1bf83390fe221e46898dfb2516382a6fdc6bd0c5d344e2ff92011bf64a2c3018d1294b3464ca658a590bfe) (q (ReplayFast.packedGroup 6 0x49d698583e28e9b12d416e927486670ccc3a652518e62494291cc72d09e53d6691c8f58a7a700b48e853c5804a509a9d5d19b24791ace3598858a72f15941a95381804a32dc1be80370a2145e607e82889f6b156c2bd4fb19f620dd47da5131899613ea064d17901913da62b294909133056416e8898998320dc3ef40958052330404a4f63a2623da47b183731eb54dce8e2839ca6cb132c6a7412b896a4e348ff812aa4831c8c9205345a6b647629a1c04b03494cee8ca828aa66f326c2398c86a657046c1644f61809e478202fd21100bd09e602582789eb33d847ac531b9eca0dd47ae5317856208e2986c4c508621132977c71f0c5619ea80ed01d06ea40423d0c7a10ffe1d3a13cc27903494bb697692ef1e2a0dcc78b52ef86f60e04803515982c24562976cf19201a0ddc80c52e98fd646841a84461868e1182898c37d070644c293ad275230e1fa28acc731264e1fa204cc67322b1025604c80030129499693284f2840b08142f552d9a92a0ce244ac8950cf53b3e29b8ece845f183c1175247864a491a95ac4db272d22de29e88b69bf714ec6fd528380564d1292bc4af27551ebe2e987aea4971cbc974524982ba4bb20d1c5510345490616a9364a45f14f48ec4dc382b6370a6b1c15f1ac531ae2588c6aa44f00a48ae468b85fa1a2a90bc55d292547ae01591d0a3d314f48d651dd85f250aa8e4c4d1256945860ae931a9e07057c92b4efb805a4772778c2d727893b4e0ac92d89d8313249674eb782ce479a752c321245d224e0b988928fd31cc43f44e839d063a8675089cf059e248a750c2d105ba240a741c9b913da0b5c48248118a6e2042739c06d1ccf161c0d94ac78a822b1a731c6652701398625a92829c9f192c1374e27836e5272703c4f1270e0f8a6fac7110e1618942ec4de1809a0da26edc04902a50f7e05583de9baf4a2ca364dd3a39234fa6e7c147028a373699682389b9705e4195856f23c9370e25884ee95f711cc57d4dbd907a207a566c2cd059e2b326dcc21b04a936d62e880ab0fca1de440b92ef019936862f0852e9ac702a49cd9292915f1cc44574d53815617441f14d4f82d64cda6a2c5ed083934be1dd808309320ed2694c7030e161b92667c7330d0131ae0888c16988f056c0934c1782b604a257dc72927512a5e26f84e118de2bcc25a8c729147138c27087858962320a37bc4e315f9181e22581d706460f1c51b86070a6e001c516878508862a5c37b8d591b3e3bc476c8e2502de00b430788a30f1e5162451c5830b0a34bc76346f7952e110c51680070c0e14dc0eb8a370dee34cc6a98d250c1e0394228802d1cc11bde54b844303ae28dc3c28a2d0c0e14dc1a283c70dee0e3ca6988a3005a0ce43f587ed1036218c0838443078e4f4c33c84491c8e39147078d8b1c9d228e1918d771b3236ac6c9817508a2183c07285851b411bde0038a2d03ae28dc19186f7020e2bec6bb8d991146114430780e51c4d2bee29b802d06721fac3fa881b0ece518c6858cf115df114467348a39146339254bc1d7146e28b40038607001e1e8c1398a9715de14dc1e38d251a6e00b433c8ec095df075c51b8607145a1e1400787a304e6110c54b8537078e534c5778d7d1c8e394c722802d08a2161419c87eb2342468c1a8800b073a121c2248e4e95df075c3038a2d146e110c00787a304e6534c54b87130e0a1a245778d991b26353c24384491b492bbe33c8537078e00b47604a978a6e4f6c6cf46f78e261c143448a370dee356451b83c709be1394a79949701aa344237bc4e309c21bdc33c8e471a6e1144a698c4718d239142438e4e8def138c63584511aa64c346238edc8cef124437b875a8c0f3a340eb8a37068a001c6a184431d1211442248e910cee181c1c7467789c61384634848729a63a0a303ce8d0e0a138c38981070d12390433c8ba8891f186432143db8f1e160c697434b86261eea007c00f1ba500e657d833d15dd003e0eb8379001e00e46e484e3000e34a42208dcf08a20f346294039801e075c1bc83c70e0a1c4c29b8039145a35b40b7834b1b9e10f42218dd70d023514986434b8646114419c87eb2342206c60b83510f1e00dc301860f19d237846b18db880771d6c9b9400f83ae0de46de8dc31b9214dc007803906721fac3f88879007507562598b0c80770f1c21e84431bae37846a281d4807300b45168d6c801f370c6e4853703ae0de41e38dcf08a2003c40e88210ff21fc41a880010671003e6e78db503ae0d146e1838f01aa11446e485371b7a37341bc8ccf06460f1c26f84e309aa13948ec87eb0fda46848d1886306a20d2c60b800f001600ec01c83db0f1e0e743038695090e123c6eb83d108362a5c64285ed02be15e409a867710b9370e0eb83790e0a1c4c220844b1b9e1a046a28451248136f6a698db5800e34a26d0d317085935166f086711ba53406189829e99af06dc9e144378ffe1e620ebc1d7145a109e27184e519ad075e29c84e309c2075c680832f086e110c2208dbd250e387c27482471c0d075e0038dc3084e334c012853902de0f1c1938d45250e180c6d0945f0b0634bc0eb8ea09b43001c6e184e309ca49f40f18d45250e180c19380071b86109c66980250a7205bc1e38ddb28be160c2c28d2f1b9935161938d45089613a26a2c42719a60094a7688a289d3138c27284e8996f) (ReplayFast.packedGroup 6 0x13642c28396a823137426d9410ab5f077478055ad906211eaad5c06f073156a68d1883aab4f078c6b355a5827211a2ad1c659246156860ed8d668227078c7804071a33601c40da81130e91567e2a483cb0685160633c83850b01018603091a4ab3b16141ce559b90021e6c65b40ef806a03baaccc73d24b152a605794a8ab2f460c28a92dca4a30584928559585fe196c38d546f810a51baac9c04f2b253ece83a837d1e493e3e7d783751f653df67be82471f1d564e2b7836aab231984236558fa65a08d29fdc54327f556367978f2d06e63caaac5c61f0c361c6aac4c5490685524630a86130e354a8e35294909c9b02bc9514e4b9c9a392c0a955218e625482ac3d1f70fbe0c22ac2c72f2a430584a9055838cae195429755118b6e5442137c15d04dd03f633280fcab030a6c96f53c78cb21a02137d3c70199087610e826eaaff1cb49dd4ead8e520a547568afaaafb0eac1f7557b8e661b92abcc38b2ac518de31b8cceaaef1964236557586ce53ccab9c56b0e35307e9f08c1eaae31cf427d556f8aee2d12ab6c179040d55ae0ae953ca6334c64145556980920da2ab3c15d061d307e61b82cd183d55660ae872f1b6a0c3aa54c5d7265e55640fc45258a4a52a2ab2c5d12a791186324847508c1546e0be80f52a35558e0228066875f166c1d7550d8dfe1c24342533baa1a476a07ec0fd1cc646ec7b0933aaac30594176924caabf1c24aaec63d199d556e3508a7aa64f1cac0b0929108ee4c9aaacc8170f694b9e39792e70615451e1be9146aaaf15241e585ccaaab2ab45bc82d716b13136396872318994a0e5dc84b31571166629e9282840b1664102552f8b4654baa49c65d292531263938c489157059c45552fd8bae4bf2563c027158d554e0128180a86f1974a1b51798cca45e27b0c56f1ec103b619380ec88bb137422e535589b24d52632c4dd18c9108e1918422a6eb4de49ba533d86024cf28b5d31322d548ee989923a96ff52b45bf5551a3f64762582cb051921553e5588b5d059e2daa5e0c3551cc518d65e08634aa6f010ca9b554d8282129aaa5c83d0fdd5526041849d023915a62b481a0a5531cb495485f2aa8f2da45c38293169922164429526840b15a4102554596d222bc5c155438a720df401b8510aa832dac4578b90aa7f159c1f585eaa9ef53eca7b553d910a4afaa9dc16102b62ab2785c3751e1522164429522a86701cca195539a50252123abc03d0ead4c1661593051a4d54de2b491e0aa6b181431955338c0618caa95c2cf2a55534e5b98ab9059e2d825bfcb87170611cc5bf54ada95a534a288c0250a22061aa98d1710211017e19b802700bd50160369404aa5f14f4909552da70e4cbaa95c10f183554a608884b1188d549e3978310aa4b15149ed426d8c9609b2a91c72f0be554869939290a54f1cb4953518782c21cc42799187256d4c4e1958329071d46e69c691b92625547e2a3848eaa3b08dc161545da86e5172932c72908e6499457d551b846e14ac8b84e4f8282052404391708e2f1c6438b8599038a53d403e81528263393c09882aaaa33131c3725273a4e6490a0cac03d032952e609c84fa95d70b4c16a8aea979302ac0548bc88f931ecc3e453a985be527a977d4b91885226e315871f02ba0a549f2889b275144c60b391308de71bcc977551787a2353aa8ac58f0b99544e17685cb0f3d54462e3852ea6a30bb49a840c9819213c2261c4c30dc94e5e01e9396951b1c8c7034a6785da1e7a52fca6705b60b7452f4a6794ce0b64546550f86c20142a86d1952375542e00e80a0aa130f3420b52e38e161c0c9715507a652060aa1cc0292871541686f837521a930661698c18aa0706f404354f5810253d2a80c5250a5217aaa7fc4b118753126394872b189102ce0598050a9fb44f412390a0a9f70dfc1c28f46a9f30b7c62754f7a2020e0c7a654f58b320712a79c56706cd53be28a94ee95bf1c2c381863b0dcd1f0612887c10fbd27fe16682d905b62b7a4fac9ff29e653d423989f493ff27fc52654f588ee53ca91dd23b0ace0e3a587c471161d27fe517847113fd53ce514847513f130c623b8473186153be28b85eaa9db190469454eb82b20b64a5393490249539616c82db16352c6616c82db1631535e03b807502a553561588232a9a72edc2388ba8a9a30cbc194844c9e1b0e0c78654cf8ce6455aa65c17b02fa277c99589b8a98b1314251549f8d2212cc088949ea97b12c4088915aa97312cc61d54b1902e1f92a55c34709e64e1c97e54a980320daaa53c15905b20c32a51c5210a4e17aaa4fc12725cb4b9492140f9850e0a1407c91e0a92f521425154958fa60aaaa49c43308d519ee38f815b0cf5524621a83a1094552360bc817d050919ee16f84b50c5619ec2775475a7c61a4c16b88a10d894d9e77882d7021e4d9aa2fc0250a2232da6d0c5e51b415176a23852ea8b310cc235846701f60daaa23c32f0656119aa1ec17d065e188c29754398a7e4572a1bc4332461305e21991ba8cf7212c4248897111a19ec379c6f3248513b660b84eca4eb02bc0789274a86b1a4408886c525ca049a93ac3470ca649d234dc4d90d3550c639484f2a85703f41455357a6ae527aa14c7290c564ece25a938d05be4ecaa13c7030e221a0234dc2f70d3549ae93584f0a8371ca45dd4c17a3fe305a985c137094d))))) (q (q (q (ReplayFast.packedGroup 6 0x57d2965c65908d54ab60db8206a4eb1a4490dc111045947ce0558471255a4e1cabf445d85f2117497e518582b612c42784ef382be50c2776c665285538ae7158dc49dd706fc35582c89dcf15747024425806e0c9c8d08749084a36da182c30524f93b76a458db69dab071c1034ecb802e019a761c533116939be1f28de0882f105c10a84149cd71d9ca314e238086472a24bc59b092e0ed26fec3e52b25366ead687fc9aab125c1d740e781ce1e225ebd1f306852f3e30193fa95d7005c8e54ad78cb65602364c2df0c561b22569c5ad230a48aa117c73f2bdd08b60ad84b1243a4d3c2484191832239ac11681e11dd908b60c88e6b045a077c6aa422d845e366c29f82fb05fa064473582ef045a1ac4562c5ad2bc621da117c1911cdd08b617e83010b0e16146fe94431d85074e56289ff15d62b5a0c8c19101ba111c17e82ff0466388c0e98ef3048a0b2c387870705f63b9c37486c117ae2f8c1678ad283a7064422580dc83a301bc09180968323064477681dd03223bb40f08e6b1b364fbc71182431a2506460c893ef1c4506460c88eeb03a237f429e802d045a061c3ca91f903a63bcc68b86b1179e39ac151822e979f0bf417d82ee845b07446fe802d0a7a0bf417d82431cd60bbc35895c522b906460e88dfd1aaa3b2c6cd8ed51cd601b401585870a7a0c840c482fd05f608b48cd8dc51ce606445e792ca832305c411182210f1e06443a4422d85fa0bec436822c9dab3744121919b0f224a3a765cd5503a237f40ec8e6b0546477a737c1d91cd50746737802b005a35540e88d9a9cdf0724735830105fa510c76181d31de614f40e58d551cde071c6cd4e6f80de1614121928f25961e643b7809705ae08be221822f1da9074e29e832105fa0c047378dfd28863b0c2c281d31aaa3a943f5818902e24fbc71186050aba1e3a0e9c1d303a239acaea8d9a9cdf39bc76e8ed49cdf39bc7658d549cdf39bc21e8ee69d973b2c775c1db1b353b767658d9b27de388c30280e51dba3a940ed8d549dbb161c29e8321031205c43f5919b0f1e076c6aa806d1ce6064401587489d970bf417f8d13048e08cc7114eb18436420a749c4e3266139fe28c85cc9cb349045a34e3d8e4a04442598c1a9c2b02ac9ee4ded81564da46a9449389e24d3c2494dd38d461e7a6e0c3cf0b9904c616a81309b0b0a6469fc65b0d1134864eb89d50041335629c8182981753bca8a47bd8e2254dc14447a99ba63482048d35d01211836a2393c902a5023e01481871b82023a304c51723050c1e0bd956c860b46ec8b642f18a3e0ed212ece631ec245e2115c29505b618ac12a40e18aa20d0a06ec0dd1b0a0bf477580e1045639641218b348457038406e8d850392077c0f08ded1a7e3a4c6e2919b0f2250e2070ceeb01ba361417e82fb045634fc01480e1048639640e481e11bda3a4c29f94390f2a47e4116c2ef0d62345a115c1cb03be3b2a070ceeb01ba361417e830101c20a8c6f69443039a072c73f8e931a7e161429f928f28f64b2c3cc82d728290386070818901ba36140b88e590392077c0f08ded1a7e3a4ca3d928f24361e44115818d12621d22115c2ff1665038617f8eeb044a2cca06ed3ef1c2a3ac466a818905fa0bc417f82fb1bae38f412e81db1a7e07640ee81c71dba39647498ded181608f46e88305060e07c40f787a90f7a08ac11680e101ba183430492369dd74fbc70a4eb19d624fbc70a8edd83b2071c765d4811cb13ac617e8301163d3a4629f850f2871373e2ae857c9b4b03d417f871b05160af46e74d5d8bae49d268bc5870b5921864308a2d1b491d5e0b8875690c3137c2728d5d2c023a4443083cd082a0dc443096011d22357426f84e5079a0e3420d8d1701863b2ca2f48618a7217b4a8496011d220f1c2be886110d646843cd915d196e000468b94db08823ac476e835108a23baaa84cd5d2c023a4426f84e506e2035ca845601ac02515468b56018a8a00b48ae87990fe60ce41b883751ad63ac2affd20108994d7e9af83369abb001c6ae4ecb89c6139401a80371d9557f62288db6a8ab1514a2a53578e464d5a9edc603085d4e962a49406a6530f0c0504db98a8a0e049ed47bf8a7232dc99493a482630a4410d86930c5604c43df8db882631f143e78130abf712d40ad937cabf318fc31c852eabef046401055f58a8e1732af9c21305dd57c608d86ad058957be14e95ed82ca0c72454c8a90fce0c3aaf5d4910c2e184c0a5846aabd30a7410b54c5874a5312255c14309554bee08d92fa8d4b1a94354852eabcf10c464655338a861b041279532abcb15048f555bd8a8256f2af1c79b287157860fd8f60abbf082c7b055dd8b22164c25155dbab6a56eaaecc1dd03c6348aaebc02b2b56475419c55d5849e344aae9c02910a1574626e84d900e616341cf55cf89ba136426d84d719620d5465555cd83ba361aad4d5b12b5212daae5c73b278d57268d094111d51219e4188866906720cc23c55c78712558aadcd5b90f2152263cc88331d16136c26b9488ab8b161c96455c383c2396aad5c4dd09b256aaae0c43d1aa156fe21e8ed6ab7b0ce495095bb8c06136426d84289b7b136426d8603096e36f421444b789b2135c25b55b98c06136426d881b085156de26c84db0c0656dc19d44b78d7a12daadbd2a1085156d640d882aab6720c43fe55b189ba) (ReplayFast.packedGroup 6 0x453c89e82391a4e0a8415787eb13ae420222fc52b06520cb445e90d50472349c15082af0fd6466c22f49818892586c4a348bda116091c87b445fa1ce48ac83740c9884614ac28d83290192440469387eb0fea1fbc40d879b23f222f422f89810c86590c224832f22320cb488a91211b1658c484a899da37a128a4c0c32d222a0ca488086b123d2172c891445f88be449245ec3292202349c3fa879b0fde47e4295851b08be449445e8643142611244869121096a566450548bd865e446419691150652440435891e922461b74890962f22c5117e19491011856251c1268107218d032621180c908be093c12489470892041c87b445f930e262426888ff13120ca4195832d065e267c16b82dd130224fc97d896f132a0be42648403133222f4689912f08be44da45ec7232979132605480af11960ff44c5445f86560cbc074845f08d22642064c423128e014c194832d065e22f44c3898911fe03244cf82d705ba260409692fb1a9e58c4982913a81930ca419684c90b9626541eb8089013e100c1f88405119626644c5899d02ae12c4055872d019122f621182492a4a251c194810721a9108e4ee8fd113c227947ff832b20320cbc812832d20460ca4806894713d23dec03789ef03a227ac8158fef089203fc19a902f08d21fac12581cd234622f44c8902d28ae108cace49ef8ee21fd419a49eb820e251a4f4c9dd03963f424f2c329201a00ac0e58f7a93c327740e48fd093bb0cac80c832f204a0cb48118329201a14ac18f817300e616344ee87ab24560a8411c8fdf05463ffc4f0839b81ca0cd43f591a310361d241cd834919cd2786194900d0056077c7bd49dd865240343f989db8a6e4762287c0250a7e143c8ae494786520cac7ac894693af466c9154947a626251a4e9c4cb13e126ee73587f4930b11241eb49718ba61744488c9752c3a280a483c53d0b5247ec19b48d38a36460a2dfc2ed045d13b64888ed3144506562b28194825b24fc00d801f06560cbc4b882f9025a27bc27685bf13ca2614b15890702b63484b24964507ee1324469840d13b627844f484b10e5a52ac8ad89dd01d211a24c2c4ed0036007c4e984071a41234e09689ef09922784088890689931324b1745bf89da04b40b489ee89db24fc10b812d13de006c00f8d210b7e1cd446984d12c5e590420489e101122794202815f13a658ac4838111096213b416586eb0d4626ec1698984825b04b448349a381521f460af80ca8c93114c248446182be4e6c278445d8ba64aa2096c9d72b02279409681570816234a096c12d236e27ac38f92f913ae591449f897105f21924ac089e508ba217c3e88ef10432221c0879649065a0cbc3be80e92c76277407889a308c2278426084a30e1249e41454461927e25c417c91b713d6192438f92f913ae5914ac089e508ba221c096810f2c921df4b1d89dd10ba1f6c19584b309224d5422f84cb2289117626e9646825b511c22e812d2c9646dc4f5871f13ae591449f897105f24be4324832f065a26ec97d89e109b2216c413958113ca1184b12445dac964be4197832d13764bec4f084b3022246dc4f5871f0c9224fc4b882f913ae591426c885d0fb612449688817110e59243be963b08ba2772b1dc0e92c75592e4eb958113ca591e1f989daa5f30cb4197869325f156064eb9645236e27ac38f8649127e25c417c832d065e135c0ad84b52b0213bc423884f10ba4f8c97c5645927e25c42e985d713d20fd44ed558188e6511eb1489dca36f275cb24893f12e20be4b2289e509ae1c8c0ad84b5288e2774b2389e102221a44ac0962b26aa274c1f889db0bae116e42e845308b646dc2485581a88e277449f897105f252f407889a30cb649e4ac05649927e25c405480af11a60fdc4ed5647ac8a2794196832f25f626ec9208984ac8b275cb21c73d226158c6b16963112495906194832d07ae275a3abc5850ead58fe13d81a4ac7b057c954563b86560cbc2345639ac7229343968a52ac731c9c3948a48ac6f057c953493f841224fab18d631149d58d617686ecac671bfc2515631896229127dfd0331fc209047f84f7d9efa3efab17c32d065e521ab01c6932c0558b6b1684b3096a28e2b16c91b095e245a324c32b0c9158ae197847708e227acad189dcac530cac197962781ee11a2a23c659288d589620189d2ac4745dc9b556218e6e22aab0fc63d29a11926322864926fe2772b0ec5e92c394be64dd869125f62782378c34725f211c4378561d86560cb405f83eeac37041c3435301a68e4c04a5b46ef817e1bbab0cc24f1fbd4fb616e81d293ff074c4ff93ecac2f1b64368871aac2b0f94a42561388ee584614a91588e9b1d34557560f8ad61994a07560d852e499aa81c1172a05582e557924116b558265558abf02622aa2b03cb5b02622e22b02c15b096249aa168c2d127ad580e25a815b25b556b659095ad16d9580604183b6ab8b15ac32c940e97af0ee45eb55ada70e4bf2ab6c5470d014dd626293748b1f163c2c8871aaa131d3452e54ef849a0924892548b8b9216e429754818cb64f3275cc5171d7151ee38887030d11404629c85370a664042a2fc673205d361639f8d84a7d71ce49f554318ad619641b7542b86560d6c60b852ea82b30f42398c38a6d300ac29b855d25b14d763388ff485272dcc1498b50a69f1b74a0353318dba)) (q (ReplayFast.packedGroup 6 0x56c26d84ad08a2114c2178e5f01c6049c3bf844910b24444391862e84570ca4195832f0455117651c84c5141508ae87f845121f902d6b14801b095a08ac05a8a4d14522864117812d0992117c22e8a4888bf0fd4505445d82b258744bd82f902221cbc1878677141602a41fb88e8816b08ac08884852c52006c256815b0f1202d45178a152c3a25e498482dd059e28c44e1863d0e661a8c93086e71456168c22e40b5803658a4242811104561e242568649016a4c2416c845e816b12b4455891705b21f144c5897d016a232a4bec32b065a0fbc38893cd051a22ba48bc4ad26112406195832f1f4211447d1467789b20cac19787e50fba04d433b8455221122ae05484710e620bcc0ad811109b212b43e582d911561d6c423918491570ca4195832f08aa11647e847cba832559a324c15b095a27d450f83fd2c3a23bc4be80a90c92296c2688a108c930bcc9aa86488f13056c49f812d0f1208bc4fa897d143e0ff40b282f9115602a43e5924d07e2134a3e5c28d052e4ad44da4789922e04b2115d629003612b411584d10f121f2c49f812d1202245e1178a2e9203084c10888ab015608bc0ad811112fa294cb1c8a5b05f2175c348862d08aa08b2455c22f11dd20de16e873102b6044493547cba6121f1616e82d9133d1e260888a4d149e148c0ac82dd13fd19263f28ed28c5b136409a878910ba20dc324422b803612b41158a0a8a4708bc09644c985b22662186c32b065a0cbc8838451222508ae088815b142208bc096873113120b64935401bac5218b400d891308e6246c0d3c4cb1219006e26484490c5a006c291822b060624fc18681a7062614ac11b832906560cbc3e28675207242147c2908721123f5401e856506e6279422892e88f8b14ac11b908f1f160a444d5430d8a564a7c14b8303127e49e4933422b859612b409682950e56056418687e10fca1f0c3c1822b1d3e1f2c2398f9713ae2912316c4c9059612b4196832f0c5a0a34189812d0f8a0a6c49088ab0fca1e0c9388e9f139a4bec52048ab8fd22264a538a4d14b61c7445547c5862604b414682cb095a1f1448981592b0e1f2e196832f24e23a7c4e192fb14491f1609682cb095a0cb419787c526ee24040ac83090fca1e0c9388e9f13424bec4d647c5825a0b2c25687cb0f8a1e0c3ee87e91f2e245c74f89250e4a0c2a7cbc2cb095a1b6c45584c7123628e474fc1590222049a48bc12d13ae289452289ad26ee1f143ee8899122d370e34887250d89275e196832f25f60bba316c4c9059614ac196832f0c5a08dc11c92fb13ae28bc32d8a2512260444224868527961c74b028a2893af11242958239055e0a84194832d065e275c74f845122963ee4814907f1b8644e274fc32906560cb48a08fb72266407c83d8dc380de00a42a2858d1f3247424ebc32906560cb46e18e9f0a86093486e8f9720d6275c8674f99a8e21faa74fc32906560cb480390151f963a7c7ba4dc386520cb419784511b86093480590211ef23f3c74fc54113af47ac4eb87ea9b870ca4196832f21ca3fb47cc906d21a601bc2c681b506e6474c693462d89920cac197862d1b8611247c5824d1d3d3e2e195832f216a1144856462d8c5a23862688a048c5b1324517844924ee26ac194832b065e28c4470812d051e423c8428f85210e422431691eb06e6520a470ca31122612b41738211138623840ab93669d3f421c22890889b870cac1978fdd08a23f6a5e7c029179d132622484ad099225beb14899089930b2c295801f065a0cbc6e188ff046e08e4a8d92fb132a132423a8471168e266414d865b279513264b7811109b60ca4195832f130e3a7c7c580651196055c26481270efe19dc3ad84551fa33f44896496f85e60be449f896e9fa30cac1979305202d19de41a84db08a2116433b4f8b822216ec4018999025a3dee39896049d3f0ca419594f09b870cbc6e18e9f1ef611447c54f7b86563dea7c5d3051fb93dee9828fda9d3f370c195832f08ea0dcc7ed90a71f1642b42a28603250a47aa6e1c32906560cbc84f84512139362e9d08ef09a4312b44868a071426056408889ffa8323b4a4f7c1470e3527ae01685451d3e362a142c65b0509032646980c893d30dd488549e58a8a47aa4c0c2491855251e1248d128dc305bc29f8585276e061a305c545297513be3b491a319d503260648371128e03644a3801b00cd132605584c908bf262cb0e896e88474fb44ff40c98846251c29580c90596182c4c4890d08be189c4f28a0b0dc213bc0838a1305d608e44c046e19416189c48682cb065a0cbc3708a1309a657ec97d8693137d279622f852b0a3611244f0d25b2b32190a22fc989128e041c22f460b8192182c21149dd853a04b2305c329065a0cbc30584d1089a1b7c0ef83d693030ca4a9290d5047e4282305c9470a56146c194832d065e260422686270c86041cb2189e10c16277443a96310fe6349c89d49e192b60b2c4a3832d065e13bc484806513ba2314b16891702be45448a6848d26f9182e194832d065e2774b18860b2275277691a84a28c170cb48a691e903c24552277c15b06520cb419784b50e4657ec9ab913b22a24534a1a84ef0c16538c217884923ee04324c0c2cb128e14ac28d84c509962604321810708be23fc4cf899513321c8ca9491ff1b85117e2958329065a117c126823f2172) (q (ReplayFast.packedGroup 6 0x8b409587310e461cb4096863d0426295a116c01b29a104ae31e8627003604ac11684b512d904ae0ad801b06520cb4522899502564ecc04485a307ae281a116c627065a0cbc97d93790946531c085868d24ee311c3bf87830f9e229c362899f13a24e0c4db401f865e006c194844d0a56146c4f0401b80360f4400d801f0b2908ae14d9480834f0b74984411f88921a1a078c47f08a2039430795b50859039e241939f0669006e469801a816b1c94137401b834e039c20280b5045611c407381a7023e136c227801b043227d493b84d1098a2694500890913ee0bdc07887230222056c1fa840d230a27cc1cc88d48457039c0d3811f016a113c00d8219045a27e44fa9277098a26bc48d8a3901e2044411584db07ea103450c88e9068e055c0558787102a4bf4106897a845b039c20281a681cf069c08f80b500360e74073822d04560c7c26d844f043212b44fa927709a213144d78a4f123628e4329872102221a4442e885f0f0622341869233024e189c0ac89dd0d0d0c3616582dd0a4508b608f81a7073a039c194832b071e101c1f883cf00a623a450c8349023e02d448d80ab02ae08b449f92bb1da508b60ab872101560c7c26d897b019a1dcc8bb9203101e1f8c0fb92fd1da606a422b812d03d64f8c17389c884570bcc17c893f12f5039e08f80b5003608642568329065611c4073838f080e0fc4029822b02be4a4c426885322ee1f9c06680ab01520c3426884ed127d039e396847109b6113c4fa927709a213144d28a01121227dc17b8653271a056c348884701ce08b442c439d823e02d426d801b04322924239847114a627f426884c524ee295c48f8a3d1366044417b80f102b6101c1f8938d11da28741ccd29b108d0d262688a4e863f17442e98a192c3a25ea186c97707e225ca116c5d30b9e1bec37a84db095a0cac1968111045a11543ad80a307de13445118977106e24fa115c47108e6136c46a88ef24ee134426288cd11e6231447282f70ca61a4407383f111b9039e39685d101cd069e08f80b50036282c2398471142227c40d3863d06520cacb0d838e834f086493b89a709a60cb419792fb137e086c4c4411f834e100c08f84cd016a069c201840f1426104446c8a0f12e21c8425f8a070d2208ac26d84ad121a055c088935508b508ae05580a91221069e05a801b099a08644e9847509b612b426584bf121a28445038a1324ee1a444d382f70ca608ac46c84130802283c50189710e420d1c42c86fd0efe20540d3422b81e20bdc348811102ae08ac501961d07fe25d450785d301521c84316422b82ae03c417b811109b602ac1a3877d0eb620643bf81a7a5fa25d449f82dd1d3d047e17982f9127e25d205ad6290169039e115885c816b02d416580e7061a28bc08f8913034e1314502430d861a28a4b218a04861b006c05a80e7061a04b40b08a31059608644c889d7144a0c7c12093e50fca244c3c19528863f2894518930f24ee0a3c4d5430d9322086493b89ab04360b9c4e140e7859612b426684c7122628a4512815b022249ac39882ed025902d605a88e1146102d650286b1016a28bc48984cb098a039c51441a794520c3451240b59226006c256822f025a02d451884cd14524c2416c8990816b08644c880b524ee26aa05ac2dd065a0cbc10d828f1386226497d87e5144a1e0c74f401bac5202d448980b5003624342688924803702d400d81a70692246c18f847312410d26256891b08e62484117930902590c7e117812d05b623fa05ac0b5063e11d41a48399099a0e7450082df130d0e661cc839d816a0c7c00d83490a56132c26684bf142611246908989025a18ac3d38f8b052e08da1ccc3490732132c4c4439985be100c2668a12869302d418f801b08e60cac1978a0b09a2293c1a48449133218ac88f845122210d2623982df13310c7e05a9629023e28a450284d1098a28c4073ca2501ce0c36518815b293e25ba115c84f2309047e2658a0481cf0b7c4c840b581ce02d400d84cb099a1f14096822f1421039e05a801b0996284425f84cd0996348429140b5ac5212b4196832f016a039c5148a2502b64bec26389c326ce28c2073c0b500360cac197845d08e2039c480811f045611447ba824f08923eda115cf79049e11247dc411f86520cbc08f84511ef24c147d6411f86520cac7d593051ee9039e238832906560cb4197822b01ce047c1869305226a1144895430d86560cb4197901508a2408208fc32d065e047c2289021049e11248a5411f86560cb480a824f08924502073c47101ce112422883290656047c8039133049e2f3a08fc06f0a560cac01583350fd61fd43f891a30f3621e41ce84ff0a16047c7c5901f28d2260416c90e3046e0a5c096411fa42a0b7c31740e788e20ca4195832f0892039c8a19017225a093c98240e780de047c238815b09b60cbc22b845901ce1c8c16f830d00564c1419a90290fd648548d194e8861b01bc194832f20163a1489c80290d6e21449fd87910a16468ca61839e81cf0ca419780e7201644e412780290a8618d442840e780de136c18f832f00560cd43f587f1234621e41ce839909fe142c286834907ba18bc3a48ee301cd08ae238815b095a0cac197830d00de08ac01583350fd61fc48d1881b10f20e74ace84ff0a1616242c58453223a4b6c31783cf223e284431e8a1288a7) (ReplayFast.packedGroup 6 0x99c0d6895903e6135c16886b105f205f40bb816d03e2063c0f78fd704ca24ec39892b70fba0aac2ca810f0552172c45c88592132193c29f875285574adc3ee87cf04ce063c16882ab0d2e1adc2e5894a8d6f05f40bb8fd705a21ac40b690990a7e22ec3a9426582fa05dc7eb82d102f61ce4109895d1296172c0f595ef079a258484885772a4907be13381ef03e2135c17c82a504360994398812f825e0a16109893a83e705840af815b120a0844461412f8e5a266a08ac1150d6e278c48c8a0902fa05e47768a2709b605640bd82d124d2271c087826702ee172c0f58089013e239c054812f0fca559c184872b051a0a14525412f85a2099c17c817d02f21e0c09a812901d2231a08ac6b702fa05ec168926902ee04bc08581f30b2a172c0f58089013e4adc3f28779114e240c4618115268e2454760890e914f042c0be817b05a249a40878111119e27149a38ec1138116560be817b05a249a44de810f121507ce4dc810f120904be35b8267114e02a409788d1042a234a097c267114e02a435b8177003a05ec09788c3042a23542ca88e0825f229c95b87e50f061f74398812f09ae23a40bc841304ce07bc0be903b03e605ec168926905f226f415388590c8a2392474c17705a205ec2e581eb01120492453c6b702fa05ec168926902ee229c48189b90e6226f42e581eb011223a460d48e182c2238413348a78d6e229a474c2d102fa05e4256933511cb03d414548e1923a174ca9e48a785a2238410a88a71295238649d87312a7623dc26b82d104ce0be40f6817d02ee05e40bd8217256e17043f281eb026a0224074952b118f0a2c25693348827104c109841305a2099c47b895912ba08442e9872d118e48843da9203109e21ec94991850be612b44ab85a30d421e7a41bc2d3132d104e20989e3106e234e46a89d4906f0b44133817702f608542e088d103d60224a85930107ea2762209c8d3106e104a46ec2cd11f916562d185948827234c4ac8161256e1f943c1841311aa252a46cc2472805235645382d0882705ec0bb82d10b8207ac044841311ed234e0be817b05a249a449b48cd85b225fa453c5cb114d232e2e9872d26824882462c8cb096a2312465c915095e2462462c4b314691d7634686910d26532a1f1c2cd07c51d2639295671da6230a156c2ab0eba0ab21f1c28f1d610b463a483e304ce2314168893b1d420854453895d0b46492c47b42d18e92099c0f683e305a2085a209c10f02490b461f18e83127625a449b88f705a2104c25a8958918b05dc00e817b118a0f8c13381ed02ee1474294817b042e173406b81ea918b17ec2cac59503d5229e13381ed02ee05ec6f981ea8827104c33b817702f607ac2e1894a85a33b4c3ef888d0e4a043c0bb817b05a2229c60d47498e9225a2455c40b0812085a3a4c3e30e9224ec16e88f68e930f8c0be817b05861a3422a81771276255c47b8159096638f4453931087c7084410983e312b2231c4ae89690e9224dc47b869302ee05ec16b84b5021e398495988a78b4602240f547499176099c0b68777271a23da35bc17d02f258321f1c969042600641f1874900cd0f8e109895d0e42231c453817702f61adc47b83e303d6168c133895d0ba614a4201955707e617cc4a1894f11060f7440b92fc87c7055c13385d3015202240658773101e100c1e683f31286253c1ee83e28ebb06b43ae48a7925e0b7c47b474988061ade0bb851d0a5205ec2e6950b03d50c1e0b2924c84cf1d244ac892904161adc494826712760b2c183885f926e20de16788f684cf099c35b893a902b03dcabb47898c7a1a1a35bc2091251099e39882670112231c49486b70f124baa133c9290d6e099c46387898156253a133c26712ba24a435b87490836107495b87e310fe1f9440b9309095a1e2446d92d70d6a0e442d187c5867a0f5a3c4d2b70fca205c3bc816112521adc4a78d53068a0cf49b54267841a24a2132c2a704ca099c91b478782c24aa23a4c94b08161d221cfc15d073d1d2649482090e911dfe0ae95268e93252c49484cb0efe1d2427d817d02f205ec09c813b26311dfe00c840300ce132c0bc817b2b3244c40b38703053e4a64103430782fa05ec16082c302861c2c183474982fa05e40bd87010e060a2c0a482068df70574ab246b7817e17a418346b58ba2548a33bc4092a1519268949001048e425a31ac17d02f60bac934462d83c21b922e7c4b31d3d115608d84548b17178c10345898e5609ba295cc7715ea12cc6374523ac1e4b7a28dc55d0a7215fa286c6570ae113fe25a88ae89db072416444c99206271c25889c488bf23f44cb84b11325117616b8be288b7056c0ac8157152111560be817b0d5a0b22229c4312b4510362fd81ea87bb0dd41be8f46873f36d4a93439d8a820ce21ccc3ef08390d2605586b486671c2c374432f8d460bac930432d8e121ba200fc4dd003d0cae199805c865315d43a9431f82c23ab2186c4d1089908b60af925c825b175ca55412b85ae49ba064c2c1058604dc37f831c803f175c56d401b819258a400d801f12b5006e4aa847312ca23ec00d82cb061a08bc09682d9045a267a00dc95508e2006c194832f025608b42268627063e2804095801b065e0ca42268627063e12c40888c4723ee2124116815b243a295c2028a12863f12c40ad8723286908b600d961e8257)))) (q (q (ReplayFast.packedGroup 6 0x57c396884f0b4e135c00482cb05f2381c19185630eba217422a810f0559158e00482e7125e14b6920893680e7243c13380a90ba6057c29687b503f248842d285a70e5a135c03988190ef6033406580351176158a039c2670152174c29687b503f248842d285a70e5a135c17c816d255e354c1928073007a17541be8563268e358c3b984af0d722164992864f0c9a1e822eac2670f6a48849578073064a354c05485d303f215742d285a702be1cb426b82f902da0d244858379095e1ae4a06932510ba201432391908ac71f4c00482cb04ce0be40b680231c563764349876910ba01c4156452d8b4a057c4278779102e4efc06680cb00464abc03791b481a7099c00e85d3003e02a439684d700120b2c17c92e12ad64f749849187256e07c42d386b90fca1f7442c87792406158c41c922100460e14036866d0ed502be1768216803f007c4ac93651295007e00e82670bda034a00ec01d003e02bc29689590baa175c109845580120b2c4dc84550c6a277c4f681110e4658122ebc0090596099c3989309256e492425684b509621f9404488170bae27044e789c5137a4cbc39a85c10d420aa41c883d7087e128a2ebc4550c6a290a2eac0090596240c2ea845505ce248c48288c5261114b6057801d1186239c467852988aa238c088800905960b9c7bd88d0815f007c00e80090596099c17c852d1186236c473815b021e084c26e80af11a2461c95b93090fca12b425a84b1102e04d447888e3265e4bf422c86a1072214a2296c01f042614b449d815f04ce02a400482cb0e62461c95b930924921f943ee8779102e480c066802311ee253c25884c08a5b00744ac4529894610c446f44c1a65e4bf4a5b837b281a39ac406401f923a099c475801d148e286c00482cb003e295426089e70e62461c95b930924921f942568a0d01121de440b85cb10724cbc97e837b07221f144fd44c185da002200fc009059612d498489e705ce266c92089ca803b007413381ed0032030449095011436588452a88eb123a055c26e82670152137c17c852d003a14a44cd85d705f605ac3a2860113961a4c0878a0d098228ec08e86af02a61c6c0748645026a007c3e9871f0ca22944aca89b0898313046a7460185ce00222ebca5511d624740ab82670bae1374460800905960be417789e708aa1c943a48a3b24921f943ee87df0d2212cc045808d0f061f6c40b9203111a216436286c7021a463c96992fd1c9a158c3008756924310244a5491f809a376a48dc72d2585246631d84350899245e11c8fa8922b02f40104913aabe1d82488c1972631243626886ec9133044494e8cc11131124e088815b0925242e0af926c8cbb119c731865d046d24261069442869f51dc1a7490180a2008215bc2b705dd23fe35282bf023923f638887030d0523ee25f84fb02724e4a3d0c7a1032923ce2b395728037006ca4548ef80365442476c01b2bf11a9600d86a491d3006cafb48e18036560a46ec01b25fd235e00d953091ab006c72748d380364d4a466c01b1b41231e00d8df4917f006c9c448b980364f22459c01b247d010600d80408137006c04d48a7803622ca2d8c01b0b61176600d85d890bf006c8f248378036469a3fbc01b22e51ade00d91708cef006c8ba402180360082297c01b0a5d194616a87f68c6f1af42d545d58c6a240a2cacd0d1d6637ea264d1ab05dd117e0ef8008884700ac19a4413828a27ba1e0c15d06210b4618184228557138caf542a98d42546210ec0eb04390a9e2388d5c82d319740b4406181e60182152c07b26510a161e093a484d3195431b42658e623132113c4c5254508961c38bd683e7006c0f6826724f507be0ad926a835b12cca1a41ab80525012096c471025905a62909458822b05cc92340ad895e4b42004c26703da002408a80ad042d045608a800985a205a4004411585a200240bb817b0b8219dc0f540d383da085a056c2d1263e00260be817b05a249a400480d3015a06b4004817d02f60b4493489cb123a0b4c4cd40ad815a0844004817d02f60b44934826702ee04540f580890356358c46788c305a623220d5c0ad042205dc0bd81eb2a1600240be82d124d212b4a8986a10992117c16988f6822b1cb413385d303e602b4181800905a2168c2e592a90356242c091921e815b02b4004890502fa05ec1689269022906b6004817d02f60b44934885f050904be3f2877922c104564dc82d31305034e4e38837123102b60bd82d1001205f493480ad11ba240a056c17b05a200240be9269059e2332004c115126a05f40bd82d124d224dc20982d10d62099c0be817702da05e40d681ef20763f0c113821b015a174c2ea899b0b82415c29f85ad0ea621dc00493f2815b05f40bc81ef2076086c20982a7054a099c0d6895903e6135c17c80ad01a607e409787b50f6604d413486fc81a70b4413380a901a6172c0d5c9d50422235a069c17904ce104c05781771f860b44358801d02f607ac82b853f0b5a21b443b91a30f3650cc6158187209e412c012932901a63c7a056c17d02f207bc81d8225044e104c15382a504ce06ac0d6895909ae0be439892b703e21f943ee80a9015a1e0c42c865104ca415c0bc81771f8614fc4ac81f305a21ac40b68753117223a445f426582f205dc7e182d102da172c0f18f81005222fc9dc41f1a56e48140fc41ef8826) (ReplayFast.packedGroup 6 0x339a296ce8d1c4a14a62a2823f0a0d016e2968d1106ee3a32007c00f0316075c1a4805b067a138c272800f24fa53c2276c64d1cee090c71a41e989da0bba02dc00f0e0a137c2718713020e1dec34081e90c662dfc007877b00b612b438687050a52352437287528c67137c2708beb17d212c456445ad9a3e091c678452d86f60dcc67e41e986f20df4688405b8692016c29683412306016c2d6852c80b71ebc02d800f031612b419895ff0bfe14648c18db1084e367c2a0837323b21fc443c86330d8207a46c147af801e1dee0c5860680b7016c29691930b5b367c007818b084e0d2419e85ac8a5b28b46c4405b895a0cc402d852d2bfe14648c18db103d252fc6bb82451b0507a6007818b066212b429695ff0a32460c2138d9f06e636c42a091d90fe221e42ff85f30ce237ec0f48daa8a5b0cc4221805b801e062c25686070899003e516852d1ada003c3bd805b1b3e1f2c6c48d6b1b1e0dcc29b91d90fd646843d747cb8a5a28b4007877b1ad6363c2d6c05b087e366422883790692138c2708c69077216b23bdca2d0a5a016c3bd844b1b111dee516852d1b3e33943bd8d6c8f5f1d3c52c477b87024f42296c00f00b6112c3bd8a370f420e0c1bf852d1a211e8651b84e309ca3a3473e8385294233f23bdd52500b6003c3bd86690896137c2718b7f1d191dee26f84e10ea618f49814183800e060a3b0c4af156d003e0078349067a0dc451681070ec214dc8ec95250fea33943b380270ed700d402e47619b1233f400fc035003d1d7610382168eaf34446748d0b0e9f11443a7475389be13842958a97096212bc57c474980524fea37bc4ad29b91b1ea57844c8ca3021c010464d848e093c709462dab3a00449ed45d58a86091ca9a442598e612c457c418383be349202dca2d084a016c31681830692077ca5d83cd1cb9060e1a483d3059612b42ea8349079a060ca5d8e9c8307093c2838e9703061e5c3ca887923f218cc285920c8c5b28b402d8601084a0f1c6d8862d0c6a362419081cb03c635cc9278daa8c6b17fc30192011b3118b636081df1b0518061e6834880b718041a4833d00b61c1426f84e30e261a045bf8ef680b70d2419e870509be1c4c00386811ab219c4083805b244a0e1466f46018c02001c6a146018be61094a5d45f3800e34922ebc577157917563608c268a5b35ac75544f38392081a077c0ef10211166427813508b213ca277ce2108a2387225ecd69048e34ca1a4c4ad0baa13bc3868761097a175c26f84e1069211cc58244bd89c2175c277870d0baa1c1425686eb0b8212f427294a50dd2137c736841b0422158c16c852d15fd17562f984ad0e1a1c142ea84ee8be70b2c2eb84df09c213bc1768563160a175c25e834908e658422ebc4df1721175631e862c8b5b364c2438d988a5314a477b4563a9fe2b8a296c4431d8e121c76c4529848e3892277c4df09c213062608c99191a12cc58044c189822c1c2578afe898312c425a8c92897b137c2708bf28923138c27084871a79122e01a803703ad122675583871d19115e0748c08884b14d429c8db08693228c37b42ad89a218f4931426b8b6a171447041f19ec2398a0b6c58d09de07420b0c0b9122903a656884b3180d0006000892e815f057408887ca803f37fc65b40018002007c1fa894a803f007c4b4800104ce07b44a5821700120fcc17389590a5a23da039c0a9121501c62598898803f099c0f680af001100760ab93a8800300241658267003a174c00f807302c202a406580012ad64f748c392b703e21f943ee8779240620e403892208197057c054872d0ba6206440787b70ef6211c43d922103f20334065957f27ce01c601a80230b0e14cc1c285ad287621d2000c01d00e60584260801f02be099c39684d70ba64abc6a984bd00024aa49538489091603a2000c26704d60e4c1ca8325015205b400092931216358c4238023006e14cc2ad88350b5a1d4c436869500e21094248400184ce09ac0af84b10912122c00093470a5245dc426923880030c940af826701521cb426b85d300120b2c17c800124720d242998847004600dc90187cf10b238ac15681f8800314cc2ad8379235a21b443a886f23421dbc4318dd90afe0004239835084d70e540af80a90e5a488498087b52406213c3bc887b230a03349f380230a662b52074c34504ce174c17c817d02f21ebc2f993391106191422b91dd01d209ac145846d135114a60af826701521cb426b85d305f24d1c9ca8773267e1164901885903f209ac3d044bd82c2007403984c1255e007c133872d097a1ed4441922127ce14cc06944c18982002225ec267001212f4260ca2105da276225ec15f01521de406580cd0e5a213c278957f09ae0be49578d5300de0dec2608459026a048425e883b23465674a0688ca898302a42e984c110f6480c91081f9281a46643a744c1a7ce56748cc8db682c301cc00488f102c20bb44684455886211a20b0c07311b6007c133801d0ba600241659309256e0584a9e87e50fba205c901932f296e14cc46184b101a750348d1918a80e7007c03988c30a52232492088ce80e7007c00e80d302be1cb41338073243e02a42e985f311061de4066802310f6480c40b92a9096a00241659257254e1304487407380e611542b189d888ab099c0548073096a242c2e9938d108e480c0fc80350f9e)) (q (ReplayFast.packedGroup 6 0x19628480de807700ec0c1400780ca001c27184e517f501960c1837301be001c26f84e317ce2fc46008065151206bc2028c0283070f6c0c143518ce21144644418383063a321a5d28f005250020ebcbeb08e62f9a0c1c3c31d3a075c33a81831c81075e1e180070e0a1c4c0c18bcc835f037c029800f0156242a0c1c10701bf037c0d781831a2228b46cf834b03ae001c007886109be139474684890792106caa985390bda1e4c4318cfe869706bc6888a2d1b3e001c061834b2a8612221a5c1831a2228b46cf81d7804a075c3cc87f3276906be0c18d11145a06bc6cf41d7800e30aa0d7c00709be13941e3848b2aa614e428887930186218c6a2857c83073444007886109c613941b8837d07063aac74683c906ce038e28a834281bf037c5168ce5000e038c1ed930519f9038e007886101c6111c67e40e38662124206fc38501be28b4003800f10c2112422380e31b610536088960481bf037c0038dba827f07ec0f540e3a60a3a7206fc7050e260f0c340405b88e62d1a01dc007260900463018c28800f05340ec84e1097a04fc1e1800f10c2111c0eb805b01be001c6d88d991b1233942a0802706721fac3fa87f12342206c3b388310e9e00ea003c00f10c2111c02d83c3000e038c74e8cfd1d1200dc2288603030611fc415919b2342206c3a78351085a37242aa801104e6068411981ed03f60a840d78df0830705340038669069620043b381e703050d2e334814d000e1d3c0c1c34b1b91038e2a2802d001e2184223805b06721fc441887eb2342053400380e31a161d5c23f82730cd23402071c545005a514206fc4bd001e218422381d700b60d14270813f0786060c26a8e351aee334471085ad1c3213bc3018025006e2b1c3f587f50fe2468440d876710620d441a6842d0852016423f847b0abe158405580df01c6057c3378c65091a48da0ebc4bd001e218422384e10786109c24881d71d3a347c1ea928683af150c0078861088e075c67e8e0b09d1075e2a1802d06721fb443181d719a619c428d41d787aa075a213c4bd001e218422384e1078636c46c48ce5084e009c56383810a0f00d4a2044e1897a367c688800f10c2111c74684e11c3e13b61c183d5804a0f549da44e1801e21842238e8d1a22009402d89bb276912f6083800689230dc41bf87a087ab48440f341e5a8c215fa0a6c3c3029a28b46d88ef7000e003c4308447020e3a746dc8d1e829b05340f241e7804a1daa0f2c007001e21841e38447020e39b472e8cf7039f19c4563935b161105360e78603145a001c0c1824f1aee0f6c6c485411b3e041c1bf867119ca35245638dab0fe21afca60403b999a180c00784d5084e053401b847f085a0d3423d80590cde037c07180ab02be00ea0e7ca2d027e3664772824f1cd104fe007843d10c1001e09f83c31cae001c71d824f145a35f2003c13f000e35f40f28d37039e379c1ea81e71ca50f5609f83c31cae0f1c27084e30306383ca578e470c060c9c61487eb1d4a464c7204007892204fc1e18e570a6a0f1c27084e30306383ca578e470c060c9c007886109be05bc00383db1a6e390426983d5078a394c9e984bd1c89124609f83c31cae14d41e384e109c6060c70794af1c8e180c193800f10c2139435886e31ca612446be816f000e34dc268936f240e18bc7228e031111124609f84e109c6060c70794af1c8e0f0c72b83db1c82003c43086e31ca60f1c301832703ca34dc2488ea4897b380c3f544918fd630a40e78de68307060c1228243078628b46d8434986f218ca0c1c21903060d221edc00f088e21820c1c007001e218422482190306077c25e43d5801e218426f84e107a9060e516818286930f0c2768a2d1b0504fe516813e829b36642288426827f0f0c0078861029a36c409f8427087a3664146870509c61c4c1a4868508a219d45d4414d8786003c430813f049a4a1c1a484471d3a0dcca92413f87860d241468713029a062c14483c30e1a003c430843d027e19e4248824d1dca38d411b8109088e148474e94e106fe485c1ed8ebc892319e40078861087a0a34389814d03160a2409f8d991aee08dc08484470a423624a70837f242e363c1edc86708fd0f0e007844910c10d2677b824d1b3d054693f81a4828f2f7c5f084af17c5003e0a8800f0e2605340a3860703160a242f9853902de0f1c003844b08861e8c69b8e411c8e383c19093d313d6183c3f583db1c8905460078713029a051c303818b051217cc1e3877b08961e8c2968679168e08fc70c802d1d9d051e0a881470be612b427184e10692093411f86c71c690d262f98151028e1c4c00787050d0614e428386351d3905460a385f30a72003c7208e5727a61fc443c86f71c1e091c302936f0c61051e32694db0e26003c38286830be64dbc5a38713001e1c143418441000e4dbc0a3824d0c01051e007834902a2053409f81471c8634dc7238e4b07861244722464d8e26003c38286830be61934679938f1a3d18d63398b468be728b42f9460186920f346b445f38c6a362430085f28c6b28b429b8d9f06fe47640078d7d0fda218c0038d250c6a485c6cf4635801e35f43f888790692181c6d886730c6a37ec1e98daa8c9b014c326477b801e1c14389868881d303a425a84af159d1d4e1268d128e1b090411f8db08c9b003c0a6813f021118ce228874f285e) (q (ReplayFast.packedGroup 6 0x272a515c38d2b3d0f0e0c583c29453136c9b64a27804e4d7a483c587120d1e1e2e887868d931c7c36448d382fa234a4ead0672196161c4ea4a25a93a52ba2ecc2150002176250dd415188101f603e80810859286650c8a1b05b60b745684a23849e09147f049ff93fe0b6416f8c31189d2886143948d0fed1e963d28ad0943f2cec5b5829517292876a7c8ae894372f8416f8ae694332c5c62582d918112376a4688dc942b0a541488c0e94270dec8674a119fde549486a49f393e6283e7f7930521a928365c8915916d518c6318803a8c1b2c945c88b97171618345584a0b939e2e0c9288b6894132abc5c482dd16d1281e08b8a3e940b0b6c5cb4a0396a22ee45a18bb702622d82500cb4317720b7c55c449b8936134a22ec45d17a127fe4ff847729ca2ba24ffcaf108e62bda4cfd02b228a4e047b345d98bb2267a4fecc7915ee396460e49fb810207124fccab505ba2eaa153cb6f16da2d2c1538b2093ef53dc4fac2d12aa927ce86f81852a0a0df4a6c8f3e92db25b403249f191c255724f7c7350dd527b6059802093cf23844ca86cb00c9279604183b093c70d1497e49e18c0e249426a45b184d218f4aae87090cae16c44d349df8d4201924eec70b0dd52766395830a93af0de47a449d58a7a55442d449d38cca109a370d4ed0dc127460c581a1078706241e146e1a5c61762341cde11ec24f041b3452b864a1b820f8c1f11dd9109629586830849273e5c48b83096a2aba4e6c8e90949024601580910845272e15e82348d5f1ebc16141198232045c357463191d218c24e4cbad09662ee24e3c723252d270e2588c5691e3314c4e18c5a9147228c4788955805a3dc22bcc5370af119863308954938b177ca9b49c388e6315a4e0c63d2af5013602680f706dd15e69a28578937f0d7401040f985fe14bc49283db01f121c65b58b91171621c459249bd96d254845c149bb967226e65b4828f169926ce39d86810e2a26ca4dbcb3f16662c745a182a7167926d65c8918716d526ce39d86812b961c2424449b1ab260d9c6f093c0935f3bb4ac98e6281c7038c0d049ad98ae317457684b51357315c9848c2e9353316c3158c5c934f1cd437349a5985e548462b49a1924a4bca4cfc5a10a5d266e5b0869317712666394871f198d265e2a085452a5e40d242ac855096a12bc58846a78d4e0b224c9c7091325265647086809327168449249918d5a4caa4c5c7090b41262639f852c8b8b17142da8924930f122c9c846738ce63ef2479c35511e5260e003836c9303012c0cf497f8e120acc14549378da624da4bec92500c925d64ba83831e151d365bf8b6917121d345c1497b96d245645c1497981e601424bbc3c3034925d67d5837d1e1125ce13d80648cbb1d6432e49718e1255b44b7c5910d4e14ba4b6ce930cc214ba4b2c37f06f23eaa4adc37f06f2401a4aac35b0ae1253e77f805c9297075c7ac493f860213a49074099a1f6026249bc6db00c924d626883d6925319c47cd436b89d20daa492c6630cbe14ba491c4c70945248647484a8923f07b413385e70bc623b4a13491d8b36019248ac67d0cfe0192487d00d06ea4062482cf1907064032481c671202523ce6a7841a91bf237c3398679224923c601588a291d70dfc1bc90fc91cf03741c18cf491833ecc1ba83831e4d0f761ee88c121f9238e7868fae91bf433433890c691b71ba4384857110bd23461918325220d233e2b6963e9197062c0c483db0502139429748c98e661b9a462cb7708e62dba461c55d209923061c18f4891770fbc20d48a38a6e4b6244cc3cd0685220ea4c86870a8e238243dc083007521be0df85a08d4b1a94251468b8d162a9a433c447088243ba430c67708d1215ead98478907720c423c48398b0a3a420ebc1d7168d20de2c293728fa7020c03f842c8f970ac415c81ea8f5f0f6c11b47a598120b745f0416d805205b208ac60302291e862cd83b68ef71b0c2d5476b84260a7a3abc58715a51c6e59f8b3d16662ce45a186f114d51c4e350811c869701bc1a5470da32a4b14a57462d8a76161419284870c06215c2898807104218b20ebc1d70e0b11dc23a8c008def23a41d380868dc7019437282fd05dd1a2e58e8b3d169218345a1468587722352341c4b5095e2bca337c117004119363428655046d18d62388bdc8c6703fc08185ac8c63020c1da460daa5a4e32303c2ff01ea00ea058c0b901621072255c3a90d5212ac1f74601886253122f9c431098a4f3a157c2af232916b624880a08b1f12fc9c9870109f5133e39b84ce8afb07cc103404b8096011c01d45618c464d2a2afc53522f5155e34982d72bf514b632c86888a230e2c23645098156057cb1144ef96aa2ccc9fc8b46800f001c48f44e9800e23ca272c0070b1d138e003961689c3001c30644df800e563a26ac0071b4912f60038dcc8923001ca6b448d800e562a245c00729211226003957488ff001c9554451800e5652216c007237d109e003868a87b7001c9964041800e01021eac00726790f1e00387a48787001c92941af800e47020c1c0072361054e003883681bf001c8d74065800e1c6a01dc00702a5003e2cf808507720eca003c007001e0dc40c1833109ca138c06f94a1146e3aaa007c007145a00ec6cf4007801e218421e8a2d03060194003845106e600ec6cc406583060dfc032803b0aad) (ReplayFast.packedGroup 6 0x26041e180170e2508f611e82491ae9367e59a8aa7059e2cda6cccb37230e2d0a623d31b07060df48994a0b9412282a580cb01002e311a6c9cc9708ea32126c7c6b700a1362649292de9b074bd45b74d7d9ad638da6bbc2b1050535ce1b689831adb005c08e4d0b86ce0da428f91ee91c7238c1c2837f1e11284e5098f3f1a1643526b5cd7904863832461c55b118535a65bc9521177117661df916881f7195c2ec40bd81f602f26a2c24f21b534fe5388a7d2a122a0a685c37721bd02f605e950e99fb161c73c4cbda3f60ce2057c5fb015d31962598cbc93ef009c0168f108ec312d43b048838b66220a057c9f7015e08341098f6118ca33f46858f591a2133f6057820d1ec217b452a8d0b1e7e43d486a90df004e14cc67e943f1fdd33f60e38cfc9a1702bc1068c65180627dc0c581892452324c5bf81670c0e2602674c017092d319639d947b246a11444e849f7815e0e3c4eac20d1ec1264e4c987af9e7e18361c190d4878318ec320852e815f08540008213015e1cec343947b246a1a242288657078248a4306840f0f5d1836343873b0d1248a4a3d8657246a114410a80010c1a1ebe3d188ed0c7a3bac4dd82ef13ed1836a3d873b246a114434387a324521a2432b821500021014476863d1dd630221e0c0af246a1a1c10985ed0782264c9148ce90c1a2da45c1863d139e22ba306c4050f5d02be10980af0c1a48a464981670c0e13ba306c0af0812103c2f689d5078331940ed860c825f04bc1e040af842608340578d3f1a1613bc6888f5918e60fd450f4d3f880a02bc09ec213143d02be10982150bda04f405781db03b231944c98b8716d24a2c59c8aaf05b2237a057c0af0c1a27564c98b7a815f00043068b7f24524dd44c98b83170e2ce45b48a73155e2e0439480ae93270dfc1c28f368cbf2e0c5b48aaf1a7e2e02306cf3f065f43541c18a10827b084c2f68371080a04f40e381d916d62cec55882d913a904f691483fb0bee1014109820d042a000409e92df24ce1c2432f82390f5e154c1978925037e264c1c8860c8f5f112422184a71a8504f609e92290bfa17dc20282130f5e35146a182a91ab135162fe85f70426122c22484431a8a19046accc091a932f5c6a14d458426190c8d58d4397222dac5588b8f1a7f12c44574d3da7de1eba4ffc1d713fe2862120cfd90482404a69bcd37049a09047874d379e6608fc78e4d219a420282699d0851fce091c86d4d2596862d2455391b91669302659d8b5d15622e5c9208b90942730245098f369a4301ec0e085a09a3f26442694d1196d22ce414a8b869a1713bc12e8b7e9a0343d42878fee99ff2edc5b98295168533f686a8f3f21ea241c83749d593aa42fa67bc167088e13ea679c67121d533c63438ce988925662673c3c91a9d33965398b6916fa1bec5c24c73ab2631ca66fc4cd0dd9334ea9290be999b24940cc92de97f748ec6664bf997f62fe2668c3851ea93336333838e809b01341c74cc782ca1d0c18e4985889626120a5cb8d172a11cc5c8413d827a052c08445d98e1219542ec4cc5970e2d341488b38992704ec94c4c77967e2d1c2398b42815f12c416c80ae98e745e41b38de10ad60a22626c5e91899319679f90d50706411c7cd936921a9313e78c837d2031313605f8206989745e40a4920f0cc60a22333c06509d2199a624c017023a012a623c11d000d30de15c811c98631fc441dc671107524a64948f9e985f12bc9df890b108e04cc41a929c984f49f41c74c1f8bf643d260ec70d0899306e96a8c0fa37645b423384690ada4d0a604c38106e63ce2603c65b2931300e12e819f1ec2068407d959098033d0435e8f4297f753bc7ff824b205d2fe67f790c7049e43da5f6d3cf0eb257c25f4c2d305be30b25f3d527062231246624af995f230dc16f8ae097c71de48fe4bdf98ba30bc16e8aec95f30b6c16c8af896032c041b64bd793220724af84bd195ea31bc0388c76979f4f8460f8bec979b247c1034b55a9fa4032599c8e913c92c5ea8180209597147c92a858a9583174c2e88ac0940b28145ed8acb05ba2fe256acad500752c265848b11849e090c8524b09a02609147ec4a4d8b6e2932502ca0518860b7c5714b078e06081a580d22309d12bfe388899295ef145494446618cc2217a2edc5db0ae1256e5a69607170d243e4ad890e95e71cf469f4ae98cb61a0252aca552a09079629c81e495b718146144ad58516045ca634ad389ca2472568cb372a422d0a3d0cbeb2a422f62366c6cd0d421e841eb4acfa58a465254bcb472ade2ce2548cb7b172615dc5ca4a5ba306153c34349df8e72277a48ec63d2be9165e2cb891c94b33ae4afa451b8a36295e29c946093cf1b3c522497788a225da134c2691166279a518c51528cd19fe33f8a3094ab0de41bf90ce947328e45ba4a538e7a1a024bec2ff12f929469ae93050ce2436a527c26911dd29362e389e694970ae4a3e82349493198c96e4a4787722dea522c7090dfe1a0251fca3f2885290e20a83ef148351bcaf89442947f57c4a644435886a1a924f3c73313cd28f689d83752289175e2eb8aba94774a342264a398aee2dda51bc5271cfd28c633e84e511d921562738854892712c42494a2f81ea47d2516c53f1a2d2466263891893331c9c4cc46a982b647c2300c6a90c0112ae2f084aa878b0f148b449cb8c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53dc33f8a45058627d224fc29b01b5117622e841e839f036c0f0822f039d011e7b0819f0ad2011c1f7445d877a078400481cd083a085c5ef8c4d0dde066496a8c170035073e0e786d106c70a34505435f89e222bcad641cf81b61b440e78407146228dc203821103c200240e6828d06be19fc7008d5885a322bc59b41d385a211740e9435f948a0a6c11b82c31811073e06d81e1045e073a113c2d51555073e0e780db03c2073410b8009123e081c05b80bb0041073e06d810703570e3c14d916c82a705841f7411986be398a06dc1cf01b6084420e831b05f619441de83cf0b721b440f0800903ba0a5c0a98119152e179457b8521001208dc2268161030619241f78425093e13a20a9c1e10ca20f3c06d81cf04221074104831b05f61b44083800903ba006ca1b822702a606ac30a8613119e2dfc7ac41aba86e1134a7b861f0c36233c71e894a82a72a5c2128e0317120b7c55740db8ca20f3c2dc85c9039e1b4408381e1001207340ee81e3051a1d1c1b180c304160fdc06d80d1053e181c50582ff124a054c57b85eb09aa1c2ca9f86d912ea23049768e3d03550d8e0e78651077a16e42e481e10012073433341198bca14847218101020a058401d83ef06c6046427446d987ba239c46746678cce0a7a2f5c5210c0e0f0c0ce8119823200820a9c5b90b920784004801b02a617ac246844c8ccf249420e8217189a1b643774651839e1b4408381e1051a107c1088a0b140a53ec4da449baa422f6a0e7c1cf080e1b4410583fd181608443a38107080e0e3c1058f6101a2036c108828d053e181c26a82771ab10d6663b8de684fb2664391872d1995073e3688107071e09f417d8359039e0f3c20d83ed0935073e1ac870b04fa0c6c17d86d1130e0d643858107071e09f4104831b05f60dc436881e1001207340ee81e30b4611342468651077a006c2aa835b251a1214a4e870d144631dc3248b11039e30b429b91d90fd61fd48d187711b5636ea0e7ce190cc2073c78946518012106c479865086b309f418d82fb020e0e3c3688667079e28dc20d835906aa293a511cda11bcd199e17d831b0412233c38886d114461134231861b052e199a24dc1010935293e14b8bfa94470bec4678711130d233e272953f00c909f6083838f0da207343a38217060209f41e78e3b146249fc90581ff04f2233c032849b8936041401d427d8da21d1c13e9391042e0c0430986191c96122a13ec217020e0e3c0e6844d04fa1c2c2be861f03c200240e681e30ade006c20d83550ca34a3424f865084fb085c18086d10e8e041c1c781cd14461c4430d84630cce24fc13b827b04fa4c62511c107071e085c18086d10e8e13a4272806507d6080420d85c9287a23924bec5cb083d1b46368884583c20024399863d108a293a48cc2cd15b11d2611892688db30664a2e92d48da3588436881e1001216dc1e085cb020e1b6436a86cb03c200242db83c10786171c10880db01a20a7c17f892501ea2b546e489ec8db3288c20f46d18b6e172c2e3810703c200240e681dd03c658843688371083e10541058211053e0bfc49294f711c61b64271843d2a7e23346fa8c4725da3d6471e85ff0e0a1d2236cc211053e00244929621089a0ccc72746d192321b442e584150836082c1088e35053d1b4648c84c7051a1b4410883fd0cbd1b4648c86d90da216dc2e585c7020e078400481cd03ba107c4be838f14460bec1f5835511de0f6c59d814b1b4138762398b8c962354945888e1892330784199832d089a16dc2e585c7020e00240e6828d1c9e107c5118e1d11de1ce448c8d429c9f0024105821101b6034414f8e4f0c0e105472988e509aa4654a1e91670ae20d8c0104e5384e63d84934954907dd0cce38183329c9f0a7c004838f28563d844728a25944a4652588d525162139363818570865b1c041964e4b842e0804472c8e5053d391ea9c94a49c8b311c976958d1df62362721c0dd1c830dfc0c84e3d988e093c9764e3b879e388271ac2ff020e078400485c70b6e1b4436c892500ca54fc1c7497d871e25f47104e2b81ba54946bf4e25810e19da710c217189a106a328c35907da0f94328497da2da482c4be4e1f946e08da70ec5cb144600242e3885f0dd138667fb9091048e441215ec03b057a08e23fbc7f70515198680295252209150e3858660811f2f944ba92ed188e23040368543011d0b0616182c10dfe04dc27d4e138802383e62682169c1b15f410b4e03a00254948814cbb99762ef25efcbdf042d37fead191bb053d37d607b846b1be31c046f84399877a0e62028c6a123564a0425188e9028658540284981a8ca26026f9c21717be106a511ca23071d37c6384871112d9288e1ab841a8c93288c3244981834226044e583c29bcf2d145a18a6b163a174cb1b4ddb9e3a09147874dcd879e566211acdcd046a528c26f4dcd8d5e528c11b4dc98c761b2c27488ee985b40348098fc91fb2403c36082a30ce230b26ddcf77281a3dba6d5c02b024636aa6d8d101209643f4848834921fd36ae6ec80971b4b01bc7e6416d84863e3483190af216e05b48594a23944640cc12190ba9b4336846d282452c31369685c8243205d36868929095048e3ffa65ec7090e221c544b64bdf989a45b437746318b260fa431849ad97be26b22d4ccbd0b5135d60d083c30d46062c0c481a1033e) (ReplayFast.packedGroup 6 0xc8c1a748cb82fa232a456c08111fd1d2617b8a288b6300242d84099851a02622a5cbb109622eda211c54b08451b1e5fc8a0e84d309a458a8b1b095e2c4a357c2371f51171e39c88da8a9705040a48e2486670cf404742698d5e12d42588cc284bb4004126912882a71c0465e40c9819209742a5815284bb09a419995608193073413482090a96023c2e38a3718120324a4e823709a6097436345c7811e558413441538a92054a271c22716ce0b4c55f426983ba085c271854b15b216dc27184410b8e152c1348549088e287c0e68001160236244d08749032e22b49408d428b8f152c13481cd00022f3459a8fa924d22d1c6cf88de89c7085c5e3854b04d2000427185c724ce173493f80208b8f28dc11c8e2709a61134a578bc10835138e17f85b70b8e2c044928d891342080431184e308992f4e0db8238979b09a451b82371f522d1c50288de978f0dc42a5826909de07340008b351f522f1a4f9ca5113e52f1e5a38a5115a12cd61198a99162348a4581c11700c60082580c5b70b8e33344774ae399a63f92566d15f219125be4b782c6953308dc1199245146d1ba638094b88cc346a44fa463199e6439a2c6d0f90ce243ca2a5c54b06661e9a2a5d621146e28c400080390a96059c08480f501e616342a48021230608dc2e6458d82ce0fe4026454b80c6152c00080210b9a08e460681170b1917367d487b913ea237c5a3458d885a0ebe0f98216809b0134084433380720c4c0478039088e353c2a48319063604041998153850a54540a94333888e353c17d80010b6e0cb419989df0dd2054c1da83af002e18c201cc08f0796023c01c9588858316345a34039811e0cf4134808f0072111cacc4039811e2b3413481cd03ba078410b85490b9a54541b885a3088e1104aee857d07f21eec16089f50cc2192454c803915c6057437d8c9b191e32749d48b0295cb424c88b82471ff52b8e9778ae28073320401c84b318f92a6654e8a6109662a62566d62104d3023c1348acc81d303a46024add832e15f2134c08f04d20a141c38add0dde085a56ec3cb08352b662a49515050a2b56000841b02c222ea134c269042d10ce8909157049e40aa134c3010b6e172c0e681e10002023c2a48e2104d2111c19687bb053e0664220843295a72fd42398bf0959b0f2c20f48bb9176107a564c2d911892b0655c8abd08e62ad2023d16d0dde011a480d3210286045c4804a87a2ce0082527cbd5159a2f72511c3871cc5054e000838702a6106a50ec6a5094a06744744a0ba28e3daa45dc387117527a6199951489bf137c14f49e185620bba4ccc2ff1ba923ae47589e9220125d69a5852127e11c5e38b83ee92e3466c8bf889320ea3da481b494b84ee0acc03248cf85de0bf44674093805647443fa87710f36024ca298dad1b4923ce36a8dc8862b0c543a348d1870a2342473c3751e5923467af83751ead233e01d82b700c91a0e77686829183278414f48ab9eba091c795488580920302391d33719291c366c780208dbb582455e46d99712582c5c146d1954e2d0c5a4960316690b565f48b1b05aa2b72357cc65199119fe5df8bb7096a2af233ec54312d9199e36e925a8cc32fbc5fb8a870df62f6a328c4f509ca37021afd53b06bd187e5e98bd9059e2b2230dd2d52376507a166c2cd1555137e49288e4886723bc42f86248847497c219801a857b4b9c2e985d1178d05b60a082b1051504ee17f83670d0612246f083690a42012415e40dba45a4e42047c6d101b6023c6a784cb146212fc18d831903c20734083816d1c860dc400481dd03c604ec334867f05324f1c52294270d5e137c58092ed1eb2311c7228efb11b20e041bd909c8277041c36880db02da023c0f083711a9e132c54b842329ed023e0f081cd020e1b4406d816d29ee390c00489f50276132c27a8a31011e19fc4b88a53284e196c357408f83c2073408386d101b605b4a7b813b099628dc51889f503c607749c8808e8c2709d413b82bd082600ea047c4cb29ee0dc414f843d2376184c061840106ce3d6471e8b47011e11d45ee82dd1809184e14f80090832085c70987bb032e15863dc8020827707840e686d1020e036c0b694f713ea52741b882c10c2617242dc83f308161584a8f87a3277a09cc455813b1799158622685610eb252bca1e8e630ace15f4455461383c21b44083816d140a53da2f5c2fb05fa27d2113c2df044d127e1a28d5282db05b406d86d1093e132c2018d4f1411127e24f8b3a8b1b539450e449f8da205b4211cab105be2e5a0b6c0db02da07740f084230cfa1cf42d18e2b093e2b4a211c16d148a036c39e942708a24fd40e681e10d5e137c34086550012195c00d866903ba078c59d84e71c3236847c3842309d71fc4418848282db036c2d1849f02d90e6e4688fc71fee3dcc7eb8ffb1ffa3fe40b9802b0b1a0e6a24fc4cb1a9e102c20183f319c905b63688a37272205b459d445d9ffe19c4802416d8da207740f0816c839f0fe4613416d8cc22e543158b9681b7036c0f0822f01b6073c1b8845d0bd60fdc1de83cf03c607840ee81cd020e1b4410585a3051a127c47194f7143227d4a4e86130f46110cad184eb15a205b448244eb88e213ac4578b6e89d7048c42a84eb158222145724613948a11343ac82c28bd71b4451b8a3103c2073408380db039e002424f82371c86)) (q (ReplayFast.packedGroup 6 0x1b7424d48d998ee2b4206dc2cb051a036a391cbc529522ff20a5c0e90626104419e810702020a340b1817d27de167445c948f01be0e1c05988e91a85016607481df03920784189844708220cf48c98441020e112c061814b05de4f3c2608371070e01620a5c44703c2112c93180e9062611046ff82cb08220cf41468ccf0296283215eca1b057a1c8a02cc5911efa26dc01183230ab600dc9c080591fc23f4c818903315b61d7a2cec2fd02fa0ac445c818281d3111c4f388d901ae0344acf91930882111c083844b02c60854108820b03d637fc52589c90b3a1bb414680e9153a2d0c31ac8af0c692a7685b8f6722aa455c7dd9121205618140118e7094974fbc5258a8701bd27268c988d92b3e035c0f5820b0882111c4e4859d97ae510c25284a30b3a27ea4e4c8d92326112c22386491b4211041088dff2b3e1bb408389c908492a1e0408c36949746f49e784a304720ee428c834291b31104223844b11b2279e20595991395275e1bc838511063cb41238f649397085454848d9862637fc165828d11b20a6c5bf8215120d23660b180d104160c4c6ff82cb2326041c146821511b2272c17782fd279e037ca6a89d701d229424ebc65f13930e142c889c908e22eac1828ab49393272455c49cb86260a7cacf897a8c6b18d45ec49b7a156406c123914891b30c4c14f866901ae0344acf9193051a064406f94d512f60bbc9e789b71ece42dc8ab8fbb2056008c46c49b7898210941fb82a692f7498c6674969a16e455c123902a92af1bb43e589f4846b21544e58234927732ec51c82dd0bad241e483897a854f24eca9082a692772cac5d28b511aba2e72483c90722b228e2483cb83176e15dc5da48f7936e2ce2477ce1d1721220e627838506f23c5a317c6710c5d1a9e3ac8bd70d4e4a3242aca4b00751d0e5ca84751719115e22b842480e323dc49d895700e225a222bccbb060a175a164c14105de0b240bd81bd0d6d051e1c289d681d3115c21280e9028e2154238958483ab10941348c6d08ea32e40ea8cb08ac71d0c23b84730ac51e162588bae8e871d0c91284b1161d1d0e63884711965158e57884b118d10c7e5f985630b620c7c359c4e7160916c63c28afc88c717bc3594305896612d45d642b588c61cd415a85f70e850ad608382130192118c000840507f60e3c2fb87350552266418281d90aa60ad4372926313ce372c47242b5820a1cd421e86d3126e37fc274836f002e001c1d8811d056a23ba182c9a70dda16c4384843d060a23923a1d3ef097a34f413b842688c7118c3a193ef11060bbc2fe85f7129634f2441c31308c51d0e231828d06260bbc5eb840f080a350a231c0c906e2103c202810708c61d0c9f785ed0bfa17dc25e8d3d110609dc26984c100ca0aec5029073224e440c4838f4e8e871d0c14b89eb8bee34f2231c21313d61134083838f150e572c23189d511c92a1e2028213133227ac22685fd0bee1234207928d2be230224f5c405081e084c4f54a51966e4c245a149eb895a0a34aa048ef81f62bfc14f48838f3a09dcaf846dd95a62d1a368c6a509811976731865c8d8f08dc6d045f9961238622fac5e9083517ae19083232255021e9148c93010d16ee68f82ee8b67436c12390848b233c6c7b682471e61108e26b84db09ba328a064c1e101910e6e262937086b312d45cb4349896a2a72199d0c91fe2090c84642ab8cf23b3a113c7011c9903e617f85eb09de38da06dcbdb24a22fd203ec07d0041032606d80c90b860cca064c0f901b6084c047844b01f2084c11780c881f317ec07c80db0896023a07cc0db0bf600e206dc001039a03e42e585c907360aac0b287a7041216e42e181dd0846547c57b89a115b24e4430b8af70342036ca8f833d0b460dc41f8804d07160d641a486dd044e0b4c5b344238556059418e80f90b9216e40ee800108463ea42c88759287a46546c4819d150d164619e83cf0899108e00080f905560cf41cd87a70412170c0f181cd0b460f3c1de844d08460d621cdc2ab01f217242dc80010e7e238434442ab81f207740e6800105560e6c2e485b90b960dc4a8f80db067a26844fa84ef15c50e6e0ee80f90b860aac10b85c90b72000419e8371079e11341cd943d199a1d621cdcfa913422d1c2778a510d8d0aae34380f91b9a170c10b85c90b72172c0ee81e3039a168c1b880010886112419e863911da22cc2be9235163615bc0cd87a300420b0c1de806913ea0e6c36882ab0b22431484190bf13d6430a2c8c23f2a4a4242155d001212e08fc86440f9959603e4109822f2ac2296207ccacb0a8e077400085910bf208342e085b30bea103c441951f15ee4e444c380f9055606442778d7d18ed164656581cd0002164452c86cb0daa199c2dd88ef078638822ddc6d5042e0c045664591959618f456595f50b22151ca8a9407146e078c0e685ba959b122c1008e20959717ec565425d959a0974125824920652b2e34380c88b77085c00081f30afa235458d8acb0b7637ca58dc65b25e611440cb8a8704712c5629c95070afd0d266d895251ffe3f5c7e18ff906923ff2589c23f217d2c061248d44915b05ec4564ad982a6517211ec23d1ad5292e0408a4a84fb139c13e452d8e7a14b24efc2fb13bd28a617493ea92bb0ef4b0a48ff82fa008246dc001042a257222cc4d708b11c4e3518712869f) (q (ReplayFast.packedGroup 6 0xa3400780191bfe108421881630202023c1058443133203f414f93c70e6601c440a9493046e3d84a138a450aa610f40e4805b140e008405e836506ba14bc2d083910cbe052c34540fd83e203f4332817d0f9613820a5c14b06fe05b40e2c3851e29052e5aa860b120904562698a3a8127557c464401980320ff41468407012606a4105887081cf13042698a051c05024e00c83fd001e0e3c0688407051a058c10a808f03d6024c07382eb0c7a1cccaae8999055250c46b680de81cf0bbc2ce811481270854007808f03d60b2c00c840701232e5447789b48033058c1058101042a034400c817b0392024c14d814b0122105407380210166062c2b4818910aa290a073c1bd010a1c5a048c14b042a003c04780190392024c09d829b0cd205ec0b180d10416040414680c307ee081401080b3031606842b481890a3e148432b80df10aa071408582bf147e245420983d70e3a12b411a84c9141216c45728f870bf201bc015809103de039a11ac28d1eb21b1c3d042058102021406f898528d9052e10a800f011e00640e480930276052c1a28215001e023c00c81c9012604ec14d820b051a0fdc1b48367002e147c29081c5046e57c451f845f07ae2864256826506bd04ee0a2955c812700640e4817b02c6003c068820b042a023c080828d053e0bfc30380810042024c05987bb04f6067409d8747040a290c24d94f513fe57c4a7b84c113550816007821507ee28fc102898500ca154c456413b82f6085409d841514861c0c38585e107821b9a09dc00f07ee28fc49a4093853e058c1058215001e023c96a80930e8e04ec1fb814b940a0af2049c163053e181c10a8093082a504c1f5814511ca13540a582b9232a1bfc49141458e021c24a6693348127003c1fb89350d060ae4a214019801e034410a808f0202058c0f582350032037c38a87070e32024a00cc2350536003c00c80d1050a085404781eb04160404a6a8145082a0a9c1778bd7022e008405981a105e2011a153c2eb0c7a1ccca138553055226541f783ad0239051610a800f011e07ac11a829b29aa051400c82850416040414680c307ee0e9417782b717ae045c01080b3034215a428f89152c020a9c264865e8b6318d45f544c991c601449768f63069623421d2c2ad2ab908d60688163053e181c00c800f046a0a345bf849a846b003c00c8285042a023c0f5828d046a2dfc10a83a4846b0a7c17584d1126a5524041844d023a531c11a4019842a003c04781eb0202058c068801901be181c38a87070e320a7c049d55d119d00660b18215001e023c0f5828d028a006414d94d501260454175863d0e66291415484e91ae504560f58d4905dd024e10a800f011e07ac00c829b29aa0514165820b051a030c1fb852529e60d9c28a851f0a4215544f882ef056e0a845eb8915251a28ecb0084ad054e197c80888e314a2024c0b68fc92016402408a901282db0e144554019a5aa0854007808f03d6082c146829f09920fdc1f283eb02da198c2d8801906d905b614f816d11ca135417794c7232a1b6c22645b18e122bfc2a98443089214762518d4289934b5434183670a424c5a24dcf591349117ea7b865e88674b541038c4d29e50cb61ee832c854f0a9c4de43a5920e24ec4de432d8db22ce215ed4f716f50a164ac894312a611c47ac42358c820e9447483c1033a137a0a5ca870c0d026e2778906801f03640a58163001e0424079845f0135052e0a5833f2306003c0b18109029611042258687067a111c20880f501ee050410884ef11b208d435791c71a8508d66a193cf0991083e33c94ce8297003c225816302960384223834300c246948f385190a3a084407a823700421a1c277818516fe4c7427d85cd0dfe0b220a5c1630416003c22583f708160ee403091a51926479c1b480f5232603a401086852a0607249d188f681d305f44a1892f00a3275c02840db8a6a18ba02dc29d148a55ec17740598a7214d4299903480a3282c44182471e5e0df4854400f80b2002445c816300b64fbc06f844701d2104419f833d2326110408381010896035c1fe8387041e014406d8bf3237a2294a4b800e81b719740048215018629444ab899f13d231dc14d8a4d1c3d0146080800911724fbc0b180df041e464c083828d042a036c0a589e9050a29343dd80511a85036e00488b902c64fbc06f80d72326041c08082150866036c4ab81cd13d208d4aab8a3713ea4d2c48042358cba4fbc0048a4d0b6e1eec05988c111fe459c5608ac929a5083e0b18215052e083c18d823481b73e9c88691291e9e008ca16405b80b2111c074833f067a11042258009117210448c981070202058c10a83fd070e036ca3680df00b62fcc452800f050a5214a43405bac4e464c10a80c3057a07344f4899f0422294402d86612aad016e0049269149a293c02d94d2857b1bb41088a0514a1036eb1380091172464c0b182150c9251b406f849b13d20a1406d8297041e0c6c6ba85c681b708540e6820b01b50a1651882850da1036e14689e90b4619246d08009065a391c9348a4d11ca0a7c50e82bd01b6534a24dd1930c92052e37684c1001f4f3c06b8009041607ac00789fb0a3e1a9206dc5b108e61aca02cc0e9067a1104223844b029601641fe83131bfe07841058411051a036c5f98bd705de498c3508ccf094623941c8818b0e46) (ReplayFast.packedGroup 6 0x468c35980290f321dbc3ca91f90d4a42f429f94252162089435346a58d4a28ac799959f0d6718d47f183870d4f1a2c85646a5a14a1a143c988630f321fcc01c904110223ccc083908f242e42e2342c6351fc614e47188dad196e489c8528f331f2203541e686328417010c5614039807218d47f186a51e661a140fd906503da082c65b87912336224c85886a70d6642f40f080c91f522ce2359c6a51e661a140fd906503da18d47f18cb70f22466c44990b10d4e14e42c381b30016512201cc6351fc61a9479985390d0a07ec83281ed041a082c1048cb700721e4485e919b0b0e224c0d990b100165124353c38306fa429411290ac8d4b1a1431a820d04161a9485e810703c203247d48687152d1a963428209008607ec83281ed02f218d408391cb0d4a3e440ef909b1f5215846cf46a58c6a3f8c01483710c6a3f8c29c8e730f561fcc19c838d21491a1631a8fe31ec242b43458f3325ba4fa42b6868480cf0e34033468b8a725132342c10725e51a0e19c861f0fdd1986a3c800b144d170e2e1808e8c6b077431a4639801e0f1231ad0bd0a66076484d9193214a071c0ed90651f2200ac30f87ef1d4918bea1c8e910f26140c9ec461f80da45f43b691f91b8a025c16b8d168c27161c2c2907c8bf317e47ae837f1ed517e61c183852279175e2eb82df05ba2cda2ebcaa705b62ab22e6c96d03e1171e95892208b6f2d64a908b608b63003c064459d83961d722b4c1c71c19152e21986ee89d3136c26c8c8289c351bc1f994c889ab552c8e844c9aa1a1b92250c029282e489a24dcdd92666345a244d0591f86091c81d445f8cf24d7220ac613046d104e06c956288171d649e7823280230c9c00844018716107a15ac21505690ff61fe872d28350ff65da8727176d0eb62c381b486df362c7694365a1aa182c7f7435f9fe2182c86b435d8e062772182c35d15722ee45d2843106090d761ae84b509622eac2188bb286bb2ad455f84310ec10cce25f843111f613ec384930a818300fc060432d8bf6023a0b1c5c302c50c7e6c18b4a862b0de41c28f6485e33d8434142bf848e40f215ec549011d0ae65e88425115d0ade32c8cce855b4c245ed42a78e061c2c3734285aa4a22aa141c28314924bca11ac5531329081629f8ac483e313a41b641ef9dda4f041b741c18c3e020604082d9123106f62a58abc82fb1b6c18a40d187ce020c068841282c7023c2dc85cb2aad052e2eb8aae8277265c90940fd82f2013c01040e7801225ba068c4a1076902f61008972813714dc2998535227d020660c8ae080c30ae4119404d8e0e4d62007c0d7001d00666ed8243049e3cca007c081001222e406c801900c20204004800f02c6085491491e70212181c010804d042207740e688d5077a164c54c809b07fa1044a5280bd0892110c94095f4817b3ea409d409b8b260ef4737809b0892110cafa891d263a46ac07e409b9f521a1c2778b4714aa27ca026c08100120064030802102c648a430391e7001e084404d837107fa1044203804d03d606f4042823301a2189c2248443139a02f431e80e6817b13bc05e8b91063e0cca068c0d102771a1c05ec4ef11b1013602691828137006491481630c0e0844040800900c200848f3800f02764a2c3d181eb0f7202144c280bd02c64c7431e954f013504ee1088009042a04ec0a591830d0e145428c84ef06da08dc52a8561179e237c5c3414b842207ac0de82330d0e173209dd31d028a4f342778a9701a2460c5bf818481a307ac0de93a2809b1454026408181b20064007816323ce034420080610212102c07a841106d208440a5808081a30784108813b0032058c068814b021105b6556814d16e1052e34392350c7a1e8c164413b8032058c8b240d181a200640b191e701d30b2c048409b82c600648f3821516fe026a068c01902c6034400783f700c2042464991e701ea0724108840706d20a1401088d50dee0eec07e80e905de1a9c2268639246a281a07ec4ef14aa197a074c2ad2799034606c922900330364108801881670b4c34d405b8932279200cc00f02c600648c181d9038e14642a7805b08164c7420880b30536291411b82c3017b27d415e40b3817a016e00c81771172058c6eb80df0416460c2a785190a2e071c0ec81dd001e085402d8dff087a1bb4068829b148a08dc16195490165034614f874703e2398c33287bb2a7e135202dc0192306153c28c8515038e07640ee805b053604ec5228237058627d4604800f080e0fdc1b3832c81670f5c604405b803205dc45c81631bae037c8c1854f0a2a071c0ec81dd051a016c0598407095a5502059c9cb001e0fdc48684c506ce117c4ff8f591411016e2a78519001e28ec376844d293a12744fa83d70121006600c820b01660854007808f0202058c6ff805b087a566414f40b38032003c208820b042a023c2008101016600240f580fd0536566439e844914a626642a98a4511c2274424481c113d902ce00c841101a2058c1058401263a040417782fd01be0adc08b80fd0536566439e89d10892122405980e9004103f600c80bd881610444e5408196f61d0c7ac407193562bb44e18c5480b70bfc07e4019801e00646ff8431088610840b1820b042a023c0809493051a26642a980fd053e4f1c40a86590e6601c4270805b03d6020408e8021037e0d94297405b842a)))) (q (q (ReplayFast.packedGroup 6 0x1f23a8c01511e5194600a86508e3300546fa467d802a19f238ac0151891165e00a85968e1f005449b4707802a260a373c015130d0dae00a836a8dc7005448a404b802a012a003c015000d12f600a84bc89230054248448d802a1232245c015091511fe00a847e8cd700548cb442d802a10b21edc01507b5010600a8040830700540c140df802a037a032c01500c900ee00a803a8c0b03240f545f587421bba2efd393086255322d6c045158509f62ef8a730b5a2e1c5c28b89170609f426b814b139e4e344238849111a17d45ad82f50d260b5c9eb86c50cd6118a2fac9451282082417387771645177e10885ad96d22e245c192e10295158614d8af28a5728e45b44529842a03221e1c15702b2003c547434b972e2d3c5ae813116750cb62d7949c86031d0442d42ff87ca342a0bcc54702f21864a8f852f0d961b541e142fd8ce237da17dc55111310b8e00a87010e121c4416384bc847b0a8c121853f0d86161c17187d70fb2466c3cb81b50006061a10fc53d28e6224a0c8c1411aed062622f945f1fdd053e00a83cd0b5903be004856081bb177c2fa401581ba06240a780ef002a1c3c17e87190e0e0bfc38a82fb089639545a393a303c21b8a0c4c0ef1b65053e8c9801481df51b4225801481bb111c00a404d864a01bc3a84015802a03740a7804d0056003c0e481e119f206442f6837f1d4e369c48e8d6e809b0624077804d19b506260a781891af2182c06e4189801e053c06e8537002a33e40e481e10bda062443588650f3647e46d68da70eaa35ba0c4c18901ba485c0c8414f83b20052077c01503b20374a358189070600d4a27401581de053c06e8015065a35e47538190802b053ca3580dd0a5606240158191242e0dfc00a414f83ba03be294821f01ba0bf418082fb251614ac04481eb2886053c05780ef042e531c061866119c233d4681823d0695053e10f8529251638040a780dd28fe06242ae86691d9e0642077c18901de3462294c21f2516087c06e82fd060214ac04481eb288600ac0c481070a5239442ae82ab032114a608382fd298e181471b8d7f0a523842302c2fd298e041c11e802b1a2636442c28e41116e1b0c74c452b809a1ea210fc0dd0312248c9f78605043e00b429546058e0e1c3c37382fd03b6071c69c8d311abe359469586bf05462d9a295c04d1a7234c46af8d6503d6093c2ae8605035214ac6a54923a8da037401581890aba064472a8ece923b161c2d449198cba2892483c739063207ec6ba490188360cf420e48fb80da004a47bc417056a106a477c0fb0d0123861eb83f52991236676a821691a30dc4ab188ea8e2f0ee438b48c985461d5a1c4c0450712472a0fcc5d303f1095e12c8257051a4d8a1e3c2ff0cca0f1a375c55b06f215fa272c52f10be139437548b981aa18ca456c0d7283922ae2fb841e8d0b002434247238a7e1c8a39bc53d23d9152e05f854a886b148421a4633809a18ca0d7c04d035d130e39b84c28c6b1c4431a406781b2019a452c2e91ba516f605c957c857b16f415e45eb864a17aa43dd29117cd16a629e85a88d9b1b2c36644358a3210d2208c411019121c61c892d289871a84261485b82ce12fc27d46fd85ee1c7c32586fc90ab256c59c48378bae2de45a482d9157d1f466398e628f731ee4394872b18651ee663a873118691e863d0872f0e4a32723d0cc3f0e42310a3b6d3fd0fa11d7637f81e88e9f48d4a3d85a08cc30e0c29b86608e87121c069472380de50e441b8585094212cc102449b8246126a38bc55129b11bdeaf1880c8dcb0eec37746db847e00e2232c3e508c91b463ac92fb04651b1e34884af138d10ce96a8c4d2ad210ca35cc7a7083d11ae077905083a72bfc979418b931611aa07cc00f042d0136383870f03c601340ef86e705f6076c17e82ff0e2a1a044cc84ef2746074c71b404d83b6013417f87a3031202240ef80f9031619a4225821f28d6390c7058ced19ea15741218b1481f303e4026c00f020e013207cc00f01f101360ef804c81f3112c07c418b85fe1e8c0a7c18903161c5417d88e481f306240c58719029e0bec057859c809b078c17d8301042e1c54a4c8449009a03e234bc0d9019114161c285050a023812114c69704524d82009c02b00251ace00795e8855b0ab45fa464d8f461932353cf45048e3ca220ac3db0829146e014851a8d4b05e43528b1704711a960bc827f10f60082342c66f2489193e005802f036607b48f046358e0209dc69e4611a46a51ec4bb41c3868611320cacdf108cd05be0e1857c807318d47f186850f321fcc01c8d07214900e63538f91007242b41c3822521620f3406b86351fc61a9485e853f0d0a1e548fc87912346111c22090bb216a537c8f683d9284500e631a8fe300721a2c799403980724104342879122fe065419186a71f2215741e680d70c6a3f8c35290bd0a7e1e548fc91a3234205bc7198e2f071a1b1c15290b10b0a46b48f6878f0d721c842f685ef0c9e216c20c861107b2537a152c0d705491a9e31a8fe30d4a42f429f86850f2a47e43cc876f0f22468c8d080290d661a9c799838d284a42c411286d121591b1e01c9041217610e436346d18072410422086c7a17242d41bc874e8d671a9485e86351fc614fc342879523f21e448d183b9079242c485d806f235a1284259959c8d4f18d47f186850f22) (ReplayFast.packedGroup 6 0x3a3c3d687710f3647e41dd928f2ba6091c1268e5b1c7e0c4c49b81c91bde345c6e2836f1bb10abe2408e8f0d7a12dc421883f10821e6c439888f2ba634342ea8e5b1bde0abc70b448189b20eec24a8b8e886f00f417d84dd28ae202441f84b709023a3c41095bb086d13b626c84db09ae579c6424481888e1374a2b8809107e12dc41095bb08823b6a1cec4dd09b64e5a17dc0131dde004c01e82fb1d6a136c26b837909d90d3626e84db09ae0dec01b8d9b06990bee00982fb1d2a0894766801305f63a54009839d08823b7a1cec03d2b76207c1a7c8072b550bee00982fa8363004c0d8834f1d2a0bee0158eef05f600f21a7c013007a0e1c1c68eb51dde346c33887bf232636a20d8c371007a136c26b81b1070e0e341ce84390ce211e4415882f234220f4a0884b7069d10e621c87fd09b6135c338941108f2576c751443989b6135c41d439d9d52343ca0888010f3632dc8c98d9c869f10e4757425b8ffa20c42a841b186e200f40d8802b073a0e5c17d95c90fd506c601e837109b6135c0d88cfb071639ec2768e8a836300f412d81b1196e361a12dc371291106c601e853b06e213740d88e7b2822156c01b88010f5a07640e38e5b1bde37440b985871b8a385c1a782a10bfe08e20d8c03d06e2137426d84d71d1619c40d88687090220ac8d194571d020f945d041b18ce2136c26b81b11b8e157c4198868836348242b7804f22da385c8f0825b03da06c40e38dee8363161c0d8867583b2396a2a8c4db09ae11ea1cec55106e200f42a095d70056004c26e84d9073a0bec3f88eef1d8a20fc25b83e51dd212541dd8c7c8aa30dc401e802b2b7a0bec76b454586e2504227ec431084513b63388857282111f66f795d11d01119606c8cdc86ef136c26b867106fe11e49cf89da85f7136c26b82fa86a719c41bf84788027077400942fb86fe30c41ce4013801e03240f1803d002607340f0958905f634b46a095d91a7617ec12783770832355c3c891a3260a57441b98d4d07ca351a17dc03d03c6003c064801305f656240f0835308fa396c2fd808f08c911f601e800f03c6004c17d80c92b120d4cae98791103611f4add95be88fb574c3c8881b049e56ec21b837f260910de21e8e8686a7136c26b85fb011e36746bd867508fa20ac40d95bb087a365a17dc0c903c600f427e958903c2073417d8d871a8200a41a942fb839a07842fd808f05f610dc27681232baa576217dcd5b05f6368a27ec1e10192078c01e95890bf6106404783e509fa368c12e8e8f1d5e4c141b98ee889fb17ec04781e1039a10dc27681231a8257646a3824f260a0dcc6ab44ed9cb63604232c7531c7110de21b8e5b1a7637ac2a088fa886f136426b86c10976210c41f879b0fe20ddc69195e51b0d0dde12795d318563502009c1e1039a0f3c1de83cb02c6004c17d8d411a76251c69a42fb80520bec1a9cdef1d02396c2a8885085f757943f58d132346093cad58e648027348c6c38d711b02368c2a0806d0246004a089c375282100f601e8f012b4e044c17d8dae8227044c704803d039a3c02089c3531da2044c68e84371d36119475d837710021e6c8e14465822634742a28dfd09da377a21bc545007a567c78043538a8a00f478083532b3e3a6a1a9c1131a3a56ac8d187eb1021044e01e8f01086e3b4417d8daf14563a6c0898d6706a613f221bc2fb1b5e1a5c01e8f0114563a6c1de84651ace10dc7144697807a3c0434b81dd1b5d1a5e75d803d1e0228ac74d8375282246843f58d268a8b00f478085450d2e34722a2c2fb1b5e0dc42a28ebb070e549474d454585f636bc1b88544822700f40894551a38a57422a2d59b282113f62a295d685f756bc01ec4fd05f63b4411283e50aa200f420195cf261a108a01ec6f709fa0bec76882251d3600f46d781db1ace00ac1cb87ef0a7a504c704861f1009154627e82fb1da200f46d783e50dee168c26e84d909ae31846318c5109860eec6338efd0d86201225cc0450716472a17dc6f7007a36bc17d8e9b0a7a575cad042fb89fa00f46d784d909ae15441c3834305f60f246b395b11dfa202441f84b9024620160ec8e748def1bdc68e83851de91bde1b8841309fb3aec27e83791de91666015839689fb00f46d7941123421fac8c98ef51d36076c2cc8d66872f14f419c403d872e3a6ca92803d072e3a6c1c08ef486ef137426d803706ee0d321cbc03d004a14fc6fc84dd2342468ca228ebb044a56c4768403d9a3a036468e83971ace00f474d9439086f1e643f98d2706a70dfc77a403d872e359c014853f071a1bdc76882251d7600f427e8dde807b156c26e84db007a457421b83528def0e5c6b384dd0dee515a1cbc3971d3615961e688b8872f03541cb85d91da10e5e06a84dd09b2136c2c28397100a468c3fc87eb1a4e0dc4abc8ac31d7600bc02183530aca377a49bc4d91876136c61c84d7187a163e0b380f70b1d24be79b95251e21248e3bf94b11aa524763d38216922b3d64479c37f06f23342449c00706d1144607b851123cd21ae3e9802090cb14fc964915c8faf0d9ca6393c08d734cd42b88014890f3fac7f684871fe113962fd841903c2073470782130d71005600a84e48d4b005435247d3802a1f4a2e6c0150b99065600a81948c23005430841f1802a07c220ac015082902f600a80bc8f5300544a5407d802a)) (q (ReplayFast.packedGroup 6 0x10e421d84950362004c2218439087611948dd84dd09b2135c63f8c151956285c9e78601184611e40ca84d709ba06c40098443087210ec23284d919564f3c6118c7f0c02285c8dd8c15096e0d6c47683c108dd12de0d88013088610e421d84650903003c20e446589ba136423283e506660e9e63e91310e0248c2199c3330e020e9a232c4670dd211a221dc4dd09b610ec2328c7b190e0fe4629847d0e7a15dc644447d90b613a2232c4dd09b6100c1f98ca518be44c426d84dd0e7a15dc653443b89b2136c26b8423190a0e84658443989b6135c23284390876108c1d08c848877102421d446589ba1364232840907fe1d041998c7c88cb135c26e846507ea004c22181b109b232ac9e78c230c0246ec60a821500021c6423cc01309ba135c31f864108df2ff46568131195d1196009844309ba135c24a8c7e8877137426d83ff18f510e626e84d909b6135c65883ff194110de00984dd09b2136c26b844908864f3c8dd8cb119420fe463443c58026531c3d184dd09b2136c26b8443279e46ec65883f319410886009844b04423a2c1c28cfb06e20de42098e7a874f1bfc2ef43778a8e1b542da86cb0b990d3e1bd80d919f50c9e8d9940a8443004c224801308960cd46c3832700260d3c2258e8f04420ddc74a83a70e463a021d3c4dd07ca2df21bbc0130896573401485fb0026151c1a7844b1d1e0ddc74083e5077a501c292875086ef56ac406877103a2570a110c327069e0884009844b071610da110c01308961e443ca91a306ee3a041108d870362004c2258177074e504c6f7838b19f6008c21c8e950a66187c33a43a787ca100cae78423074e26fa110c01308961e448d183771d020f9426e84d70442100c5ce42218026112c3c891a306ee3a041f283c51036466ca098def08ca08846e28e950a8e14a49a7422180260a84a638e170446088470d843b1d0d1196009844b0f22468c1bb8e81282637bc036838b19f614e41f2919b0f2a008c26e84d708723a542c383ad18fe219430f82a11a9e1ac41778e5a88730f94009854712ba14a4a0394a508864a021e2c4dd09ae2ff42018bee869f004c1a7844b1cf50d3e1a9834f078a3a5221bccfb196e4a2c6c3434f86a650443fe883f069e10dc740434f869e1fea21bc5fb0b260ef4009854709b2135ca0393310d621b7c7478e5b024612ea1e2d41110021e6c2998335244e361a1bbc4dd2ba2515c6f781cd1d290d4e2258012864f004c193844b1a810c9e6ab84db09ae0c9c23d88310fe2349c6918335a516004a193c37f1aad0abe22180128363112400940e58c1e039470d403d86fe0cd2009c1b100260c9c6b082af007a0d4c6a88603088e56ec6ab8d5b10361af444480da86df0284080810509210c9e15783cd11720dbc1bb803d0c06136426d8327078a3b7475443c588420e1421c4327855e004c01e8225088e56ec40e882d064e3b1477495a91ddd0c9e26d84d7064d0dde01e8603055e004c6878d1b0ce256ec40d8889088e37ec68a436f855e0dbc8d08441055e0f3445c8013007a136c6848edf1b6e3a8c11284471d7e56a476d436f855e076c1e688b90f220d4c6848cb71b2d0d4e22082af878a0abc0d88013007a0d4c6a08e951d1e56a42ec8e8086a710dc1e282af00260dbc77c81db1b4600b41a985d91d910dbe21b837706de076c6ce436f802600f4016836f1ddd0dde1bb803c886f00f40d883771aad0f161e280d7036211921e2c2af03620f1421b436f8a820dba1e2c027078910de06b8d40878b035c01e85410362004c6b08d5b06df135425b42fb80f601e423e42af887a00f400982af1d2a0bec74386032b76206c444836f1cb622c40ed8d8686df0bec157803d1d0e56ec40f8807039237bcae886391d010abe157836f1a1e009c1c1803d2b7a56fa1b7c00f055e0bec21b836f078a34121b7c36f007910de01e836f0026346c1a9802d03b6338a157c2fb01aa0abc31942fb83620bec6a0436f89b6135c563838129690d4ead891d506750bee0d8843d1aa206c401e8d572b76207441684db09ae0d4a157c1b1002600f41e883bb1ac23534ad88809104256ecae041b1807a0bec0d8802b2b6e0abc1bb8ed6855f06c401e82fb087a00ac29d91d10fe220fc25b83771dd106c60d88441055d0c9e338838508f106c6157843705f600f40d88ebf2b76207c41e84b7088e3b220d8c2af09b6135c1dc8225064e06c4b138c84836308940d893a70e020cca0d8c013098606c417d803d0772038426d8c8b0d7a12fc76d8da32b7250e2193c3b909d20894b1342af886e00f417d853b0362136426d84d71d020dbc74383270c0656ec411881d10421eb43fc848109c2105c1f28e7b073a371c157946f146632c46f7846f0b0e39cc28981ed1bd10abe21b8e8109c206c401e82fb06de3a1c240841707ca0fa4add881f107a12dc74782af09320eac26d84d7190a56940bb86770075138617d803d06de3a1cadd84371d02207c41e84b71d1e00f4743848109ba136425f8c7d09d212561f2962689030eec6de8e8e86df10dc74082fb002600f426e84db087a3a3c35e84b7107e21cc6868def06de13842618481074210c465444818862322a1b7c36f09fa0e84276436f810a167c00984d909b6135c94a8cb1197e498c9bf42af807a361c17d84371d0200a429d82af1d0e56ec6de8823103e) (q (ReplayFast.packedGroup 6 0x168c24d832e89b7071c837443f9f360384225843f21ed07460e88a10888b191c34786290e3e044c44a41d19e7e3fbc0e883870d16437a1a7c3c907720f341a741d18b46027c0c2889903a21114523834e8937061487a83cb0686035e06b80c883a33cfc87b8f9b087e027c24d90e703a2437c1c38b7a89373cfc87b8f9b087e136c22390f30b4643dc29a8f3f0046126c7f78865172e161c37681c920dd126e0ec81c7218e126c83744db9e7e089486f86bf09b5074679f855b21ee16140e8920d09b7431c0ec868b1fdd074679f802310da21d443b876f0f3632dc7f781d9038e431c83781d10022219a21fc53500460f241dc83cb21e6439c87a86bd235a21d443b876f0f36074465b90c703b23fba04fc4db013e307c26d809f0bda43dc29a87af1e7e0df486f822521ce10fc7cd802306e2168c2c291ed10ea1dbc680940b03b2038486383c9024643ca26dc44b0f5d027e3d78371013e567c87a409fa1ee14d434387af013e10fc7cd8f3f06fa437c11290e706e22a441e490f30d7a46241ec841d2c4232ea21fcf3f0c1a0dc40c28898813f0dc40c2843f013e3e6a21fc0c31e7e008c26d83cb07920ee487a90f321ce516c2c287690ee2468c43b8ceb047643b421f90f689b70dc40c28342880f112c5fc40d781ae036406184db1f3613747f78407088e43cc55881232399137606c8f3f06e2030c29c93810e96437caef904689b73e6c79f866121a9136620e85f5083d135e3538f1089ab1ccc15444c38e561c9466544bb80ca0acc25e44b783be1bb2250c24d0db5027e04f8342893f1c540d244958a7e128223ed5e103d511ee0ec891c88f357f48cf86ea88df11ccabf44658886572a231c29d131110eeacc8439887a568a21bc1c9189910ae20f86e508390d8e1dc83ee8343003c00091e7008a3b2c010407580ea08541b786872932195c91a85f700ea078c10a80011a4223b2050cecb014101d603a865b0536526203ac1db03960efc1e681e30e7601d42a988ee80eb084c0ef81cb0bee101420483bf079a01d40f1863d03420854286873b000234f41b188eb13ea46a44764363842a00041b1874f11d9068631e81e3079a076c808820d0426077c20280750cd217b41058915141224540d085550af243f48c0944b1e8d0f4e394876c874f02bc202821506dd01d610a83d3074e0feca0e80a1286201d403b818329310e9e39d821507a60e9c1b79498874f50741d343d3880a0f341fb83d308561014204863d04260d8a215c405079a08541e9863d07ee0a74ab181df085320dca7b44238bee01921fbd4992b8a02ba1e9c40507ea26ca1e2c37f070a3d6a0e2c37f03890e9e384865903e10e7601f83ee86f723c46c9847108ee32221bbc7970a16478a1a4ca6106922a6a060c3e901810d860b3860686b7367c1668aad05a62d62166c2d905990d4e8fd8a2c869f3fbc87990f51f361c8c873434d8c320bac11c412f951604bc5e2433587d60d9a199c1ed04ce22ca002c0050df90bee002846285af001491b42af800a4ce2123c00528e9088600293e2826b001409a41af800a1d6a0c0c0050ef9054e0028886826f001442e4113800a2162072c6d70d9e019206ac49f0a1101ee47f8a208097012c0d24079a1f23fc4123908c802718040a94005800a0cd403c801328aa3672002c0791a1e035403c80051d51004e03c80131d16153403c8005026e3aa47458387113101e60898137002606bc072807b00f2040c08281db06a60bec6c38cfb1c7e3a046f7880d004a1eb43cd922b03020a8411f94c71c2d039609b800f01c906be089800f026e06bc072c01301420d4c22182211d0e0d34404882101ca0f1470b422187a204da0d7c137002601d403d80770c0e19ac3d18443035e111417d8e870666385a0d7c4dd09b2136c26b84a5194232c41f984e88227004c221811281ab035409b4113826e00141108113066a363406ac04501aa06bc12dc0010041044e016837f0a6e136c26b811284430dfc009825b1a120cd46718d270fd6206c072822119dd096e1bf853709b6135c0138113a96a0ce2002c25b022646843f582d706e6001409b82af03b6349c6cb42d7800a004c2218ed684b70b5c745837904b650421a6c13707a60efc74a95b11d010b5e16b80130a9a226409b42d7871a004c002843f1dae0d3468440058026112c16b80051d150b5e00284db09ae0b5c40e87f9105a0e741ad8dc7069e11ea1adc2d7103a1fe409b80130a9a151444c434f826e0dc41bd820b19f50b5e00280e505ae04dc1bd8013089611241a78e1719f60f1431942d78026112c70b82218f4610dca634005800a1fac8d08112800b136426d8221085610a4002850123a1088640e87f9022506c6007841e832b003c531413786b606c40ca82210662004c37c84db09ae112422192c5290e128c25287090dfe04dc0a09393084632145868cb9184a0fdc1fa898505ae2a7c65a85a32ad6170c8eb8c4486b706c40ca801309ba136426d84d7146a110c6588cab06b632344c285472b4648c4b1394370c861c441b0837686b7136426b81b109ba32ac1f88c8c8667463407241b18026137426c84db03620ccc22183a719410cce0ca80130892110cb19885a8363065400983f30666112422181b086670fcc0b38013088613a4918870127fd06c625183330dfe11f20cac0130886) (ReplayFast.packedGroup 6 0x139c061867f177e2af40de81a716ed06f60de8b2f09ce030c33f896312be0b9c1088a81087e084c5dd41bd8186082410684e08187139c1678b7701860bac2748e27037a2af4276930889d30b3c27480f8859f003c54080c305d61a8c2748bbb12c6257c1048b2f0eee2e5494984ad2a250356952934681872d9455e84e709d20ff40618b77172a4d445a386a105a605345d840c3957a0b3c061800f1501030e27384e91e06461c95b84ad037a2e543f287e30d42205c06183a107e213f425140c39776030c2738ba11202035420e44e9957a139c4b082150e6a2a042e0821316ee1cc42808b65059e2e5426886e1256e13a43f281bd109e1a848e4806500264eec2028b7e8a03170435182eb13de13445ca44fd88622dfa27bc409176d13a62748abd09db0b645a344e9a6122eda270cbbf157a13842748b87001e2eec5bb82dd150255645d083f3172913a627084031729138655e8b77177e2edc33f81a689bb189c39082fb0c8a1a02112c22509b71d0467b44a5841a300a112c213044a05245b584411562589c59d849b85b20242112c149042a084cae385fd044a48a42238441143e49642528d4288db19c4871446786d610441a1436b8b6217ec0d8405b87ca105c02d8d5509ee13d4003836a88af0b9c020444592ca3e3a21fc777252510d69c29266880f0c3c95f84c28283129425181412715100659d8b6b051e2d3a1f3c2cb13ea0f8e0db81ea837f06fc161439d8cae176a135c73304d601921cbc3c92b310cbea1385e10bca23b204fc001083a0cbc20f4079813e01e21b9c15d06db1c944548dc286c71a4c972812a868f043c9c14009820e002217ec3b9082d0026004814988961a1a004c38d1456111c22586ed0292237c22080092396005c022886117422efc5d48b87068e444488786bd221905261c6800902920bf407083430a2e14642a68161085a041c34388df168e245c08b811b0cde0ed41a742fd82920ee41b14149945600241b688cd15be0f9ca6c83c9086a0fcc2f085dd07d61c0c388844b0882265423384410896115c894910d2242052417e911a86db1c0c1a080d919ee22aa1b2c53f0c5d052689083792219010666387a7001e10740b2831d0e060524084804106c70d3c8e5404182ca331c3d3800f083a08bc1f2831d0e024dfc5bf804082931e9c663800f083e107400486b7074603cc07b8149198e1e9c007841d02ca0c7438183ef06da14841b1841f045e002446a81cd008203dc07a898503ae071c35743638f4e331c007841f083a059418e870300120efc1b1809d0d6d0d8e0b2810915860d3e022839c8643107420f83a307dd01060b280410212200c18e8cc70f4e0c1c007800911ae459c20e841f0746027446a81a9038e07344c293a31a4901060b2831d045e331c19087030f4e0c1c00780091d960104ab18143083a107c1f783bb07420ee422b8a3c865f05841b14321998e1e9c117830704f90a8e07b81a108d9078e59c81d196d22d341f18b5a830f0e142af4185806604d20b9c37315de4a8469340d7aa76116c573409f851a12847df40678eee55fa016c04300cd000e00180d721e5000e016809f03be431c0e5906f03c643d40b98fef0d8628b44368873233621e40c28003075a0a84151908b298e43dca99844121d906160b98fef013e072c83781e321ea28b443b879b005a14fc0ef8407030d035e223802d813e072c83781e321ea161c0ef90c702e64354016832103a1027e04f8f3f01b2035c2f681731fde0d940e690f50a7e3e6c0148185072e0d3c197418581ae08341b2817b013e3cfc0c2804325ba4fa428f85211342234c11c439782e63fbc8238a571b9d035e06b8365039a0d3e0bd809f1e7e0d3c022807c869f05cc1a7843e86cb027c79f80d920de0d942008f9b21ea161c0b98e911fdd0d962f680d7080205cc1a7836482e7077487a809f1e7e12e40ed81c721be3e6c837855b02e6111486a8a55072d111604f8f3f030a536438b83c921ce112c22090f321ee18b487643978a7a00ac1cb84db0fde187c8e64401813e3cfc51581dd06c9035e06b832f830a0dc41a1832194aa027c25c8f3e81af100486a80d7064214dc1fc83d9005a0ce43f587f50fde46848d1877123f2126c873943320de07340e590f5284a3e6a190c40121aa00b406b809f1e7e1064208838b21ea14dc86f832f0672156c2c287f5116e1dc4190906f038e072c0e48a0f1f36431c16f940a8643435401683390fd6466c190922b043e30a415081ed0bfe11ec50782390446422a197c0d708024354197853d005a0ce43f791f90fda218c3f591a10642027c79f8e4921ce126c20c85af071641bc86f81730b0e345c2ad85ef0f1e11142bf449b813e3cfc1ec83e507f2437ca73904700862a4439e8610865f14f401683390fde47e462c87550e6e41bc87383f90b5d00b6015802d065d100604f8f3f030a536206bc09f1e7e107c06b90f5030a536486a85370802295424d81db038e07647cd906f218e00ac341449b813e3cfc200818529b210fe52a8a10865f3e6c0ed8fee83a3283c45b8bf90d861124879409f813e0cbc1c390df0d160742197d0d5013e0dc41978a1083a3464c7f7409f80a6027c0c281d1065e435444c843e865f0cbc87a8533004e20443f781db038e07647cd906f0c3e431a0e8c053065e074487a432f83ba))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac1f382ad136e25a42c887bf204e03c47f041b9801e240208bc149089629140e18441053a018493b84472b32003c359889d083e107408b83b9017e06e4251811d0305070e0a4829d00c249dc2239599001e072408bc41f0c521072030c149088e56640078001053608dc20582330a4e018419e890102c20cbc0c18ad5022e0ed2030c29b046e14643ac87a3053a111cacc800f075e070c0c18061120218a61dc8bde85a30b445a14625821e04d2309c03b13c20a2a308cd330702135a307c37100b6245219bc599066e3c12306c48525061d842588abe8c0315dc061427984f2110496545f58ade229a2f5c4c1067a10922f3c4470dd917961398319063626022f1c385003d178695793872525176e4fe8c748bab0bbc4fa88ea82c70bbc0b145cd836e26422e1c00f099e1062234c7230c61075e007800110d506fe08395610206003c8e58043037e075c98e85c32396010c0f08217039234a42be41d7801e000410b81c9117e15f20dfc103001e4c748e580432ac603fc0838001249a170c2e6844b08864a2c31e8469083e172c99a835d25be15c43d184ef0782000c0b98a55037e02040eb45cd92fa1bb22e1c4d1083d170623f8ecb023916ce15d81ea8b2f0f442c9c00f06dd163e16e836c82e7000c8629083217e43040b98fe48437003c000821a8ac71d0492c455782ba0564532455183963c82294c781155914468ca88e488e7076478e445588e24eea174c8a505d2023c92643ef842e0c4c0f543df8f5234f215ec0350655058e4fa8008811f17ec04782bd0b62058c1a1439f94ba29f425a8a8287370bac44e4363836e31321a3d2e115610aa60ff86070095096e5a18a6b04b62c72151d40f24521c1a148c38311cd07f61df83ee8193144415140a381922ef455d80a305be2d12051c39f176a0d1c06180a308e62e9c0648bbd157612d40078a7f02be2d141b193a917262d8c2f98bae81470aa40648bbd073e2ed455d84b5068e030c35488471092480c446816507362d1416f862b24860a442ab86f50d222d4c5b18baf01ea046c01d82e7014652740d481fd03ee2cb21cdc39f176a03245de8abb068e030c33d8b4485532aec0648bbd05522dd21a3cabb068e2dd40648bbd073e2ed45a29241024a2d8a1a3cabb01922ef4154c39f25c22ed210dc5e311fa179c476412585ce08ba064c39f176a086c5ba80c90c7a1ccc09282cb15762e4c2e582a9175e12c42cb42d38b620e9210dc2ed024b0e6c48980c9801e0d1c55d839f176a2d14092839b1726158c1768b63168a0b4c007830701920a5c3cf86ed16a64fdc350821b0f0a425a169c00f05a615445b1439b89a22e4a092cabb073e2ed45ba82d90b2604942569250824b0d1c0078b7515760b641cf8bb50b261fa43f280c9102e1e0c42787e1112e030c53f815f11b614a4175952916c62ebc08786a1024a2e4c044833d073624d41f886b707222e7c77983df08e60d1422a8ba68a532aec061839f176a1bb499a862715f62e9c983858f175d0d1e007839f01862ed45c2847717262d1453f83fd2776211c3e78abb0a522dd426885cb26a25584452868d052e2d8c1a38b528a530b64b09439fac4216cc256839f1a9e2dd21cfc00f14fe16cc5c98403170a2ef42568303157612cc2949599073e030c44d8b448b672e4c55d85b316ea003c53f815709965664b10840301860fcc5de8b85173e3b4c16e87e10fca1f7c44b8779111a47f45a28295070a1bca2d9c74522622e4a2cbcb452c422ed49288593851a0a5414780c329022d4a2c7c15909623652289c6550c49005e00b819711b90f4e2e8872d10490b5e23b825b81520f4a06cc06301b2096a111c21127d105de087869305ad026e1049597020e0764020809b00c605dc435409b82ca076c0e381772326163c30981d9063a1c0496f86ff2306146411b8039013601040318371045e0e2c28885eb0b2e164c28982230c1e2d1c8a9867921e1164e946843d1241088e289860f044644e47dc91df20fd144e0ba85130b2620847de8fb715de3ee22c9c1750f1e1fac2c9859920f1165e2ae855b20c1164e0ba878f0f1a1fac3d685991ba244122c7c107013215fe34380c28acf13442da93348ac713442a8c0c9114915168ca89ae8a8307643d3453ba7d2069c108426783da099c45f80e48a6b0424031886a873f003c25695992c42353c92c80c30e8211d429484ad24b21d0438081671a9e56640078371197612cc52e8aad15762ad455882a307e60a341cf8ab28a5314a429a853b16e22ebc5c78a7b05ba0fccaac8b9a8a77163c5b78a79174e2e344fc955907e62e6229acab50b1e2ada294cbb30b1e2eaa1b0d22919260d82292ced319824b4a286d55f1381142620d841d079a0e3a280c41b1782107a27ed04b003e3d1a1dbc40b076d10d621a828887bb0f749768249142513de1f283d6813343ec04c800289db128445e434785a60d1a067c6ab10dd030606780c089d3195c34441bf8d5606fa261c72f0985135631e84d4866b159c19a44e18d4a08da264c4e70ac50bee2f882fa887f0c0c43d431582be30ba167c4a10b650a0e39984c881a3165c068421181ea0a0a0dec315141505ee0e2890480fb05ec03e41a79a7a0a0425d40c381862edc0d3874522622e520d3c0c3176e58842708b9509ee030e0618bbf157a069c72c8b64834f) (ReplayFast.packedGroup 6 0x10aa26cc00f09b1028600780a08c0b003c30244e5801e139231fc0010d71004e000801281bb003c06e414f801e053a00ac001002918ce00788d88c63003c47b462f800219ba0e9c00103a51676007859c8c5b00043fb4569801e15a21a4c00f069118a600089208c4b0004460460d801e22ea2ecc00f15a9137e00084de8a8700042a145c5800219f22d4c00f1a7d164600785d8878300041e04581800236222bcc001166515660008afe8a9f00042e2454580022682297c00112490586000816088b7003c22d401b8002006a293c00111d9144600088e88a0b003caad447f801e11fa281c00f14bd136e00088c6899b000435b44c9801e2a22010c001004112de0078a688907003c53a446b801e29aa217c00f14d9107e0078a5c8837003c5384419801e29ba203c0010a5d10060078a76874f003c539436f801e2a4a1b6c00f14f90c0e0078a828603003c55142fb801e106216bc00f08350aae0078a7a8003003c000421782b2101a10ac60d17661d845d641c385ea18920d9d3ad0951062e00488ea801b0764006403d83161c62006c1071c46003c020800d251600f43439563232617b40d98a091a22237c85f88c30af106ce007883711a100f600681070082040c711800f2516071c10b86872ac6472c8c991830386146438887030e16005ca8e89f50b82175446f885b0bb50036081800f251607740df8ecb08fe1c4c4d3400b80163d1c006845d1ea1003610a8f07001a3d3c0058f4708963d347a9867108823d2c8c986031e2637ecaf18890801b002c2238f4680170854783800b011e3d4475287eb233600f40068f130056071c791806d0b0e33f40d985ed03da1acc061403d801a3c4c7a686711ea6153c00691831e25002e006800b1e25003610a800d0f321fcc783802b007a3d3214ac6710185085610a8f471e9a031c061867108963d4a10acf4d03b63a9c78940c783b63c4c00780c71e9a3a9c26d8f46818f1a1c06381db1e25031e10a80c706e201d400782950832107c1f683eb0a5a1e9c96a859c852b0f343058f46842b112ca928f46835b071c707400b83ba3d440ed800b1e0d031e0a38f4c801b14e465b92271e0d002e00591931e8d002e29980890b460cc4a7b85990fda218ca92800b1e6a3d3477386791e3e1bac10a400b866253dc2cc87ed10c61fc441888790fea1dc43f5881b005614cc02f944f018e002c006803505ae410c6df90530a0a19e415585810a0615642f89323116e0a5482c81ad088610bc23542d7866253dc01585990fea1d9ca3195250112168c10a4295890637ec17d884712350856255928b0a4e07aa0cec4430972589a094c19d088e067426888b9074e06742668128825f111c0574129833a131c10a821300ea0c041068089025204bc12d8b7305ae29c212dc295018504be5a38b4308ee096a094c215042601d4180820d033a12b40448129168e0c0c457872b025d0c0e5f082d7150904a610a8213033a12b4044812914e20854044830100ea084c0ce84ad041a04a45b982d781860b5c5904129915e2ae4457845b05b20c243f28783239e04a40888aa086030674256806500ea084caa39544833b067445c85fb03be1bb422583a70bf6077c0ce8215283a0c0437693d5158602ba180c21506de06760ce85fb096d0676202819d041616b40ef82150e6a00042fd835d0916190435c419d833a0f3405742918bf60bac35189ee833b19040ef8075042a00042fd89ef10be0a44109809d053e0674010429180ea1cd42fd835d091627bc351933507ea101410a80010d7208540008213013a0a7c28886b724621f5a115c291213a0df4795406584262da4007806508122a4c032962100ca0c0c1158a0908120a6c62d8b8917ca18ac0ae84090e82496418084ad06da3152032c065170508ae032822b07ea0ffc62b422b80ca08ac2048b82845703d420b816703420422032c45904561644a9088af095a116418185fb001e000420086e10e6a139c213806503821a84264807123760fd42a2440188b21ac433284008b230c0c1468c071a2111662738303094510065c4962116fe1002090c12108b11006181840089ab17ec26a456f93b20c240ae8a948abf49cc98a4549852e1e8a23cc2ed0d42131c3cf808f060d0e662fd83f30731119e2d8804084f309e4801845d8a920f2c23342799ffe002478983850896401422390010d7a11047ff84790b461bb47fe860300123c4c22e80db18f2222444586872342218cafe855f1ff23f0c2b7827925a911e61c38ff90a663ffc0048f130896110422e84791ff9149eaf08ff88a27140c2d444db879a0dba255c8df0afd0d4e1a9833a89472e0c5b489cf14124c221d7cc97075e2a6a20ec15f269a47f2200cd1113790ebe5e4858887535714a4c433f867e53642a68686867f047ca4c865b03421cec2748687042a22ac20b80012516472c1a7863d11da0ea4260835f042610020d0c4090342084c50f8af30801068620484db034229542078b7a8343103c0b383ff03425282197c31b052e34f2156c08908c1070e0f988d88373354c04685a71169066e0ab815d15c1045e95c91fc81e3112c03081050d0d01862239599001e000433480610292023c14e9193020e0404220811706e20e1c0a7844b148a509cabd851303720fc419f816115aa060c04180210e1a1acc0cd852f0956)) (q (ReplayFast.packedGroup 6 0x4834164800a80b70cc431c82fb06e2016a17dc331125e0cc417d42c986620724164405b80b6284a17dc1c705933c847828f37005614f475287ef0c3e002c0ec82c58c163c4215ec4471e82000c22584411e8a3cf433886030b2a071c790428f86962e3c17386d12be108768fe868b1245069e24181a7020e00ec1c78345051a103c1b8828f043a2dac49180a2843b0314558808b00460a3414b829d1292028c4a68b4f01862cec1048d530c962c9440988190f8e1edc10e82bd03f10a3e01d83f9171508ae0198035275d069e01d840f1562041c1fc838f068a2e2c051848302ae37b2097c67109d62b1a01dc03b025e2a420b3cc910b9e327a01dc12f003a04040b3829d05f608ac08581a7007508ae558801d053a0f0c5b59599095a04bc14696210f422814a0c8310842f08acacc412f803a04042b1812f042e08ae21e92ca842f2dec00e8563088e12b4558821307862dac0b383ff051a0f3cb108a0506121f943c181270216224c48a412f803a158c109812f087a37fa097c3cf003a158c22381ad122a059c1ff82130e824b541b383351126145428f81430c49007600e8741079e04bc92c40f3847e08aa00ed62115620f3c1b0801d02fe03842a08cf116d6281410b87e10f860f7c07981d929ed03ce4d4954704b10076b108ab102ce0f3c08480f306c248a417d8eb7004233c41b792591a9e1bfc3818b6b140a085c3f087c707be0a3c1f5801d05fe16f2147cab107862dac6448c13193e4f7c1478c2126ee086416482c487d7285400184750aee321a1b7c44709ea12fc224836f07bf2fdc5f28577168d0dbe00e891502f6012c19a8d3c803b31741b78c5b003a31521e7c1070342059c1e7925905f60f7c8e58043097e17041b180f887bf041c1e792590f4e059c25f82e70b810f3e08381a10e7a2a4217fc4bf05fe18a2151c2a30ad61a221e5c71f0d2212cc36288a10bde044a195c035045103ae075832a875b174c054872d02be354c70384b5019508a62c3806d00460174195875f0ec6466c3c7861f04520eb21dec225015d0ab62d8897a850717841c882ad0f89035606a8d52846b1ccc3c4808f0c7a0a0c3c484470c7a509c04986d3011e1ccc0ec81c9046a16841dd81070c1d0a0e931868084d718f4141950d11fa09aa0f8c48103620ee437740938c7a2114049404583e223ac02294f683e30dc40f888ea87371ddc278439980360e921bbc3df0979061e338818681f717ec07d436b8d460e6a02dc3bb00b5030603f80c0864317ec4f742c38036299a144cd3709ad08c60ef80ee844f17ec47041cd8a7e4a3c1bb92cc834f02fc07c4195879223ac0d641798bfa108a0b5c075035902c6058832081af116ca9d819501ad05a618b84ba827308040d340e780860082025c4a10c2213b200dc5b103ba006c0478687009617ec0f08fa9152d006e0f0808f08ce006c2e5866706d5006e2a385fb0272006c52c86431d722bdc2d886170c2a555c0b583f302d20d9c02581cd03c20b0c2ea85b101cd05ae2fd801b1d72555c2d885470c86185c09c87470732120437383eb122a039eaa380e6803717ec07c801b0bf6073409c85b10ced006e047947b02d61cf4274848b003505ae2a385fb011e0daca03937b0b6214b40b5854b05f505ae2fd80f8827317ec047813906d62bcc52c41398096023c2a385b90a89039e2d8804b011e07740f08a0902e5012e073816b027208dc290808f02ce012a073c5b10272023c11b8399046648a428c852101cd05ae09c82370c3a1884119851902d616c428c8521011e0e6491480e783c20734073416b8bf610440b5816701f207840e683632732170c0a18b070461012e92a9229009505ae0b58178827316c41138167027105e6047874523ad04e6113808f06c205e409c82270bf6010c45c931d146e13840b082fa82f304e404784e48273089c0478af30796133c2da854f077a04e40bc82888797089c0478af32a3e0ef604783cb077a0f3c1f987d1183908c62fd865109f5089e1b585cb0b9216e40f08227073217ec0478687091e19ec3a381991196006ca1e82010462186c1e58915179e237c2ed467b8732200a247c08f06d617242dc8580844f0dac2fd808f0a8e18642e581cd091e48d4a3d84511b0a006c0cc9179044e10cc07c4199833203e233bc4810cee31321ccc5fb011e078402080f908260e62339c25d041e2d1a116c22d2afd163649486790ce5083e107858c8cef17ec02383bd03610e6624085fb0bd202fc1cc81b0895f09e47fb4327842a2b3c4ce4265a32602ba037c0a3061e4c243f287e30ef2205c43f8ab3073e4c242569559268e4abc35a808900460e442d1806f17121f145cb406f80de12bc193959c822f028c08b841f15722acc55682652579045e33b8b7906062e8c08b92c08cef19dc20d8b6d16e602ac25a890a8cef4b0497087e5173a2f8c1b6418185f202a40c04675840203e20cac15d032918fe1ae863e835b01943b5403da33a22da000c0010079003e00781ac8adf003c2b74399801e0e621d7c00f075d19be007871a8aaf003c2ab45c1801e1702335c00f110919860008b1087df003c1f7439f801e0e7a284c00f0a1114d600085348cb700043864501801e1402135c00104d508d60008234813f003c04f4321801e0c8206bc00f01ad11ee007847a8c8f0004581442b801e) (q (ReplayFast.packedGroup 6 0x4f601d84168237046c094c40f0075046e5c880e104262dac146952081d30b2c0498a0481c70ad420b40e1877a068410980d7008601fc5b58ab101c61a1c3c492350c4e018c0708629098203a4502930881d332642c78c8c81c72ac41098b6b041a010c1fd81a100a6038c09e83af115e13fc1a4841d1901038e1098a1f0426014c0d0804307f6083407184ad0522553c3588ab116d60dc403f85fb0bda0ebc00884b10a6e47643f587ef234647e42d590e9219650340e4907081c72dac50f88af075d03863438789246a06cc26940a7a95a030c73184770525025e03289ba80ff025c03f83fb008602bc1128097812e0a6c05380e3041a01d42fd80e1232607aca37840b1481038603f83fb0426025c071809307ca0ffc02189151359029e04b80e3012601fc10683e907ca1cec1ff83fb00860384053897909a60eac01040e1812e01fc2ee873b07f6010c03a85fb08a2019424b808503d6038430740e380fe0b2c10983e507fe0fec02180e316f623cc4da40e380fe084c165820d07fe0a341fd80e901c6111c506809700fe084c14683ff0bba0f941ce820d07f617ec08d86e32af626b41c280788237166c2938a4481d30a6c04b40d1828607a204bc76b00fe0fec1f283ff1cc60dec03f821307fe0a345b59521172101fe03f8097082d03062b692dc80ff01fc10680c100c615e4216407f80fe089403f80ae816b2454032407f80fe03443b5811b0d4205e4332821300ea16bc05a85fb03d604a420780e882531cd442d84168237084c068876b00ea16bc05a85fb03d60bbc5eb86ad04ee05e2068c21300ea16bc05a85fb03d60a6c03f80d105de2f5c39d89ea81a3135403fc3b113ca01fc0c140198032002a05ac0b500fe034205ac0b501a318241d940b5816a020c0c140b5a32602bc021806303ad029e4e88ce9033d028605380cc80f32dac5bd8483164a02a42c480b5018608d45cb40438426472c1e78417025200fc0508043036a10b2021d1cb007e10b400691cb008605ac083833f079e105c0948aeb00ea17ec06882eb02361f2c0c885bb076a13042778eb900f20b42068d1cb079e105c09485fd01a200340b582cb020e0cfc57585fb023a1264af99263033a02420dac075036a24220b5c075081904a62ee834e8143041c1124075842604a441b807502d6077c10980a10b5a04a40c584a2814305ac03a84090141081604e802082d701d420288b8829f26bc4d84075840a084c03a829f0b2602740808105080a0834102814f02d60fd448a866b05e217dc2fe8414840b02bc1e68224839b20dc52841b58b3e046c697822728dd06ce28881b281a718f41564097881200ea04ac341080d01b62c2853f23da143c43b879b1b5a0042035ce2701f100ae7f9802b0a26228a014c011005201ac015c02b12a901ae00885fb0bda182c7f9949b1fd500a6008805b097200a40d0812900d61014109833114aa128a014c06b077e00a402d84b900da2b0c240834f0dde1c0c0ef95ed01f101b6035809d01b2016a035c8b900b500a602d88b900b6100c1058ac3007e4d940e691308023007402d806d1fce14e400d90d9005201ac7ca80951fce14e400d90d900d63e5404b81c920d2004421e90d28023006c86c80d31fce14e491387910022112486d41238c4e1a1c1a840d38ab612e486740979fce14e400d90d900d63e5485f92270f2e21e4224843d21b62c046ee90d2812b435c09190bf039241a42c39227040a1e4435e84b32336206c86d923d0542110ca6390d318224212035c1cb03be22e483490bf077e0f4486890d70d861d0c464875701a6434c84282a1090a5024311806b22f24a32014c01d00b601b40148f95012a0f4445c409583be42fc0e59069003643647f3853921ae08f4842806b208a157404a83bf1171025685f90d921ae1b0c7f390d1064a46b43ab924f10ee0a842ff94c70f36245c66a406b808622e404e88fe8053007403681b521ae08ec0e490bf003a01b400d90d90d863f9c0148539244e02543cc87970f2a1dbc3ec91f9012e1dec03585f104de0b941708b0104860a84a63908484773f9c014801b21b241a46ec876f0f3250e20dacab1003643647f383bb092a4342036c1db003a016c036928b038e076485f800d00060e2c86790db0d0e19c45a38245210a197448c835121a501b602d800d14b6000c00e928b21b619c45a384031f2a16c486c853303b2071c03690bf121a0b0416a86bf041252746648301179609a4039406d83b2071c85f90690b0e01b43aa886d233606d46e882a10eea421200ec05b003a07561c6800c839b1c0c2ce402d8bd60dc40ea401d805a016c1c6844b0d0e000c2238565071200741dc80c308be1634234820e803b110400e962706f500b602d8a2b005a41242ae844b0132000c7f985651f3a00a41c490e106f2079202dc05b1e6e073422e8f42839b016c79b81cd057a3c420e6c05b1e6e112c7a2823b1e0a168c02d8f37088e11047a08c0100063cf430181cd049e002c33881c90b2a3c8211dc00303be002c11d8f450d0e38b211dc05b08963cda02dc05b00363d0a02dc05b1e8a4a2c162405b85923c14015805b1e820cec3f791f90fe221e411d86370a1637ec2bb82fa8593016c7a081db1e2227dc0ef800b0d860d4c2a8405b80b6076c162405b80b63cec2c28f0508923a947a287ef23f2) (ReplayFast.packedGroup 6 0x82c2d6803f0362000448684d10c8218ec1ae863f0e72167201cc2d5168d00ae00083d105ad00a612180388003010c202820d005200ac109800100921dac13d8273051a17f42fb81ad012e041c0ec8f6100a2122c07286430a9a2452015c213000200ac001806513aa01240228cff2a76030c3948d1109de010c48a8e632326112c1fa820d110606f4126808480cb000401489c5041a030429d86ff02f100ae0228049094a2dfa000c0650002000c022802b015e010c1fa82fd0052012403a81c9042613bc649808718e6196a000c04500ca00ac057804307ea0bf402480290bf62dfc8bc80f7286e0d042258441046e136c0e480008057012406180450426035c029806500520b2c021820d005613bc6888cff22f2148c053872907ea0214b09841b0d762db2015c00d00a6019403a85fb0bda0044001860b06fe00aa032c02903b201243b5806500da041c48a820d00f101b6106806d00f301243b5804307ea0bc413b80290bee17f425d406d80860ee403680290bee17f41bb406d842601243b58107051a00a42fd88e5039215642a68051012d00a602183f50052019403f80790092010c03a85fb03d6084c036828d012e02d4331866504ee0d9c04a80cf0a5e15340838914819f159c75c40b581ea05e41458621057628ba04bc049008a2d1c59b9327168501b61098045009200a403f80d7041a01948bc806d168e2cdc3958085963a2cfc59e812d168501b603f8029008a499c96f8079008617ec03680af05fa0f2499a844b064e0972036c02900fe084c96f870918e60194021818b00da20da03fc029010a025c05a828102f2084c03f86a3298d02d605a809700860fd41098045005201940248b4723b61c1459b872b01ae2cf45a18d9906b62cfc41b812d06d62c7205ac049012e2d1c042804307ea564c0148065008a01d4146827b02f202d41098915166e2bac993818b0d9a286205ac44b0109025e042804307ea564c0148065012e112c48a4097805201e4032804307ea564c04281071c46112c1ee408580860fd4ac9802900ca01e404283c9016a025c1398e2307b902d603c85fb008602141e4855307760fd4ac980290426033c07080e3016a088c0fd81d281c72cdc0248b47005201940228043051a4c9c3d2819481c317ec4868042819f084c2fb85fd00520a0403f8427097902d602183c9016a00a203fc029050205e413f8273008a4e2c03f4085805217dc2fe80790bf61bb40678273050205e404283db0bf601d42d98916819f17ec376804307ea564c014806500f2021404bcfa9012b041c02840858426011402183f51c46564c0148065106e051c6cc407f842a073203cc079005201948c9800d29ee084c41b4079808617ec945890c80db1344190402980860fd4024876b00ea17ec03c8735042613bc03f820d03d617dc036808500a600a2042c213008602bc1e4829106b500a60148d3d147d01fe024876b00fd01e6024876b00f201fe006826480f301243b5821309de01d42fd81eb041a20dc036c04307ea01d42fd85ed21963e4c7f2806d1d22430c2c183bb010a0edc51f4049842601e4071807f0092464c04a866900ea17b441b800904f2002c1c283651f4901e6024844b008a01e402482fd0e76010c34081c9068203ea024c045012e1e2425180cf0092025433480750bda11141b2890e812f041c04b40cf801a025e024891501c5012603c873b0bee025ca5083f706d237841b380e30092195c03f8837020a233ca7b409788ca568a04ac0e1020e03842fb8079008a010c2fd83a901d2025c08c82fd0792388ca4c826b073a19540b180cf012904663c485fb01c20ea403a8fb1001a404480e92270f26218c10685f70e7619a42f688370232443c2bd853b0aba417a08cc0e10bf60ea403a8fb1001a404480e92270f26218c33485ed1f6903a607083a900a601142fd807f21c200441ba84a281c30384057814901c317ec07180e901c2464c1e240e9851a01fc02285f71ad22b4407180790e760a6c06b88370b5203a45b98b6d155a2d2c36386f124822dc45b785b70cb21e72074c045051a01fc14d8d6900f25484392830b173a2d443f087e5104e205c97b820d174a2cac4f1881481c701fc02284a281c317ec1e2844b0bee01e439d804515d2572c4d9866f1a7a014203fc399008501e61fa8042808b1024021c04508960384109813d02360a3403f80750bf617b45b58b3b01c6010c5bd8ab111c607141e282d91d2220e4a7d820d0b0e072403c838120ed038e24180e104262dac14683fb081e2e2c5c89291083a1f940298817071e08341a292fd164901160948045082e038407182b501c2084c558828d088e034c5c883592a81038e5588045082e03841098b6b02361dac0718a2309361b72071c0e101c6011607083fb0bee17f40c88213027a046c2fd8105020206742a980450ed606b41bd88f302d653ec6ff81190cca0fb4467848d078e101a022c13d0bf6154c1fd821300fe2914ae580e90d0203ec0e4804516f5067607083fb0426046c146807f088e11046ff837b148a14720c8c043071a010c15a80e0827b03848c9813d0322010a09ec0e1232604f40c8d28b056904f610980e116d604f41ff81d9032206b462b809308b1064609e81d90bee464ca7b816b81c205ac074876a82d70ffc08d80e105362814aa789d306f5)))) (q (q (ReplayFast.packedGroup 6 0x2b45b841998b8e55fa0c9c13f00c905de69982cf0481059e02884f70029052e7d48074828b3134028413789a2005209ac74f0a4d04c6311830c825701441d08014824717a405f81fc823f4e3442491f7096a04aa08ac7452262353c25680b92c4200ec1fc80c3172e043e14b8075169e04c414b807501462d3c32582f70c560b7c1048b5d05ce2c9408783cb171e0cb4147410f8e4e1b2443e93e680eb01d40878403167501d603a8181021d03ce26380f2821f11ac08780650146048c1178b470aee2ce45538115023e134459d4115823e11e40b28739021e048cab082971aea0a340518b4302be08bc5a3857700360b0c376835d0d3e189c32092650b8a045208fc11f1691048e08f82ed1691047e0878b1d154e2d0c05185d3096a4e346b180732c7a211c29992030f9e24c44969221113e157401a822902ca0dc4300838506fa0e0c39f829d00c2118c151912e821f082408784ad0036048c286811e82472cec08f8b43021e2cdc09182cb230e2d0c5a38477154e31dc59c84b1067a2d04009c0132619048e5a1810f166e047c256801b266a2a9c2588b411c4e4c1c1ad8c77230d047e5a1814b1691043e5a1810f04122cdc41b8f02821f2d0c00d803f021e082459b8f0305960d6c0db8cd703d60034914410f9686028c94988530fce0a343bf810e814b16942b9872d0f1a1e2c3b3880b023e4e7423080a52841047e949884d22ee211c407815f011a378c6a9888123f904560518b430992263c4c68bc302222ffa087c209166d03ce35093350bbd03be055872d0505004e1338641002503a6165809314310326349810f05ea03241318261026a5252064c69305ea054c06487d504be3bc206cc06300b503260ab817681730a7408f8d4e816f1e8ca138d3c816b023c626811a8133064c01a894e801b0264006409b81e64bb2034c5d101561d24329810b026e12a440b92f080c7014c00880990b620dc403195251fe5018e029801106e214f404c809b23b21fac8d18063016a040c07f80210a6a112422180691fd6121cace40b5816a014c00883710a7a47643f791f90136026403191e903ae3faa05ac09b0132000c05a868708be2d1a05ac09901363fd4315857e8137014c00883712a4902669458098807319a404980388133071c04c407d80c601f204cc1d9020e026201cc9f5045e00e204cc5b103aa02d405b8a5b121a030c46f89f50136026446f86bf1692092c3388002816f018c32380ef058e1c2437f870b00c602dc32391831a7a145496f88a7085902de4ba832f015d02d608381d9038e03648c1851500c603bc34385b1020602dc3808711028a0c7403289f5015e237c1548b4718822ac405a8a1f0a22529c9a48166816f040c07f8063004207640e380d92306146428a80ef0d0e16c41438151016e10b4288838b01924a3405c804519be1e9c4fa84ef218a43048668123000502e61fc800f2ac2045205bc0b7017203a402240d983b603643e991830eea145428c86612a0608dc17188a725bd03561a280d4832b06ec2c54181ac8600ea050c22b014105e60f6806482e70f5c1d0805082130a6c56b80f51c4604220b5c32b03f104463969185109a21fc8bb88470f9e480c42981110962057c054818103f248844d1807327ce00cc2ae85330451058e0cb802082431e24051816302e605ac39680d716f20c0c55f82f302f208545cb8453106e2eac95b87e50ef2205c1f88ba30156354c090934682f3058c5bc817302d6028c181896712d61cb406b84f126120b2c4fa87770cc248d49cc8b3082e7058c2018789172d05ae3c48bb882c7058c06b80a30e421ac40bc88f5157223e420f8aad02d605cc1ec819500de0b2c4fa86c30cc248d41cd9399154901be5568ab901ae01bc08b419581461744358953d0f0e0b2c4fa80010ec105e60b180d7014619a40bc92e1083605f40c8cb6d07e22daa0bed38d109a21fc8bb84b50e421744055939d1c0e47f49d8808d1d8505e60b180d70d6219a4051836d16e605ac16e92c102e61f941ec8e150df6205c0dc811682e705cc1f88ab282e74b841f88b9c82d7058c1a38b9082c7566425683f90e7a100c25f8b8b014617442eb8b6b171e0bcc05187210906559cab5837309ba1f720a5cb3725c22a9a035c60101450006000806a8293000433a41178002045a0a3c001033101be000806e827b00040f8400f8002003a078c00101e101860008060825b00042ab4129800206fa08dc00107dd028e00080a28233000428440fb8002140204fc001013d02c600080b081f3000426140e9800211ea072c0010855038e00084d881c3000413e40cf800218ca05ac0010f4102be0008568814f00041fe40978002052a04ac00102f9021e000852a810b0004306407f8002176203cc001087d01d60008a9680db000458c4065800203e2028c001090101260008746808b000416b404380021aca01fc1df000d005600081b0800f072c00384d1115a1a1400a830708920d6c2554015800e13442c940078086006c376863b0c824cd41ae803f0396024c2c98105013a008402282090e7222944ef8803002a35d408e80070ae1011600080f915ba0a7a021c00100361bb499a835d007e072c04981db060e03e42258443245215f49e194c725e645b4277838f122a07040b9403f917200fc04e80d8807f0004b10801b2396) (q (ReplayFast.packedGroup 6 0x18610482e70eee013202ac055008900d6032800581820dc402680a3014e02ac39680b3006a107c55f88f911ea2aa40af8ab100c2030c0028aab05ce0e6c03382150be62b02002c64b02be174c054872d05f21a4c1108005055e054c3b987b30aea15cc3ea89a3021e0332030c0350146030405380ab083e057c02685d3157e2ac40598aa90e5a059400d82f90e7e04941178463008601841f8868915560b2c0ec8aa7246a2ad455986450d261a6c80880e7156e12b403440358182029c05980a301561cb402685d3003600d4334873f024a08bc02186870d12072403a86270c8a195c0398c0907e202340658ba3255e0e4409a408d8146056c920817d16bd01ce181839f048e106201ac15b01461cb42e982f9018600d4181839f085e192c241816b108e480c110811308321a4417382ab293a06a4a5b83f1080100d6050815b0146174c1b880a9019212d49c6811f2c7a358c03988470b4a023401a805d24061d7c9d581f68193028c054817102b61cb42e9837112d62d5c0c7818d0192211c42692030f9e45dc43f81f7134603349f38575045103260518b97252611bc1828bab07e2589c5d18345075902860ad80a30ba60dc406480a9113e1ec43da87c7109e1de4abf938d1346033433c866d12d6259c5ab808b011a09c405080ea8193028c39685d305f20c0c1cf842f0c9605ac42392030442044c0fa84190d2206a4173949d055502ae02680ab01670a5c03e40ab96a20db40518bb915722e4405485d300ea280405582e7024a030c0598691175a13145f640b38c96028c5dc872106da174c17c800502261ecc4509221248606a4a4e8214815701d45a880a317721c841b6815716c2266c50180c90f9a118c5d240a781820134ab0829701562ae405384791759029e2df80c316a2192c03a80a70146174c00d80b316c222942248a288157558414b80c10b7e029c06182ed009a028c2e982f902d2107c217815b0156192c39c80a30036487442381130d1a53343cf40ab895a12c4055416ba43a028a0b4d561052e0a342df80c30d62028c02680a9019605ac0b4832325fa25441f8894c82d7028c0b88175126607e43e4826c82d3059439c9561052e35d414685bf0186013405185d300360dc40b584ad1ac605a4b1e416b81461ac4065815f0b7e030c1768739058658d434f869d0c4e19041e0863f24ca150c1a2835725fa2e620b4c0a9252601cc42385330ae6480c3e7810f82d64882073c5d30152358c0398a8d0abe3362060c745080649641fc84ad156202e4b1080c3172e043c3d3807d05ce0d2a052c01b0896179a03ec0f502ca200c10887bd00fa4b7c21a870105ce0c7203ec00d02ca388c06080e700fa05a42488604809b2a940528001164a01345958403009a2cac05c806b1645029625b815701460134595962116623b4c592840307e62c8c6da8b26809b019425b815f0146249c4958aa502da030c03a804d166218ac25a811f28520b7c4148b1f0b4e157c5928b290d1e4b1c05285e1164d01360b68aa501461cb423c8b2909624614423884d101e45dc0358b23164a006c25b815f009a028a0b6c065096e057c2df8b31154a047c0928b1e809b01341f88b268283019401b8143273104ce3ac840b089a17ac08ac0f100d504469e7840b28860502086c44b029503de08a809681e710d4119409b8136284a077d11522461c8c7d240ed870a002a071c00104b601d2056c01500ae1702055c5050585021e00d816680af006c2628172809b03bc6a991fd068a014c02a4037a55a0192009c4cb007500060008b730266015a000c01300022de425a8aac8003004c5b58001059602b45564013955a00041ad8b6b0146106c02680010596021c2b9949d16e224e449e80130dea1a4434a8699065258f2009c0a30836013400082cb010e15cca4e8b7112724a4c426917702be015c1b887270926486c1f88b6d01561744703934723fa0e541c980370aea0234076875f28c50006051804d0e4e004c0718b59000205b2071c013155a2dac07184b5015a2de2071c0a3009a1c9c29440ad8036015c02686690836028c2588b71067a00fc1f8893516da0e441e980f31189021e0d4805706e201343348939127a106c05181b7164206644628b6b0be62ab40888b708027028c20d815f00ae013449c893d00260bac556807516f250a425a85a70abe2dac34783f116da02942f0401380ea2d6400d80a30836015c0268669155a0bbc9208b6b09a200fc19e87c507e20e445b680ab0ba217841e983e1096223140658b7100262c8202bc04d0cd2021a02ac3c9071d013606189390836028c0718b6f01ee1cb40af818116d202b411a845523e6015402b8b79108e21245b6883523ee2ab425a8075106e49040868b6b16b24b1c5b892d318d6013492b4181955a064406180f70146106c0af817d16f20b4c5b540f796e603dc099c40316d503de061818116e5038e06180f701c6085c5b940e3818620541a295a3089e106c05184e70e5a057c071835516da02ac2e88e07095a034c18240e38146030cad1842101ee19645b4823516f24e4c556927516e102b65b4841b018608d45bc80a3015a568c210831508622dc2056cb690836030c11a8b7901461cb42738b6f08e211548f9822d1096211c5b681330152209c41a8b21015a0d1496a8ad7063d02b637780e30722) (ReplayFast.packedGroup 6 0x1edc3b281530d1a274406681e70016090c795401981e2021c03a8019012a05fc0f58017016a082409f81bb09be14c42a68e0b0052122205ac0650896021c03a8019012a05fc0f58017001200a46738da1016e200c0708907091102560358087022a02541048093001205fc1f394f6812b010c0354019802e00240bf844b0031021e0bf81c9023602d40728109039205fc08d80b508660c4c000828d002e0a7c0a791bb1dda19942f4842108820fcc04380950e1e02f417786ad057104260e4817f023602d4072806a820710f404340e58866005c93b843b22da051205ac28d062605fc0e4811b0212002448a80b5074a000416580a329661f943ed8779002e0bbc2e6810317121094072930907ae2bd44388c6e816b0c4c00082cb051a00240848915014652cc3f2877903920a7c73180b502061d3205ac17f02365884072805107ae02d41d18162821305fc0e4811b02120e5c09e410986260004165828d00d615bc3f28779027a040e1f980ff814600041d38b7d03360872077c0ef04862c4a077c0172122092484240ed802e436411f90a281d70024005824900b5039e8348e7321b1012e00b800902fe012ca92817681bb005c0018249047e425206dc017070a112c27640cd802e40f4121904a803f01d406d80cd003e36e403a801701b2090c81e40db802e0024a7b8383070a090c85040cd80ea007c00b9053048640fa065d6210eba496205bc00901da007a03dc371014d012629c8075002e002414295251c160afc0734029802e093c01440258e021c0c0b7862c802f005c2258049002e009403d820903be1e9c03a817f014a111c03e813304b901ee024831b004a005c2c980b7067a01ac01f4049802e112c00b802500ca077c07f83cd0b25009600b844b004a005c0bf804900f61e9c00d84410d0e0294223867300d608240f581110bd501ee024802500f6005a064c31b04e617941008d3c80f7111c6a780a5063602dc03580e1065e001419e80dc8093009418980c8804b005c225801702fe0124047807b00ca07ac0db8239014a111c047806502fe04fc004802501e220dc03580cb001500960048075049e002c01285190bfe023c6f280db20a6033400f83710685036e3c988630f2e21e40c380db20ae1af482a40cda2420ee407740cb803e416203dc049011e005c03281c900f609dc13a8273088e07cc2be8d29020a184a03dc01701e20a7a024c04901fe0192024c075002e086416581e1088e110434380650002072412d8003009204e438e830b0fc21f0c14a825480931a1c004857d01861c0c3858d292452083c92c84a70429005e066820902fe005c04790110092002403d829f0cd2024c41b800b29ee0094a2481e5005e15540d280ca80f70124066820902fe005c047901104e60a6c035807b0c322f4c0f58007106e032a03dc04900ea05fc047901101d5005e0668049001205fc104800100ea006c07f87a3298e06dc71381eb0892001c914836105c60b1c00b807b246a027412d84c106bd03fe00480f3895648a41ad8cd7106d03ae07580ca819b033403285e5063601d4047804902fe404405b806b01961524075c24f001254947ae8e0b20b902de6c280b68197002400595250195039e004913d1eba178c82e40d9801213f2066c04900ca001402040cb9c16412a05fc1f30305012600480490c6a0c4c03280cb046e1d64a6a829f0a4248c40c1920f017e080c1bb873d071e0142065c049051a01d416582190626000403987e10f860954313806504e610dc13a81c90c6a006c0bf8553020a15f40f983330c265884098863080930124064c2e7041201f4119404980ea000403280490f4608dc3ac852101960dc400d817f02761a1c0a8825b0191032e03a801b02fe04ec34380cb04b60324226916d00260392064c00900b6549470590448093019400481c9003603341a68443237603641c780e7032e04e40a381cf01920122073cc4b09e61c4496f40d9819a110c8dd8619262e531c1598449094e00241a6862700ea006c0bf901100ca07b400081df1df607241658219086624540518b890e5e03640ff820107aa055418787e10f8609546888561094503668ae9525155e2e043c889710a49033603280090392006c0bf86870aa603641c780e703fe08040cb81390502033415882eb07aa13e402440e7989606542c040d9801201d4000868704b6000c03280d9040204e414080e705d60d8402440e7a32a0bbc387844c81b300248bc836116fd03368ca933b05de113491d870e819701d400485f9049a264a064c687026a110c8dd916e81830024784801f1f0502ce0f68098803b3c247ad8e731e490026083800900a6036403a801d001202ae033812080d33e2428d903c803b00d412d8209000100260348e2300ea014c07f844b020e040c00e82490942002407982b108fd01a608380ab00d202b608381df0082072c7118065043615f2055c107014201a2054d5610412115c03e806b10a9029e01d80148143388c08181070f1251ec91a81090d0e1e8c05380a1082620dc0a0818b03c5029e081810708ae02e405640a183d20bbc01bc143006d00fe1d38aaf02ae545c01f8060811b035c08b406980a601aca928011198a01a46884073861252cc0964069841201f2030c0a317060e9c5c48aaf128225149c6811f00c22d6a033c2090009))) (q (ReplayFast.packedGroup 6 0x5c0328025038e4a2c00794270af9003e00280252516464c1c781c7002e003c032800100ea0a3414f802f020200da012c065005a005c03a828d004a00cc04981ed06e2002401c83e706c600a40154033800a019400082cb086e01cc3f087c304a2096410c8627284e2914279814303d2588439982b7127e0152012c06503da0004016801706e201d4146829f020200940048449005f0a3403a801700ca20dcb10802d00020a7c0808025095a0a9c45794d30d460502012c0050596072421b80730fc21f0c1288219004a00bcb108054805b019c016801700ea040401a9193001e4a2c0e3838f0066509c0574033800a0194000828d053e00cc01bc02f00e608643e04035805a01940f68001002e0dc403a800905b60b64019803901a603c4acc836300da140c1f3838f01d22c2c04480d48067019441b96210dda4cd41ae862711ca00cc01b94c680130014257800b004e0022019c005051a000406b80790fc21f0c99a8cd711ca08641ad8252805b00140328001002e01d414682cb039201cc3f087c304b209443138219005a040400c402d81a6509c52280d1040d00660e48065053e23949318024802f005c256801923260a348c181a304120004457927f0a2a10f460781cf22d62e4200cc0170b2e0064189844708fa0e3a00cc0170b2e064c01a806503fe052414f81050c0e09ec0cb870f0065005e00b9193071e3d84104801723260e3c8b6829b0002005c8c9838f24fe17d48b681d900ea076c146928b2306041406f86ed0a3203f4085851101f228ec04183d701f62ac40d394ea802f005c00c8d4f005a0a648b6838f02320a94023402d8032353c00b81df0059006600b8149003200fa022c00520063f1c10f8ffa8033566414d916d00320e3a01fc065002e0a7c0cb82050b2500661e68018802f005c0c9829d002e064c6a7802d80ea0324401916d071e1104607844b000a09e46d086ed0c9200b45f684e2802f005c01ac0f10355005e002828d05960c4c00080730fc21f0c3f2806503fe0bcc0a4837100ea1eec14f80f504f6060c12b810b0c4e016401a801f01ae030c00b8f7f007e240c806403f80be513c0628184806b01940cb81ff003e008419e8083010900c605980648053100c2c94019854a01fa00bc0051e3219c42394009800a002c04c8fc2800b006c03a8005002e05fc00481df029603ac06e844b1b7203ba004c005002e05fc030801903920024225807b00ea001400c952516f602ac01a81ed041201a40004009800a002403a801702fe012c25082890d0e13b434580db00fa030c1c3846c804b0bbc98c897f01a1007eb1082ef24b2032c01281970c5d00761b881671229001603a80190b260074014801f04120014053401f82fe07ac004800100ca04fc0db801f059a002a014c0090032007403d8105002e0c4c0328b7b071e00a493b916d086e011401884492ae100c600c800916f60e3c00b927722da0122014c01d0012006403d831316f60e3c1a280010596028c146829f00520fe45c58923090500a600c80fb0121007603a80190882112c01480a7006a0a341048dff014603c400c80a7006a082400094b30fca1de404883f917162ac424181590439006600e81df009e006400e81df013a00c419e809300120a7441b80c7003e03f41c74031807e007404e81cb003200d410484cd002e002414f838f07e200c200ec01d00de013e01f804e80df007400c80ab007e072400e801906e2549401a81ed0412000403a806984b603b47ca94392432039a019c62f05dd00c60b1802fa63202ec0f7401d80ea00641b88017001205fc0519525003a19a40219277053a07b4000872f067a3bec8088403071e45741f8916d0f22012403480c1233618f4121808d00de03649e28e0b0116072481b8e6720b5007600c83712a4a01d40bf80350412000401f801d03d604fc0db82cd01b1007600c80350412000405180c30e4e0a34165830b0fba0724004803f1df60a7c07a82f303da0dc4a92801702fe40448ae879123360074a2493c5005e00c4019815d035e042c0c1838f07e207fc0f7403f867a006600b817f0032077c01f80618296112c027c09500e900fe00c828d03be028c01f8093045e20dc00094b30fca1de40278aaf171203fc97083f31705013e00483cd29ed00fe03a828d00d600fc03583a7155e055c05181cb03be022400b80090002019416c80731c2a002c3f28b7d0a72048c6269449009e00c4019823103862d6a00cc01900ea021c030809581d603bc6dc80dc80c3025404380750032005c004817f2a4a0e9c0bb9229155e055c04d863d246a07a405c80608137002400c8075010e0254a92922902fe005c0bb844901520f5c68880cb0256197a04ac087003201ac03a8017001205fc04d809502ca0c5c23182a2812b002403a801702fe026c03581c900ca10cc29681032b45021e00c801702fe043400c811501e201f60e4808705ce0bb4104807d10a9021e06180a3059600040328d1129661f943bc80ff189a112c004805b08821a2c0018c1b08d9006604a8087016a024c5c4801902fe07ac0048043041204fc0db93e1016d02d600c8075012a05fc04381eb0012404405a8209027e06dc04080b7803e002a05ac0091df6019418d807503520a5c051804d0ba60be400b8009074e5494061915d169a488439387990c96) (q (ReplayFast.packedGroup 5 0x104c012400f8012000c07880ad01410026035800300ea001c00480411a22000400f800b85b2025a004c1c903be000c004806b00a6001c09480a900363444177801d002200847708018801301ac001800700ea48a4004800b1a221ee400080971706029c02882d92612053427f84ad17024b3c5c4400b800e000c0544009800600ec9b296210006028c00380752452006c000801315f252cc00e801f0fc214cc0e481df0f86002c00b82190011001608a8004800f023c003400380ce000c2d8800e800716c40014005800a05ea012c005121d008e44e804c804300147b8401f800a3f9200ec0051fe500660028fc4802f001412840159f26008c7c99067219642fc739853328e5000e071806500ea001c0018063002e005494580f2802b0014000800700c6000c1b88fe51fe600547f382db039616444fb803c802f0014003800323263f94052844b03120b0200ac005000e0194031805b00060dc409f8f711f82008c0184003800e02ac03a8003000e018c009c25b0001000e0ec8003001f001c055400b800a0004032825b03da3fcc7e28f711fce39cc8e98336800701d40ef81c900ca00141b8800703da000412d805b1fe63f140018f711ce61eac3ff87f30b323f9c1c38fe92bfa11047f64007820e002c003829d00d5002e003800b002a004c18c8313001e1e7c17486ed06ba1a84225805102c2060c08e807702ce02c200ac007053a002c00780e08027003c09b400b800e003c05c80f68013111c0654007801e006400381db2326071c945918300ca145c05f80090016245400e806b087210ca005c00f03b6464c94591830a2e019405f800903e6146428a81c7020a002c012829b123e2914a8e80cf002a015c24f400ba51624340534009802600ec22683d707e61274b004007800a001c08a817a800f001400b8019001e001c021809303da2824257800b0012009c0c981cb0042029a003c00f00ea019401281ed003e001c0408008802f001400c800f09ce5884009959900d6028c5048b8904f23ffc257900300164044917812f004e169400b87eb0fea40140c981cb23361d9c57b8fc70c9e0172012c00117122e0c9708096800f019400383e280430efc022401f800e064a00cc00503b20b2c0078075051a000403281df00e607243f087e50f861e0c080825904a202fc0f986270432042c00c817b0042007c06b8911053e009425688af024e2bd2012c00502f61434251401f80ca004cacc801f053d008616580210a2218bc04182ef2c4224d403840198202072403280f10882111c14f8dff0032007c2198149013d003e083800e802f0014257800b1f86141c19c400f80ce) (ReplayFast.packedGroup 3 0x6001c00281d903ba076c0e38009001e01d4020919300d6003402d800102f2002c00a400f800a07640038009038e076c0ee8003012608bc0088b89001e01d2008c00503b208bc049800d232610a2007d193001a016c000817905b60052004c00503b20034003800300ea464c004806b002655842a080e08013024c117883729ee128c2b089b8800b001c00180750012001400780112c421cf457980b9246a48a40bc864d03d2008c0e84011800600140048075000e004400280090006001c3c484a28023558409286d8800b0014004800301e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36592 : (runProg 6 (evenMask 217) (s36592,get4 s36592 0) p36592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h52 h74 h76 h84 h86 h88 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7244,(R u1 Z3 1)⟩,⟨(R u88 Z1162 88),Z4588,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2065 104),(R Z5573 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2914 49),Z6334,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R Z7482 u108 108),(R u65 Z237 65)⟩,⟨Z1382,(R (R Z4782 u20 20) u84 84),Z1382,Z1382⟩,⟨(R Z2267 u12 12),(R Z5795 u38 38),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6539,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4140 u78 78),(R Z7692 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5161 u38 38) u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z5996,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6711,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4376 u90 90),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1833,(R (R Z5272 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u52 (R Z2673 u20 20) 52),Z6191,(R u52 (R Z2673 u20 20) 52),(R u52 (R Z2673 u20 20) 52)⟩,⟨Z3452,Z6921,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3703,Z7266,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1241,Z4646,Z1241,Z1241⟩,⟨Z2083,(R Z5678 u38 38),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6428,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z3873,(R Z7592 u108 108),(R (R Z295 u66 66) u78 78)⟩,⟨Z1447,Z4894,Z1447,Z1447⟩,⟨Z2341,Z5823,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,(R Z4184 u78 78),(R Z7723 u108 108),Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5211 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6034,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z6781,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4424,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,(R (R Z5290 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2750,Z6218,Z2750,Z2750⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,Z7331,(R u65 Z116 65)⟩,⟨Z1292,Z4704,Z1292,Z1292⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5723 u38 38),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u106 Z3008 106),Z6456,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z349,Z3963,Z7634,Z349⟩,⟨Z1494,(R Z5094 u78 78),Z1494,Z1494⟩,⟨Z2376,Z5867,Z2376,Z2376⟩,⟨Z3196,Z6608,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4213 u20 20) u84 84),Z7775,(R u79 Z747 79)⟩,⟨(R u106 Z1755 106),(R (R (R Z5230 u20 20) u84 84) u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2549 49),Z6063,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),Z6825,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u86 Z1059 86),Z4482,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1956,(R Z5418 u90 90),Z1956,Z1956⟩,⟨(R u86 Z2794 86),Z6250,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3564,Z7176,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3793,Z7369,(R u76 Z172 76)⟩,⟨Z1345,(R (R Z4759 u38 38) u78 78),Z1345,Z1345⟩,⟨Z2214,Z5763,Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6498,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4028,Z7658,(R u1 Z423 1)⟩,⟨(R Z1524 u22 22),(R Z5138 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5962,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z6668,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4246 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R (R Z5254 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2608 49),Z6095,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,(R Z6851 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z4536,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2001 u40 40),(R Z5538 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,Z7223,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z7249,(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4606 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u104 Z2070 104),(R Z5583 u90 90),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u49 Z2927 49),Z6347,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z3842,Z7572,Z247⟩,⟨Z1392,(R Z4820 u90 90),Z1392,Z1392⟩,⟨Z2303,(R Z5805 u38 38),Z2303,Z2303⟩,⟨(R (R Z3122 u108 108) u116 116),Z6548,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4152 u78 78),Z7699,(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1627 u24 24),(R Z5170 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2517 49),Z6007,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),Z6721,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z4388 u38 38) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1848,(R (R Z5276 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2712 49),Z6196,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3462,Z6961,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,Z7282,(R u1 Z41 1)⟩,⟨Z1254,Z4680,Z1254,Z1254⟩,⟨(R Z2104 u42 42),Z5701,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6436,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7600 u108 108),(R u15 Z308 15)⟩,⟨Z1467,(R (R (R Z5060 u20 20) u78 78) u84 84),Z1467,Z1467⟩,⟨Z2345,Z5827,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6583 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z4194 u20 20) u84 84),Z7729,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5217 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z6806,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1023,Z4446,Z1023,Z1023⟩,⟨Z1911,(R (R Z5301 u20 20) u84 84),Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),Z6227,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3522,Z6991,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7341,(R u65 Z127 65)⟩,⟨Z1299,Z4712,Z1299,Z1299⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5747,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3024 63),(R Z6473 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3994 u90 90),Z7639,(R Z375 u40 40)⟩,⟨Z1499,(R (R Z5105 u78 78) u90 90),Z1499,Z1499⟩,⟨Z2382,Z5871,Z2382,Z2382⟩,⟨Z3203,Z6615,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4217 u20 20) u38 38) u84 84),Z7793,(R u79 Z751 79)⟩,⟨Z1783,(R (R (R Z5234 u20 20) u84 84) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2573 113),Z6068,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z6830,Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4500,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 Z1961 104),Z5484,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u86 Z2798 86),Z6256,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3577,Z7192,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z7424,Z194⟩,⟨Z1357,(R (R Z4769 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z5774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4036,Z7665,Z512⟩,⟨Z1530,(R Z5146 u78 78),Z1530,Z1530⟩,⟨Z2466,Z5968,Z2466,Z2466⟩,⟨Z3226,(R Z6675 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4250 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,(R (R Z5258 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6100,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z6876 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z1122 86),Z4544,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 Z2007 104),(R Z5546 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),Z6306,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3620,Z7229,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7255,(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4616 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u104 Z2074 104),Z5607,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2935,Z6406,Z2935,Z2935⟩⟩,⟨⟨(R Z269 u38 38),Z3849,Z7578,(R Z269 u38 38)⟩,⟨Z1398,Z4855,Z1398,Z1398⟩,⟨Z2318,(R Z5809 u38 38),Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6556,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4160 u78 78),Z7704,(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5184 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2522 49),(R Z6012 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z6752,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z936,(R Z4400 u90 90),Z936,Z936⟩,⟨Z1871,(R (R (R Z5281 u20 20) u38 38) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6202,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z6970,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,Z7288,(R u1 Z89 1)⟩,⟨Z1274,Z4692,Z1274,Z1274⟩,⟨(R u106 Z2110 106),Z5711,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6446,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7611,(R u79 Z328 79)⟩,⟨Z1479,(R (R (R (R Z5064 u20 20) u38 38) u78 78) u84 84),Z1479,Z1479⟩,⟨Z2352,Z5853,Z2352,Z2352⟩,⟨Z3177,Z6588,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4199 u20 20) u84 84) u90 90),Z7739,(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5221 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2541,Z6050,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z6814,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z1045 u22 22),Z4458,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1919,(R (R Z5305 u20 20) u84 84),Z1919,Z1919⟩,⟨Z2781,Z6232,Z2781,Z2781⟩,⟨Z3539,Z6999,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7347,Z139⟩,⟨(R Z1309 u10 10),Z4722,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2191,(R Z5753 u38 38),Z2191,Z2191⟩,⟨(R u63 Z3036 63),Z6486,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4006,Z7644,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1504,(R (R Z5111 u78 78) u90 90),Z1504,Z1504⟩,⟨(R u106 Z2391 106),Z5902,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,Z6627,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4223 u20 20) u84 84),(R Z7833 u108 108),(R u79 Z755 79)⟩,⟨Z1789,(R (R Z5243 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2577 113),Z6079,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3321,Z6837,Z3321,Z3321⟩⟩,⟨⟨(R u86 Z1108 86),Z4512,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 Z1965 104),(R Z5521 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 Z2814 63),(R Z6274 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,(R Z7197 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,Z7432,(R u1 Z211 1)⟩,⟨Z1366,(R (R Z4773 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2247,Z5781,Z2247,Z2247⟩,⟨(R u52 Z3085 52),Z6526,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u15 Z531 15),Z4046,Z7677,(R u15 Z531 15)⟩,⟨Z1553,(R Z5151 u78 78),Z1553,Z1553⟩,⟨(R Z2478 u40 40),Z5980,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6684 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4328,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,(R (R Z5263 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2645 u116 116),Z6175,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩,⟨⟨Z1142,(R Z4556 u38 38),Z1142,Z1142⟩,⟨(R u104 Z2057 104),(R (R Z5553 u38 38) u90 90),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u52 Z2870 52),Z6312,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3637,Z7234,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R Z7260 u108 108),(R u65 Z26 65)⟩,⟨Z1235,Z4636,Z1235,Z1235⟩,⟨(R u104 Z2079 104),Z5653,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3861,Z7586,(R (R Z273 u22 22) u38 38)⟩,⟨Z1427,(R Z4871 u38 38),Z1427,Z1427⟩,⟨Z2330,(R Z5813 u38 38),Z2330,Z2330⟩,⟨(R u63 Z3138 63),Z6566,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4174 u78 78),(R Z7718 u108 108),(R u79 Z659 79)⟩,⟨(R u88 Z1649 88),(R Z5191 u78 78),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2527 113),Z6022,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z6759 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z961,(R Z4408 u90 90),Z961,Z961⟩,⟨(R Z1893 u38 38),(R (R Z5286 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6212,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,Z6976,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,Z7320,(R u1 Z101 1)⟩,⟨(R (R Z1286 u73 73) u90 90),Z4696,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R u106 Z2167 106),(R Z5719 u38 38),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2994 106),Z6451,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3903 u78 78),(R Z7626 u108 108),(R u79 Z341 79)⟩,⟨Z1490,(R (R (R Z5069 u20 20) u78 78) u84 84),Z1490,Z1490⟩,⟨(R (R Z2370 u38 38) u42 42),Z5859,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3185,Z6598,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4209 u20 20) u84 84),Z7758,(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R (R Z5225 u20 20) u84 84) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6058,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨(R u127 Z3294 127),Z6820,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u86 Z1052 86),Z4470,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 Z1951 104),(R (R Z5309 u20 20) u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u86 Z2789 86),Z6244,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3553,Z7026,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3769,Z7352,(R Z163 u12 12)⟩,⟨(R Z1314 u10 10),Z4731,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2198,(R Z5758 u38 38),Z2198,Z2198⟩,⟨(R u127 Z3050 127),Z6494,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4016 u38 38),Z7650,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1512,(R Z5128 u78 78),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5950,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,(R Z6656 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4238 u20 20) u84 84),(R Z7848 u108 108),(R u15 Z761 15)⟩,⟨Z1798,(R (R Z5247 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6084 u108 108),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3326,(R Z6843 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z4522,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z1977,(R Z5532 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6286,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,Z7217,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,Z7452,(R u65 Z226 65)⟩,⟨Z1375,(R (R Z4778 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2263 u42 42),Z5788,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u52 Z3091 52),Z6534,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4123 u20 20) u78 78) u84 84),Z7684,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5156 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2500 104),Z5990,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3244 63),Z6695,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4348,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u52 Z1826 52),(R (R Z5267 u20 20) u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2668 52),Z6186,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3397,Z6911,Z3397,Z3397⟩⟩,⟨⟨(R Z1154 u24 24),Z4576,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2061 104),(R (R Z5558 u38 38) u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2900 88),Z6320,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3644,Z7239,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7246,(R u1 Z4 1)⟩,⟨(R u88 Z1165 88),(R Z4592 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2067 104),(R Z5574 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u49 Z2920 49),Z6336,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7567,(R u65 Z238 65)⟩,⟨Z1388,(R (R Z4783 u20 20) u84 84),Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5802 u38 38),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3119 u116 116),Z6540,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4142 u78 78),Z7693,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1606,(R (R Z5162 u38 38) u78 78),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z5998,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z6712,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z4378 u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u52 Z1834 52),(R (R Z5273 u20 20) u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2700,Z6192,Z2700,Z2700⟩,⟨Z3456,Z6922,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R Z7267 u108 108),(R u1 Z36 1)⟩,⟨Z1242,Z4648,Z1242,Z1242⟩,⟨Z2096,Z5683,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6430 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z3874,Z7595,Z300⟩,⟨Z1452,Z4903,Z1452,Z1452⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6579,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4186 u78 78),(R Z7725 u108 108),Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5212 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6035,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z6782,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4428,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1901,(R (R Z5291 u20 20) u84 84),Z1901,Z1901⟩,⟨Z2753,Z6219,Z2753,Z2753⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,Z7332,(R u65 Z117 65)⟩,⟨Z1293,Z4706,Z1293,Z1293⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5724 u38 38),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R Z3013 u90 90),Z6460,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,(R Z3978 u78 78),Z7635,Z353⟩,⟨Z1495,(R (R Z5102 u78 78) u90 90),Z1495,Z1495⟩,⟨Z2377,Z5868,Z2377,Z2377⟩,⟨Z3197,(R Z6610 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4214 u20 20) u84 84),Z7786,(R u79 Z748 79)⟩,⟨(R Z1761 u66 66),(R (R (R Z5231 u20 20) u84 84) u90 90),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),Z6827,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1063,Z4492,Z1063,Z1063⟩,⟨Z1957,(R Z5425 u90 90),Z1957,Z1957⟩,⟨(R u86 Z2795 86),Z6252,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3566,Z7177,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3794,(R Z7418 u108 108),(R u76 Z176 76)⟩,⟨Z1351,(R Z4764 u78 78),Z1351,Z1351⟩,⟨Z2229,Z5764,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6500,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4030,Z7659,(R u1 Z424 1)⟩,⟨(R Z1525 u22 22),(R (R Z5139 u38 38) u78 78),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5963,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,Z6669,Z3223,Z3223⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4247 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1810,(R (R Z5255 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u49 Z2609 49),Z6096,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3353,Z6854,Z3353,Z3353⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4538,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2002 u40 40),(R Z5541 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6298,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,Z7226,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7251,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4608 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 Z2071 104),Z5587,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2929 49),Z6348,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,Z3843,(R Z7573 u108 108),Z249⟩,⟨Z1393,(R Z4822 u90 90),Z1393,Z1393⟩,⟨Z2304,(R Z5806 u38 38),Z2304,Z2304⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6551 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z618,(R (R Z4154 u38 38) u78 78),(R Z7700 u108 108),Z618⟩,⟨(R Z1628 u24 24),(R Z5171 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),Z6008,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z6722,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z917,(R Z4392 u90 90),Z917,Z917⟩,⟨(R u104 Z1851 104),(R (R (R Z5277 u20 20) u38 38) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2717 49),Z6198,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,Z6962,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z7283 u108 108),(R u1 Z42 1)⟩,⟨Z1256,Z4684,Z1256,Z1256⟩,⟨(R Z2105 u42 42),Z5704,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),Z3880,Z7601,(R u15 Z309 15)⟩,⟨Z1470,(R (R (R Z5061 u20 20) u78 78) u84 84),Z1470,Z1470⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6584 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4195 u20 20) u84 84),Z7733,(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5218 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z6808,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1037,Z4448,Z1037,Z1037⟩,⟨Z1912,(R (R Z5302 u20 20) u84 84),Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),Z6228,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3524,Z6992,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7343,(R u65 Z128 65)⟩,⟨Z1301,Z4714,Z1301,Z1301⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5749,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u63 Z3025 63),(R Z6474 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3996 u90 90),Z7641,(R (R Z377 u24 24) u40 40)⟩,⟨Z1500,(R (R (R Z5106 u38 38) u78 78) u90 90),Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z5872,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3208,Z6616,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4218 u20 20) u38 38) u84 84),Z7807,(R u79 Z752 79)⟩,⟨Z1786,(R (R Z5236 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2574 113),Z6070,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4502,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z1962 104),Z5508,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u86 Z2799 86),Z6260,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3578,Z7193,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3800,Z7425,(R u1 Z195 1)⟩,⟨Z1361,(R (R (R Z4770 u20 20) u84 84) u90 90),Z1361,Z1361⟩,⟨(R Z2238 u108 108),Z5777,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u52 Z3073 52),(R Z6514 u108 108),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,Z7666,(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),(R Z5147 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2467,Z5970,Z2467,Z2467⟩,⟨Z3227,(R Z6676 u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4251 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1814,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6170,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R Z6877 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z1127 86),Z4548,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 Z2009 104),(R Z5547 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,Z6307,Z2855,Z2855⟩,⟨Z3632,Z7230,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,Z7256,(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4620 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u104 Z2076 104),(R Z5623 u38 38),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2940 113),Z6408,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,Z7580,(R (R Z270 u22 22) u38 38)⟩,⟨Z1401,(R Z4859 u38 38),Z1401,Z1401⟩,⟨Z2319,(R Z5810 u38 38),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6562,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4168 u78 78),Z7706,(R u15 Z630 15)⟩,⟨(R u88 Z1643 88),(R Z5185 u78 78),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6753,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z940 u20 20),(R Z4402 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z6204,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z6971,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,Z7289,(R u1 Z90 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4693,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 Z2112 106),Z5713,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),Z6447,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R Z7618 u108 108),(R u79 Z331 79)⟩,⟨Z1480,(R (R (R Z5065 u20 20) u78 78) u84 84),Z1480,Z1480⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨Z3182,Z6594,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4201 u20 20) u84 84),Z7740,(R u15 Z732 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5222 u20 20) u84 84) u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6052,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨(R u127 Z3291 127),Z6817,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z1046 u22 22),Z4460,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1920,(R (R Z5306 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u86 Z2783 86),Z6234,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3540,(R Z7004 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7348 u108 108),Z141⟩,⟨Z1310,Z4724,Z1310,Z1310⟩,⟨Z2192,(R Z5755 u38 38),Z2192,Z2192⟩,⟨(R u63 Z3037 63),Z6488,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4008,Z7646,(R u88 Z391 88)⟩,⟨Z1506,(R (R Z5114 u78 78) u90 90),Z1506,Z1506⟩,⟨(R Z2398 u78 78),Z5914,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3213,Z6628,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4230 u20 20) u84 84),(R Z7836 u108 108),(R u79 Z757 79)⟩,⟨Z1791,(R (R Z5244 u20 20) u84 84),Z1791,Z1791⟩,⟨(R Z2593 u116 116),Z6080,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3322,Z6838,Z3322,Z3322⟩⟩,⟨⟨(R u86 Z1110 86),Z4516,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 Z1966 104),(R Z5522 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2815 63),(R Z6276 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z7198,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3814,Z7440,(R u1 Z213 1)⟩,⟨Z1369,(R (R Z4774 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2248,Z5782,Z2248,Z2248⟩,⟨(R u52 Z3086 52),Z6528,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4048,(R Z7678 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5152 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),Z5984,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3237 63),(R Z6686 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4332,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1820,(R (R Z5264 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u52 Z2652 52),Z6176,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3392,Z6906,Z3392,Z3392⟩⟩,⟨⟨Z1145,Z4560,Z1145,Z1145⟩,⟨(R u104 Z2058 104),(R (R Z5554 u38 38) u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6314,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,Z7236,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,Z7261,(R u65 Z27 65)⟩,⟨Z1236,Z4638,Z1236,Z1236⟩,⟨(R u104 Z2080 104),Z5658,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2952 113),Z6414,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3864,Z7587,(R u86 Z276 86)⟩,⟨(R u76 Z1430 76),(R Z4872 u38 38),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2331,(R Z5814 u38 38),Z2331,Z2331⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4176 u78 78),Z7719,(R u79 Z660 79)⟩,⟨(R u88 Z1650 88),(R Z5192 u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z6760,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z962,(R Z4410 u90 90),Z962,Z962⟩,⟨(R Z1894 u38 38),(R (R Z5287 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6214 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R Z6977 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3742,Z7321,(R u1 Z103 1)⟩,⟨(R Z1287 u73 73),Z4698,(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u106 Z2168 106),(R Z5720 u38 38),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),Z6452,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3907 u20 20) u84 84),Z7629,(R u79 Z343 79)⟩,⟨Z1491,(R (R (R Z5070 u20 20) u78 78) u84 84),Z1491,Z1491⟩,⟨(R Z2371 u42 42),Z5862,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3189,Z6599,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4210 u20 20) u84 84),(R Z7759 u108 108),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2546 49),Z6059,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z6821,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u86 Z1053 86),Z4472,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z1952 104),(R (R Z5310 u20 20) u84 84),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2790,Z6246,Z2790,Z2790⟩,⟨Z3557,(R Z7027 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3771,Z7360,(R Z164 u20 20)⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨Z2199,(R Z5759 u38 38),Z2199,Z2199⟩,⟨(R u127 Z3051 127),Z6495,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4018,Z7651,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1513,(R Z5133 u78 78),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5954,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z6659,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4240 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,(R (R Z5248 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6087,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3327,Z6846,Z3327,Z3327⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4524,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1989,(R (R Z5533 u38 38) u90 90),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6288,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,Z7218,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3826,Z7460,(R u65 Z227 65)⟩,⟨Z1376,(R (R Z4779 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5790 u38 38),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3094,Z6535,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4124 u20 20) u78 78) u84 84),Z7687,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5157 u38 38) u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2503 u108 108),Z5991,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),Z6696,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4356,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1827,(R (R (R Z5268 u20 20) u38 38) u84 84),Z1827,Z1827⟩,⟨(R u52 (R Z2669 u20 20) 52),Z6187,(R u52 (R Z2669 u20 20) 52),(R u52 (R Z2669 u20 20) 52)⟩,⟨Z3399,(R Z6912 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u88 Z1156 88),Z4578,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2062 104),(R Z5560 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6328,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7247,(R u1 Z5 1)⟩,⟨Z1168,(R Z4600 u38 38),Z1168,Z1168⟩,⟨(R u104 Z2068 104),(R Z5576 u90 90),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u49 Z2921 49),Z6342,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7568,(R u65 Z239 65)⟩,⟨Z1389,(R Z4815 u90 90),Z1389,Z1389⟩,⟨Z2295,(R Z5803 u38 38),Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z6545,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4146 u78 78),Z7696,(R u76 (R u74 Z603 74) 76)⟩,⟨Z1618,(R (R Z5163 u38 38) u78 78),Z1618,Z1618⟩,⟨(R u49 Z2515 49),Z5999,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6719,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4380 u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u52 Z1838 52),(R (R Z5274 u20 20) u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u49 Z2706 49),Z6194,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,Z6959,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7278 u108 108),(R u1 Z38 1)⟩,⟨Z1247,Z4676,Z1247,Z1247⟩,⟨Z2099,Z5694,Z2099,Z2099⟩,⟨Z2961,(R Z6432 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),Z3875,Z7596,(R u15 Z302 15)⟩,⟨Z1464,(R (R (R Z5058 u20 20) u78 78) u84 84),Z1464,Z1464⟩,⟨Z2343,Z5825,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6580,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4188 u78 78),(R Z7726 u108 108),(R Z692 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5213 u20 20) u38 38) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6036,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z6783,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4432,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,(R (R Z5299 u20 20) u84 84),Z1905,Z1905⟩,⟨Z2755,Z6220,Z2755,Z2755⟩,⟨Z3517,(R Z6987 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7333,(R u65 Z118 65)⟩,⟨Z1295,Z4708,Z1295,Z1295⟩,⟨(R u106 Z2179 106),Z5739,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨Z354,(R Z3980 u78 78),Z7637,Z354⟩,⟨Z1496,(R (R Z5103 u78 78) u90 90),Z1496,Z1496⟩,⟨(R u106 Z2379 106),Z5869,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3200,(R Z6611 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4215 u20 20) u84 84),(R Z7787 u108 108),(R u79 Z749 79)⟩,⟨Z1765,(R (R (R Z5232 u20 20) u84 84) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6066,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),Z6828,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1075,Z4494,Z1075,Z1075⟩,⟨Z1959,(R Z5427 u90 90),Z1959,Z1959⟩,⟨Z2796,Z6254,Z2796,Z2796⟩,⟨Z3572,Z7190,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3795,Z7422,(R u76 Z185 76)⟩,⟨Z1355,(R Z4765 u78 78),Z1355,Z1355⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6503,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,Z7661,(R u1 Z426 1)⟩,⟨(R Z1526 u22 22),(R Z5142 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5964,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,Z6672,Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4248 u20 20) u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1811,(R (R Z5256 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2610 49),Z6098,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z6855,Z3357,Z3357⟩⟩,⟨⟨(R u86 Z1119 86),Z4540,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2004 104),(R (R Z5542 u38 38) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),Z6300,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,Z7227,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7252 u108 108),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4610 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 Z2072 104),(R Z5589 u38 38),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u49 Z2930 49),Z6402,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,Z3847,Z7574,Z258⟩,⟨Z1394,(R Z4825 u90 90),Z1394,Z1394⟩,⟨Z2312,(R Z5807 u38 38),Z2312,Z2312⟩,⟨Z3124,(R Z6552 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4156 u38 38) u78 78),Z7701,(R u15 Z619 15)⟩,⟨Z1629,(R Z5179 u78 78),Z1629,Z1629⟩,⟨(R u49 Z2520 49),(R Z6010 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3255 127),(R Z6726 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,(R Z4397 u90 90),Z934,Z934⟩,⟨(R u104 Z1857 104),(R (R (R Z5279 u20 20) u38 38) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2719 49),Z6199,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z6966 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R Z7285 u108 108),(R u1 Z45 1)⟩,⟨Z1257,Z4685,Z1257,Z1257⟩,⟨(R Z2107 u42 42),Z5707,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2983,Z6444,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z317 15),Z3881,Z7604,(R u15 Z317 15)⟩,⟨Z1471,(R (R (R Z5062 u20 20) u78 78) u84 84),Z1471,Z1471⟩,⟨Z2348,Z5833,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6586,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4197 u20 20) u84 84) u90 90),Z7735,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6043,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z6809,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z1038,Z4452,Z1038,Z1038⟩,⟨Z1913,(R (R Z5303 u20 20) u84 84),Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),Z6230,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3525,Z6995,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7344,(R u65 Z129 65)⟩,⟨Z1303,Z4716,Z1303,Z1303⟩,⟨(R (R u106 Z2183 106) u108 108),Z5751,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6476 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,Z7642,(R (R Z378 u24 24) u40 40)⟩,⟨Z1501,(R (R Z5109 u78 78) u90 90),Z1501,Z1501⟩,⟨(R u106 Z2386 106),Z5886,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3209,Z6623,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4219 u20 20) u38 38) u84 84),(R Z7808 u108 108),(R u79 Z753 79)⟩,⟨Z1787,(R (R Z5237 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2575 113),Z6071,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R Z6834 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4508,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z1963 104),(R Z5509 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2800,Z6264,Z2800,Z2800⟩,⟨Z3579,Z7194,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3810,Z7428,(R u1 Z200 1)⟩,⟨Z1363,(R (R Z4771 u20 20) u84 84),Z1363,Z1363⟩,⟨(R Z2240 u108 108),Z5778,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u52 Z3079 52),(R Z6516 u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,(R Z7673 u108 108),(R u15 Z525 15)⟩,⟨(R u86 Z1541 86),(R (R Z5148 u38 38) u78 78),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2476 u40 40),Z5978,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3228,(R Z6682 u108 108),Z3228,Z3228⟩⟩,⟨⟨Z811,(R (R Z4252 u20 20) u84 84),Z811,Z811⟩,⟨Z1815,(R (R Z5260 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6172,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6880,Z3375,Z3375⟩⟩,⟨⟨Z1129,Z4550,Z1129,Z1129⟩,⟨(R u104 Z2010 104),(R Z5550 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6310,Z2859,Z2859⟩,⟨Z3633,Z7232,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7257,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4628,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u104 Z2077 104),Z5628,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u113 Z2943 113),Z6410,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3858,(R Z7583 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1407,Z4866,Z1407,Z1407⟩,⟨Z2326,(R Z5811 u38 38),Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z6563,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4170 u78 78),(R Z7707 u108 108),(R u15 Z634 15)⟩,⟨Z1645,(R Z5188 u78 78),Z1645,Z1645⟩,⟨(R u113 Z2525 113),Z6015,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6754,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z941 u20 20),(R Z4404 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1886,(R (R (R Z5283 u20 20) u38 38) u84 84),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6210,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,Z6972,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7292,(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),Z4694,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2115 106),Z5715,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2991 u42 42),Z6448,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7622,(R u79 Z335 79)⟩,⟨Z1481,(R (R (R Z5067 u20 20) u78 78) u84 84),Z1481,Z1481⟩,⟨Z2364,Z5857,Z2364,Z2364⟩,⟨Z3183,Z6595,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4202 u20 20) u84 84),Z7742,(R u15 Z741 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5223 u20 20) u84 84) u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6055,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨(R u127 Z3292 127),Z6818,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z1048 u22 22),Z4464,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1922,(R (R Z5307 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2787,Z6236,Z2787,Z2787⟩,⟨Z3542,Z7007,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z148,Z3765,Z7349,Z148⟩,⟨(R Z1311 u10 10),Z4726,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2193,(R Z5756 u38 38),Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6490,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4012,(R Z7647 u108 108),(R u104 Z392 104)⟩,⟨Z1507,(R Z5126 u78 78),Z1507,Z1507⟩,⟨Z2401,Z5915,Z2401,Z2401⟩,⟨Z3214,(R Z6654 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z758,(R (R Z4232 u20 20) u84 84),(R Z7844 u108 108),Z758⟩,⟨Z1796,(R (R Z5245 u20 20) u84 84),Z1796,Z1796⟩,⟨Z2594,(R Z6082 u108 108),Z2594,Z2594⟩,⟨Z3324,Z6839,Z3324,Z3324⟩⟩,⟨⟨(R u86 Z1111 86),(R Z4518 u38 38),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z1970,(R Z5526 u90 90),Z1970,Z1970⟩,⟨(R u63 Z2824 63),Z6278,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z7215,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,Z7444,(R u65 Z221 65)⟩,⟨Z1370,(R (R (R Z4775 u20 20) u38 38) u84 84),Z1370,Z1370⟩,⟨Z2250,Z5784,Z2250,Z2250⟩,⟨Z3087,Z6531,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4121 u20 20) u78 78) u84 84),(R Z7680 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5153 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2494 104),Z5986,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3238 63),(R Z6687 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4336 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u52 Z1821 52),(R (R Z5265 u20 20) u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2658 52),Z6182,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3393,Z6908,Z3393,Z3393⟩⟩,⟨⟨(R Z1151 u24 24),Z4568,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2059 104),(R (R Z5555 u38 38) u90 90),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u88 Z2889 88),Z6316,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3641,Z7237,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3699,Z7263,(R u65 Z29 65)⟩,⟨Z1238,Z4640,Z1238,Z1238⟩,⟨(R u104 Z2081 104),Z5670,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3866,Z7588,(R u86 Z283 86)⟩,⟨(R u76 Z1439 76),(R Z4875 u38 38),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,(R Z5815 u38 38),Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4178 u78 78),Z7721,(R (R Z669 u73 73) u78 78)⟩,⟨Z1655,(R (R (R Z5208 u20 20) u84 84) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2529 113),Z6027,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z6763,Z3264,Z3264⟩⟩,⟨⟨Z963,(R Z4412 u90 90),Z963,Z963⟩,⟨(R Z1896 u38 38),(R (R Z5288 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6215 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,Z7322,(R u1 Z104 1)⟩,⟨Z1289,Z4700,Z1289,Z1289⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5721 u38 38),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u106 Z3003 106),Z6454,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3918 u90 90),Z7632,(R u79 Z344 79)⟩,⟨Z1492,(R (R (R Z5071 u20 20) u78 78) u84 84),Z1492,Z1492⟩,⟨(R (R Z2373 u38 38) u42 42),Z5864,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3194,Z6600,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4211 u20 20) u84 84),(R Z7762 u108 108),(R u79 Z745 79)⟩,⟨(R u106 Z1749 106),(R (R (R Z5227 u20 20) u84 84) u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2547 49),Z6060,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6823,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u86 Z1057 86),(R Z4478 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z1953 104),(R (R Z5311 u20 20) u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u86 Z2792 86),Z6248,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3559,(R Z7030 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3773,Z7361,(R (R Z165 u12 12) u20 20)⟩,⟨Z1343,(R (R (R Z4751 u20 20) u78 78) u84 84),Z1343,Z1343⟩,⟨Z2203,(R Z5760 u38 38),Z2203,Z2203⟩,⟨(R u127 Z3056 127),Z6496,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4020,Z7652,(R u1 Z420 1)⟩,⟨Z1516,(R Z5136 u78 78),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5955,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z6660,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4242 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1800,Z1800⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6088,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3328,Z6847,Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4532,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z1990,(R Z5536 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6290,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,Z7221,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3827,Z7467,(R u65 Z232 65)⟩,⟨Z1377,(R (R Z4780 u20 20) u84 84),Z1377,Z1377⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5791 u38 38),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3101,Z6536,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4134 u78 78) u90 90),Z7688,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5159 u38 38) u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6699,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4364,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 Z1828 52),(R (R Z5269 u20 20) u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R Z2670 u20 20) 52),Z6188,(R u52 (R Z2670 u20 20) 52),(R u52 (R Z2670 u20 20) 52)⟩,⟨Z3403,Z6913,Z3403,Z3403⟩⟩,⟨⟨(R u88 Z1158 88),Z4580,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2063 104),(R Z5562 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6330 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7248,(R u1 Z6 1)⟩,⟨Z1181,(R Z4604 u38 38),Z1181,Z1181⟩,⟨(R u104 Z2069 104),(R Z5577 u90 90),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u49 Z2926 49),Z6344,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z244,Z3837,Z7569,Z244⟩,⟨Z1390,(R (R Z4817 u38 38) u90 90),Z1390,Z1390⟩,⟨Z2300,(R Z5804 u38 38),Z2300,Z2300⟩,⟨(R (R Z3121 u108 108) u116 116),Z6547,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4148 u78 78),Z7697,(R u76 (R u74 Z605 74) 76)⟩,⟨Z1619,(R (R Z5164 u38 38) u78 78),Z1619,Z1619⟩,⟨(R u49 Z2516 49),Z6000,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3252 127),Z6720,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4384 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1845 104),(R (R Z5275 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2707 49),Z6195,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z6960,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7279,(R u1 Z39 1)⟩,⟨Z1248,Z4678,Z1248,Z1248⟩,⟨Z2102,Z5700,Z2102,Z2102⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z3878,Z7599,(R u15 Z305 15)⟩,⟨Z1465,(R (R (R (R Z5059 u20 20) u78 78) u84 84) u90 90),Z1465,Z1465⟩,⟨Z2344,Z5826,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6582 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4193 u20 20) u84 84),Z7728,(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6784,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z969,(R Z4436 u38 38),Z969,Z969⟩,⟨Z1906,(R (R Z5300 u20 20) u84 84),Z1906,Z1906⟩,⟨Z2764,Z6226,Z2764,Z2764⟩,⟨Z3521,Z6988,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7338 u108 108),(R u65 Z126 65)⟩,⟨Z1297,Z4710,Z1297,Z1297⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5741,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3019 63),Z6472,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z364,(R (R Z3982 u20 20) u84 84),(R Z7638 u108 108),Z364⟩,⟨Z1497,(R (R Z5104 u78 78) u90 90),Z1497,Z1497⟩,⟨(R u106 Z2380 106),Z5870,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R Z6612 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4216 u20 20) u84 84),(R Z7790 u108 108),(R u79 Z750 79)⟩,⟨Z1770,(R (R (R Z5233 u20 20) u84 84) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2572 113),Z6067,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,Z6829,Z3316,Z3316⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4498,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1960,(R Z5473 u38 38),Z1960,Z1960⟩,⟨(R u86 Z2797 86),Z6255,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3575,Z7191,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3797,Z7423,(R (R Z190 u66 66) u84 84)⟩,⟨Z1356,(R Z4767 u78 78),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z5767,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z6504,Z3068,Z3068⟩⟩,⟨⟨(R Z429 u10 10),Z4034,(R Z7662 u108 108),(R Z429 u10 10)⟩,⟨(R u86 Z1528 86),(R Z5144 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3225,(R Z6674 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4249 u20 20) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1812,(R (R Z5257 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z6099,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R Z6874 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z1120 86),Z4542,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z2006 104),(R Z5545 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),Z6304,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,Z7228,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3680,Z7253,(R u1 Z10 1)⟩,⟨(R u88 Z1216 88),(R Z4612 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2073 104),(R Z5599 u38 38),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2932 49),Z6404,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3848,Z7577,(R Z268 u22 22)⟩,⟨Z1395,(R Z4850 u38 38),Z1395,Z1395⟩,⟨Z2313,(R Z5808 u38 38),Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6555,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4158 u78 78),Z7703,(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5181 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2521 49),(R Z6011 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3256 127),Z6751,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R Z4399 u90 90),Z935,Z935⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5280 u20 20) u38 38) u84 84),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2727 113),Z6200,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z6967,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3727,(R Z7286 u108 108),Z88⟩,⟨Z1260,Z4688,Z1260,Z1260⟩,⟨(R Z2108 u42 42),(R Z5708 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),Z6445,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7607 u108 108),(R u15 Z320 15)⟩,⟨Z1478,(R (R (R Z5063 u20 20) u78 78) u84 84),Z1478,Z1478⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨Z3175,Z6587,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4198 u20 20) u84 84) u90 90),(R Z7736 u108 108),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5220 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6044,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z6813 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z1044 u22 22),Z4456,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1918,(R (R Z5304 u20 20) u84 84),Z1918,Z1918⟩,⟨(R (R Z2779 u22 22) u38 38),Z6231,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3536,(R Z6996 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7345,(R u65 Z130 65)⟩,⟨Z1306,Z4720,Z1306,Z1306⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6480,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4002,Z7643,(R u104 Z386 104)⟩,⟨Z1503,(R (R Z5110 u78 78) u90 90),Z1503,Z1503⟩,⟨Z2388,Z5890,Z2388,Z2388⟩,⟨Z3210,Z6624,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4222 u20 20) u84 84),(R Z7811 u108 108),(R u79 Z754 79)⟩,⟨Z1788,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2576 113),Z6072,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,Z6835,Z3320,Z3320⟩⟩,⟨⟨(R u86 Z1107 86),Z4510,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z1964 104),(R Z5510 u90 90),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2806,Z6272,Z2806,Z2806⟩,⟨Z3589,Z7196,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3811,(R Z7429 u108 108),(R u1 Z201 1)⟩,⟨Z1364,(R (R Z4772 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨Z3083,Z6520,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z530 15),Z4044,Z7674,(R u15 Z530 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5149 u78 78),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2477,Z5979,Z2477,Z2477⟩,⟨Z3229,(R Z6683 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4316 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R (R Z5262 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6174,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩,⟨⟨Z1141,Z4552,Z1141,Z1141⟩,⟨Z2029,(R (R Z5551 u38 38) u90 90),Z2029,Z2029⟩,⟨(R u52 Z2860 52),Z6311,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3635,(R Z7233 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7259,(R u65 Z24 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4634,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 Z2078 104),Z5645,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u113 Z2946 113),Z6411,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3860,Z7584,(R (R Z272 u22 22) u38 38)⟩,⟨(R u76 Z1426 76),(R Z4870 u38 38),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2329,(R Z5812 u38 38),Z2329,Z2329⟩,⟨(R u63 Z3137 63),Z6564,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4172 u78 78),Z7711,(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R Z5189 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2526 113),Z6016,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6755,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,(R Z4406 u90 90),Z960,Z960⟩,⟨(R Z1892 u38 38),(R (R (R Z5284 u20 20) u38 38) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6211,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,Z6973,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7297,(R u1 Z92 1)⟩,⟨(R (R Z1285 u73 73) u90 90),Z4695,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R Z2135 u73 73),Z5716,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2992,Z6450,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7623 u108 108),(R u79 Z340 79)⟩,⟨Z1483,(R (R (R Z5068 u20 20) u78 78) u84 84),Z1483,Z1483⟩,⟨(R (R Z2369 u38 38) u42 42),Z5858,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3184,Z6596,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4206 u20 20) u84 84),(R Z7754 u108 108),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5224 u20 20) u84 84) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6056,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨(R u127 Z3293 127),Z6819,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u86 Z1051 86),Z4468,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1923,(R (R Z5308 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u86 Z2788 86),Z6242,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z7008,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z154,Z3767,Z7351,Z154⟩,⟨(R Z1313 u10 10),Z4728,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2197,(R Z5757 u38 38),Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6492,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4014 u38 38),Z7648,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1510,(R Z5127 u78 78),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5934 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,(R Z6655 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4234 u20 20) u84 84),(R Z7845 u108 108),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5246 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z6083 u108 108),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩,⟨⟨(R u86 Z1112 86),(R Z4520 u38 38),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1975,(R Z5531 u90 90),Z1975,Z1975⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3598,Z7216,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3817,Z7445,(R u65 Z225 65)⟩,⟨Z1371,(R (R Z4776 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2259,Z5785,Z2259,Z2259⟩,⟨(R u52 Z3088 52),Z6532,(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4122 u20 20) u78 78) u84 84),(R Z7681 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5155 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2495 104),Z5988,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3240 63),(R Z6688 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4340,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1822,(R (R Z5266 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u52 Z2664 52),Z6184,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3395,Z6909,Z3395,Z3395⟩⟩,⟨⟨(R Z1153 u24 24),Z4572,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2060 104),(R (R Z5556 u38 38) u90 90),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6318,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3642,Z7238,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3701,Z7264,(R u65 Z30 65)⟩,⟨Z1239,Z4644,Z1239,Z1239⟩,⟨(R u104 Z2082 104),Z5671,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2955 113),Z6420,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3868,Z7591,(R u86 Z289 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z4890,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2340,(R Z5816 u38 38),Z2340,Z2340⟩,⟨(R u127 Z3152 127),Z6570,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z679,(R Z4180 u78 78),Z7722,Z679⟩,⟨Z1659,(R (R Z5210 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z6028,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4420 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R (R Z5289 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z6216 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,Z6981,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R Z7327 u108 108),(R u65 Z115 65)⟩,⟨Z1290,Z4701,Z1290,Z1290⟩,⟨(R u106 Z2170 106),(R Z5722 u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3005 106),Z6455,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3939 u38 38),Z7633,(R u79 Z346 79)⟩,⟨Z1493,(R (R (R Z5072 u20 20) u78 78) u84 84),Z1493,Z1493⟩,⟨(R u106 Z2375 106),Z5865,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4212 u20 20) u84 84),Z7768,(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5229 u20 20) u84 84) u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2548 49),Z6062,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),(R Z6824 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u86 Z1058 86),(R Z4480 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z1954 104),(R (R Z5312 u20 20) u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2793,Z6249,Z2793,Z2793⟩,⟨Z3563,Z7033,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3774,Z7368,(R (R Z167 u12 12) u20 20)⟩,⟨Z1344,(R (R Z4754 u78 78) u90 90),Z1344,Z1344⟩,⟨Z2204,Z5762,Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6497,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4026,(R Z7655 u108 108),(R u1 Z421 1)⟩,⟨Z1519,(R Z5137 u78 78),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5956,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z6667,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4245 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R Z5250 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2606 49),Z6094,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3351,Z6848,Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z4534,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z1999 u40 40),(R Z5537 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2841 127),Z6291,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3615,(R Z7222 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3829,Z7478,(R u65 Z233 65)⟩,⟨Z1381,(R (R Z4781 u20 20) u84 84),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5792 u38 38),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3110,Z6538,Z3110,Z3110⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4136 u78 78) u90 90),Z7691,(R u76 (R u74 Z593 74) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5160 u38 38) u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z5994,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6700,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z864,(R Z4374 u90 90),Z864,Z864⟩,⟨(R u52 Z1832 52),(R (R Z5271 u20 20) u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R Z2671 u20 20) 52),Z6190,(R u52 (R Z2671 u20 20) 52),(R u52 (R Z2671 u20 20) 52)⟩,⟨Z3451,Z6916,Z3451,Z3451⟩⟩,⟨⟨(R u88 Z1161 88),Z4584,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2064 104),(R Z5572 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,(R Z6332 u108 108),Z2912,Z2912⟩,⟨Z3649,(R Z7243 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36592 ok36592)
