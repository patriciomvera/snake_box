import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s37644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 846774590507466800) (lf 57349)) (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 127557845958792) (lf 9298276029010826690656) (lf 127557845958792) (lf 127557845958792)) (node (lf 2072813) (lf 1004423676739420234) (lf 2072813) (lf 2072813))) (node (node (lf 5033385995) (lf 3440993) (lf 1098976173398360114) (lf 5033385995)) (node (lf 12550791339) (lf 9150666008041444212760) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668770955282) (lf 1044940126306500620) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147495) (lf 846751500763332616) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1135014318682636312) (lf 8707854098070271393852) (lf 5570224147)) (node (lf 7852236857) (lf 117659421818926) (lf 7852236857) (lf 7852236857)) (node (lf 68725718605853) (lf 1004400584847409194) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 891789697402585100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972861642219094152) (lf 1135030264486920288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 113262583201856) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 105015977410616) (lf 7449927751) (lf 7449927751)) (node (lf 17249018049) (lf 1062930883168305172) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 127550328602672) (lf 4630585349)) (node (lf 2214830097) (lf 9298275985030361579536) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 105012487651336) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1004421478253002834) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206973497100812292) (lf 3342697) (lf 945859281344233528) (lf 1206973497100812292)) (node (lf 129754989936780) (lf 8264979100320919928860) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215151174) (lf 122605479067668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 882780299124572168) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 927848737836482614) (lf 972892974139195472) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 7084387493895012302902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 9002758786880050085908) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 6715317483540607893520) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 9298167925027583557696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621357445551800420) (lf 129755190755384) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211529) (lf 9002812839971183280166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 990899676335603760) (lf 13355786375)) (node (lf 12953329809) (lf 9150368770466037219352) (lf 12953329809) (lf 12953329809)) (node (lf 1062970471896088716) (lf 972882532000006152) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753663541484) (lf 1099000919389798492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 3449251) (lf 115454224498744) (lf 5301985295)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101272279) (lf 1099000914557960212) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 666609716033650700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 13087801408) (lf 10268893319) (lf 10268893319)) (node (lf 67623924949035) (lf 131953610063926) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345474265) (lf 111063492804656) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 1098959680723877908) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 9150593980134220103758) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1099000917242314812) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 8560262118987189125158) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9731907719) (lf 3342673) (lf 129749620490288) (lf 9731907719)) (node (lf 12282355879) (lf 8265006119719660945432) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998018190) (lf 860285394758287372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 666607517010395144) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 3539327) (lf 1099008059235991608) (lf 44533509398541)) (node (lf 102816619585683) (lf 9150404811357684154414) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 105014501179430) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 1098955282677366796) (lf 8255135803) (lf 8255135803))) (node (node (lf 31338296188937) (lf 15033983072) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 105015306289202) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 7231970434992514236436) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 9150422809263519252496) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 136355548954736) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1004413780866187334) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 846770192461004842) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3375413) (lf 990889780730806320) (lf 548869)) (node (lf 1269911) (lf 8855401004873196158992) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 12818571312) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 1062972121162809418) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 3539297) (lf 9002893911361545863218) (lf 11476770955)) (node (lf 15772115115) (lf 7084333436405832597532) (lf 15772115115) (lf 15772115115)) (node (lf 133605361344659) (lf 1098983321835044876) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 1044909887320424456) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 10469269532) (lf 909834882237677636) (lf 10134659219)) (node (lf 1387172460931514418) (lf 136351119769646) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 139103322218715) (lf 1004406082405629994) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 972854491232206860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378259) (lf 6420151563962208682000) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 122608700391480) (lf 15638257863) (lf 15638257863)) (node (lf 9482761497348356702400) (lf 9002983966861419020308) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3440961) (lf 891816085010481200) (lf 1105927)) (node (lf 4362346521) (lf 85772107743256) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 105012487716872) (lf 13624713357) (lf 13624713357)) (node (lf 70926084186217) (lf 1099000918718709842) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940491) (lf 3309933) (lf 1062952873400696888) (lf 9731940491)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748167) (lf 1004410478975811604) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 990866690986868744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10201768082) (lf 1080971125167358006) (lf 1098997064119550032) (lf 10201768082)) (node (lf 4362543159) (lf 8855274924974350483510) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 1062972119015325738) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 765693305882492948) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 140750441922720) (lf 117661569302606) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803303) (lf 882810542942093372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 972868784883171366) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 108857020432432) (lf 13355901063)) (node (lf 352291) (lf 8264961083723387158552) (lf 352291) (lf 352291)) (node (lf 61028331806795) (lf 1044957718224109576) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679251) (lf 1099008066416705644) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3219847) (lf 129749620490296) (lf 13892706443)) (node (lf 62125695688721) (lf 9150566931048665137180) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564384921) (lf 122606686961702) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315284712) (lf 747674507715854348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 13825064995) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8855401025763917086774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 14965932080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 119861129461846) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891)) (node (lf 3522841) (lf 93462246850602) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10268844169) (lf 3359063) (lf 1044953867785797680) (lf 10268844169)) (node (lf 15503646887) (lf 113259898847256) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434513) (lf 1004406080392364044) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 9002677715489687502856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724190736521) (lf 878307490117713936) (lf 7969903270327254335548) (lf 79724190736521)) (node (lf 102266796662930) (lf 8264979110216524578862) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357961242) (lf 1004421475300212774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 846753699786588172) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 16644595832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575901) (lf 119859250413626) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 8265006115321614434320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277897) (lf 9150566962934502342742) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314408036) (lf 1004421477447696454) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326247) (lf 972870983906426922) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 103358120001584) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 8855419019271705673744) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 127558314950719) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 122610042732624) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3260771) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 1548459) (lf 8855220867485170778140) (lf 1548459) (lf 1548459)) (node (lf 1089990970752647314) (lf 860280997248581652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 7305757404690416893960) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 1098986069003206724) (lf 12013723795)) (node (lf 31339772796967) (lf 9150548926545760272430) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1004411579963850794) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1098955282677628940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 7600743184681767469072) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 138551351017536) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 14965932088) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 91263223595046) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 972880879511109680) (lf 4764803079)) (node (lf 6510092321) (lf 9150287705672744402968) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 882810539452432392) (lf 15906611397) (lf 15906611397)) (node (lf 62129722499121) (lf 1044957723592818776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537279629) (lf 3457393) (lf 1044942872669356088) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 9298023790048298139676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798002144061472918) (lf 1004418175557320724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 8117540244724680163336) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1677910035) (lf 13087752250) (lf 1099005860212703312) (lf 1677910035)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555800657) (lf 12818251824) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056887) (lf 81367618945044) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025421) (lf 9150287701274697891856) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 136353267253326) (lf 680003) (lf 680003)) (node (lf 1908967) (lf 972882535489667132) (lf 1908967) (lf 1908967)) (node (lf 3326221) (lf 8560172046994641551398) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 1098987168514752560) (lf 13745036271623)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 860268902083624972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 6936606350433440595976) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 1044953867785797688) (lf 7600842263877932630150)) (node (lf 1369155862660497424) (lf 9150666010240467468316) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 136904298930329) (lf 122606687027238) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410180968664) (lf 76969572433932) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 7896026202252887867526) (lf 1080977173353726030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 9150666024534118629430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 120959097602096) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 909808493555810324) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 8855256889685120040976) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027664488512300269574) (lf 138552827412566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 1004423676336767044) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 93463857463338) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3359067) (lf 1062970465587003440) (lf 1138699)) (node (lf 1908903) (lf 119856968712216) (lf 1908903) (lf 1908903)) (node (lf 1513271053890756624) (lf 1004411577950584844) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13724936103172250681444) (lf 846751500763267080) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79724123619464) (lf 878287699444989976) (lf 1044938474622943292) (lf 79724123619464)) (node (lf 1089973376620322962) (lf 105564793733166) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1044912086343680012) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 981902379597906006) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 138550948364346) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 990896933328093234) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 8707709960891962720276) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 113259361976336) (lf 270359) (lf 270359)) (node (lf 15638143173) (lf 9150666042126304673878) (lf 15638143173) (lf 15638143173)) (node (lf 1639378441600868452) (lf 1062958376529264710) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 882798990822244394) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 5369167920) (lf 1597587)) (node (lf 1826959) (lf 9150593946049359642640) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 860278797419986952) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 129755190755408) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3211625) (lf 882808885621522488) (lf 1155085)) (node (lf 1548429) (lf 100066027552796) (lf 1548429) (lf 1548429)) (node (lf 48934106587159) (lf 860285395295158292) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 7969840191345168711688) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 13087653934) (lf 1044943972181082182) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 9298167915131978907694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353181) (lf 122606955659306) (lf 16980353181) (lf 16980353181)) (node (lf 141304224522429) (lf 747678905762365460) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85232590957988797898440714) (lf 8855121781696298680336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222010417) (lf 8265123235300205346880) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 122610042732600) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 91264834207782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 1098981670956531760) (lf 4765048839)) (node (lf 15100813469) (lf 95667712540696) (lf 15100813469) (lf 15100813469)) (node (lf 129757137682628) (lf 1004413776705437704) (lf 129757137682628) (lf 129757137682628)) (node (lf 111225898279995991730552880) (lf 1099000919121363032) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3154255887) (lf 3277173) (lf 972886377069330488) (lf 3154255887)) (node (lf 131403384938639) (lf 8855364982673246896156) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348761) (lf 1044957719029415956) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 6124985642184786214924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659591) (lf 1116999922454822970) (lf 9003074076237361938520) (lf 5838659591)) (node (lf 8120639513) (lf 113261912113206) (lf 8120639513) (lf 8120639513)) (node (lf 106389051217826615441096736) (lf 107764957872176) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007711) (lf 972858889278455828) (lf 1007711) (lf 1007711))) (node (node (lf 51129505521677) (lf 7084333429808762830864) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 8265123242996786741326) (lf 1728707) (lf 1728707)) (node (lf 2040041) (lf 1044957721713770556) (lf 2040041) (lf 2040041)) (node (lf 3490067) (lf 972868784883367974) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1188959098322862084) (lf 3539279) (lf 115454224498736) (lf 1188959098322862084)) (node (lf 10847144912193109418018) (lf 9297996766251510611992) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813078204559) (lf 860280996711710732) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 9002641686692668473352) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 3383707) (lf 1062970465587003448) (lf 26939175854089)) (node (lf 3959873587) (lf 7084369475098456277038) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 972854491231944716) (lf 8389615675) (lf 8389615675))) (node (node (lf 48930482233365) (lf 14630469667) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227823600260169882) (lf 8043645209526441345082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 129755190755376) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 990873288056438804) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 102264245534736) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503843527) (lf 138553095848026) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 1062972120760156228) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 1062942977795948586) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 846774590507515954) (lf 5033271307)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1004418175020449804) (lf 63227757748243) (lf 63227757748243)) (node (lf 16645005554) (lf 1044909887320358920) (lf 16645005554) (lf 16645005554))) (node (node (lf 1204243) (lf 13087473688) (lf 8560262131081817030716) (lf 1204243)) (node (lf 4094058517) (lf 9150449847353957941294) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 7969840193544191967244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119307280490633) (lf 1008926176385433690) (lf 119307280490633) (lf 119307280490633)) (node (lf 139100906021021) (lf 9150593969139103825978) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1062972119552196658) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 9002902902068126203924) (lf 17249050849) (lf 17249050849))) (node (node (lf 188431) (lf 9298086833846011674640) (lf 188431) (lf 188431)) (node (lf 127557845958852) (lf 9298239996915272777818) (lf 127557845958852) (lf 127557845958852)) (node (lf 1941739) (lf 122609103142986) (lf 1941739) (lf 1941739)) (node (lf 3440943) (lf 1062942977796210730) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 882803388063301680) (lf 90117)) (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 127557845942408) (lf 9298276037806919712880) (lf 127557845942408) (lf 127557845942408)) (node (lf 1957999) (lf 1044946177043005514) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3473761) (lf 846774591849726002) (lf 5033517067)) (node (lf 11745452171) (lf 9298239960631389061144) (lf 11745452171) (lf 11745452171)) (node (lf 133605361377491) (lf 1044957718492545036) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 74772159856648) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 878301993364799516) (lf 8707908141265799938108) (lf 5570256915)) (node (lf 7852204053) (lf 119858445107246) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057693) (lf 105014769418282) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 8560181039900245147660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490711134344) (lf 1117024662070427760) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1135012671898730652) (lf 8265069192104676802624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798631) (lf 103360468844600) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 1098959680724140052) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129749620293680) (lf 1409392645)) (node (lf 4362346525) (lf 6420169582758764707864) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 122604673695752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385))) (node (node (lf 1206980094371930122) (lf 3178861) (lf 972880879511109688) (lf 1206980094371930122)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 860290892853379092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 9002902895471056437256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657363) (lf 13087719478) (lf 990910671452045392) (lf 86321931657363)) (node (lf 1107989974220161174) (lf 102266795671606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 765693303735009300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 6862891436130552741904) (lf 12550627475) (lf 12550627475)) (node (lf 106115624304800) (lf 9150666030031676768320) (lf 106115624304800) (lf 106115624304800)) (node (lf 1621361843598311524) (lf 129757338239032) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227913) (lf 846767993437749286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 1044942872669356080) (lf 11208351879)) (node (lf 15100813457) (lf 9297942723055982067736) (lf 15100813457) (lf 15100813457)) (node (lf 129757137633420) (lf 1004421473286946824) (lf 129757137633420) (lf 129757137633420)) (node (lf 140753663541480) (lf 1062977068226936936) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 3506553) (lf 118753162035256) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930391) (lf 860280998456541222) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283609) (lf 8559955859918876213260) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282175639) (lf 1008911876090232867) (lf 12282175639) (lf 12282175639)) (node (lf 67623924883483) (lf 136351656640566) (lf 67623924883483) (lf 67623924883483)) (node (lf 1153045214564942040) (lf 122609103093808) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105583) (lf 801722101290909716) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 8855220860888101011472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 9298167932724164952142) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 891820491177246788) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 9002983976757023670310) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268778631) (lf 3162451) (lf 134148203872304) (lf 10268778631)) (node (lf 11745419399) (lf 8855301930079440338968) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 1004400582834143244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 8117233999950018412552) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398537) (lf 878297594512916496) (lf 882808886426894396) (lf 44533509398537)) (node (lf 133603213631667) (lf 9297978763947629002798) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 122606687223846) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 801717703244398604) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846089) (lf 16107044899) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094124061) (lf 113262180548666) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 122607492333618) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 7305757411287486660628) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 7600923328666862616592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 108864469598278) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211559) (lf 882798990016839722) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3391797) (lf 1044932977064558640) (lf 90119)) (node (lf 1269903) (lf 9150548910053085855760) (lf 1269903) (lf 1269903)) (node (lf 58829979607051) (lf 122608834625599) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960495) (lf 1099000918181838922) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 3162467) (lf 9002920932959310135346) (lf 13624254603)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970954113218) (lf 1099000914021089292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798679) (lf 1062924286098341896) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 10469531676) (lf 972885277557784644) (lf 10403094675)) (node (lf 11363716799950966112276) (lf 138550143057966) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709890977949) (lf 882810541734133802) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 990868890010124300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 6715299469142098378768) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 123158187999296) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 108864469516344) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 8707908119275567382548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 909830483788398640) (lf 1006706695)) (node (lf 6509830169) (lf 7895909108658213191704) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 122604673761288) (lf 15906611403) (lf 15906611403)) (node (lf 62129722695761) (lf 990910678095855704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3342701) (lf 1098981670956531768) (lf 10537246859)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 1004411578487455764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 1044909887320621064) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10470203538) (lf 1116999922186387510) (lf 1044956066809086032) (lf 10470203538)) (node (lf 3825655833) (lf 9150422830154240180278) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 1099000916034355242) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 7969759133148945661972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 8043483056850111528976) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 119860592590926) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1004410481660166204) (lf 16175145191) (lf 16175145191)) (node (lf 3195149) (lf 1098969576328593446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 945864778902454320) (lf 13356032135)) (node (lf 417827) (lf 8855256894083166552088) (lf 417827) (lf 417827)) (node (lf 61028331806791) (lf 1062954524547579912) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 5460866824533992112136) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3375485) (lf 134148203872312) (lf 11745222791)) (node (lf 62126769446929) (lf 8855446047466539712540) (lf 62126769446929) (lf 62126769446929)) (node (lf 136903762043033) (lf 860285396503117862) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315284696) (lf 747674509326467084) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8855446061760190873654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564909216) (lf 122609640030256) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 846758097833099284) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 7600878292670588829712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834057990151) (lf 123159664394326) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 122608700489796) (lf 7181262891) (lf 7181262891)) (node (lf 3244315) (lf 846770192460939306) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10268844169) (lf 3424599) (lf 1062968266563715120) (lf 10268844169)) (node (lf 15503515783) (lf 8265069170114444247064) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192721) (lf 882810539720867852) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131123) (lf 6936723444023752441864) (lf 8121131123) (lf 8121131123))) (node (node (lf 88520417976457) (lf 9664225296) (lf 945859281344397372) (lf 88520417976457)) (node (lf 133053390700723) (lf 8855274920576303972398) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357895706) (lf 990896932522786854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 882782497342423052) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252196339615170568) (lf 16912449571) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140541) (lf 123157785346106) (lf 8389140541) (lf 8389140541)) (node (lf 133056612319426) (lf 1004410480989077554) (lf 133056612319426) (lf 133056612319426)) (node (lf 8658034785) (lf 7969840197942238478356) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 8855301925681393827856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638143175) (lf 8855446079352376918102) (lf 15638143175) (lf 15638143175)) (node (lf 1639371844329750628) (lf 1004423676470984774) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162411) (lf 1098971775351849002) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 107756703383600) (lf 1138823)) (node (lf 1564823) (lf 9150566924451595370512) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 860264503768612872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 122610311200848) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3309923) (lf 8707908135768241799218) (lf 13624369291)) (node (lf 1400973) (lf 9150368772665060474908) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 1004396185324437524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 7453331357280361742344) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 8707908145663846449220) (lf 12013756563)) (node (lf 31339772698647) (lf 8265123225404600696878) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 909832139498405930) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245757) (lf 8707908114877520871436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107127827) (lf 83572547584016) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 8265105220901695832128) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122609640030264) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 846767993437683750) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 990895278289027120) (lf 4764852231)) (node (lf 10805813401) (lf 6715398552731947221016) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 891817738707189768) (lf 14832672909) (lf 14832672909)) (node (lf 62129454063665) (lf 1062968272133914712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187981) (lf 3482023) (lf 1062957271447273528) (lf 1187981)) (node (lf 91277957943849737030778894) (lf 113260167282716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 972882532805312532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 8560262102494514708488) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 963877535123947578) (lf 1099008059235991632) (lf 3691192343)) (node (lf 66524279136281) (lf 8855301946572114755638) (lf 66524279136281) (lf 66524279136281)) (node (lf 70925010313297) (lf 14965735472) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056863) (lf 846758097833033748) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069837) (lf 9297861653864642740240) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (node (lf 16712081641) (lf 990896933999181884) (lf 16712081641) (lf 16712081641)) (node (lf 3457297) (lf 891803991053746214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 111056043720752) (lf 13745036271621)) (node (lf 56628003266567) (lf 8264979098121896673304) (lf 56628003266567) (lf 56628003266567)) (node (lf 100949364644900102929432590) (lf 1004384090159480844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 630578719991365640) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3506557) (lf 1062968266563715128) (lf 9346855575561)) (node (lf 11216124835161333678096) (lf 9298239962830412316700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711884953) (lf 860290894061338662) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 846753699786522636) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1117005970372755534) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 9298239977124063477814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 122610311200816) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 81369229623316) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 9150404794865009737744) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 123159932829786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 1044942878508122180) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 972870983906361386) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1062977062656868400) (lf 1006739467)) (node (lf 15637733513) (lf 123155503644696) (lf 15637733513) (lf 15637733513)) (node (lf 1728595) (lf 909832137485139980) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 74772159791112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 878301993096364056) (lf 1062952873400860732) (lf 87970662170764)) (node (lf 4094107699) (lf 7896071250339426730030) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 1062926485121597452) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307280507029) (lf 1008923977362178134) (lf 119307280507029) (lf 119307280507029)) (node (lf 139101174472891) (lf 8855401027962940342330) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 1044940128856637490) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 9002857866071852417044) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 14564237449) (lf 9298239994716249522262) (lf 14564237449) (lf 14564237449)) (node (lf 16175177963) (lf 1062972120894373958) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 9002920928561263624234) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 106662426919046) (lf 3391803) (lf 115454224302128) (lf 106662426919046)) (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 1004393985495842824) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 129757338239056) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3228009) (lf 891816085010481208) (lf 15944059559947)) (node (lf 1941693) (lf 8855256896282189807644) (lf 1941693) (lf 1941693)) (node (lf 65426781003847) (lf 1004400583371014164) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 8117414143935113560072) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 1008913530592428078) (lf 1062958370958999622) (lf 1677893651)) (node (lf 93696104730989123407855638) (lf 9150666020136072118318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 1004418177033715754) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 6936723450620822208532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 9150269686876188377104) (lf 10537361555) (lf 10537361555)) (node (lf 96716463925156082222497824) (lf 8855419045659984740416) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642343) (lf 122610311200824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 1044926379994775590) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 891820483057057840) (lf 9597689991)) (node (lf 10805780625) (lf 7895990173451506008088) (lf 10805780625) (lf 10805780625)) (node (lf 120959836651660) (lf 105012487913480) (lf 120959836651660) (lf 120959836651660)) (node (lf 1153054011731837160) (lf 1044957723861254236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301739535) (lf 3252619) (lf 990900775847247928) (lf 5301739535)) (node (lf 855780147877691534) (lf 117658213859356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882073) (lf 1062954525352886292) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955257345633878072) (lf 666609713886167052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 8707908158857985982556) (lf 5838921751)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537184) (lf 122608700391472) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974943) (lf 990873288056373268) (lf 974943) (lf 974943))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8855419053356566134862) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1062954528037240892) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 1044926379995037734) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496369373188) (lf 3211601) (lf 118753162035248) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 7600923333064909127704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 1004396184787566604) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 666607514862911496) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 3408255) (lf 1098999263142838328) (lf 18143082815497)) (node (lf 3691405331) (lf 100067235512366) (lf 3691405331) (lf 3691405331)) (node (lf 67626206978131) (lf 1004411579695415334) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 990868890009862156) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 14631329882) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1548349) (lf 1548349)) (node (lf 876579) (lf 129757338239024) (lf 876579) (lf 876579)) (node (lf 1827007) (lf 1044916484390191124) (lf 1827007) (lf 1827007))) (node (node (lf 103914386137229) (lf 8043618164838932889616) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893165191) (lf 131956428636256) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 1098971775351783466) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885804043) (lf 3318163) (lf 97861904039986) (lf 2885804043)) (node (lf 58827831894059) (lf 8855446045267516456984) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026183699) (lf 972882532268441612) (lf 63228026183699) (lf 63228026183699)) (node (lf 16913441010) (lf 1062924286098276360) (lf 16913441010) (lf 16913441010))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 8707836083671761879100) (lf 1543675923)) (node (lf 7852236851) (lf 9298023799943902789678) (lf 7852236851) (lf 7852236851)) (node (lf 1810525) (lf 105014769352746) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 8117414146134136815628) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 720660063086346376) (lf 1135026965952036954) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559197) (lf 9298167921729048674362) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1098976173398417458) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 972858889278717972) (lf 17249050817) (lf 17249050817))) (node (node (lf 778263) (lf 117657408552976) (lf 778263) (lf 778263)) (node (lf 118760544960648) (lf 9298276025712291807322) (lf 118760544960648) (lf 118760544960648)) (node (lf 16980517101) (lf 1004418179181199434) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 1098971775352045610) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 97861903990832) (lf 155653)) (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 122605479125012) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1044957722653294666) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3490145) (lf 9002857882564526833714) (lf 9597722763)) (node (lf 15772016811) (lf 9298275989428408090648) (lf 15772016811) (lf 15772016811)) (node (lf 120410953375891) (lf 1062954524816015372) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 972852292208754696) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 878304192388087836) (lf 9003056046445689634876) (lf 5570453523)) (node (lf 7852236821) (lf 123156980039726) (lf 7852236821) (lf 7852236821)) (node (lf 1567320846489067548) (lf 122606955462698) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68726792364093) (lf 9002902897670079692812) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972865490711117960) (lf 1135043458626453624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 122608163455032) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 8560262109091584475156) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 134148203675696) (lf 4630618117)) (node (lf 6509830173) (lf 6862891440528599253016) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 860285394489851912) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946281) (lf 1044957723190165586) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 990895278289027128) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 9150422815860589019164) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215151126) (lf 1004406080929234964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 9002920909869565952008) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85772108734610) (lf 963877534855512118) (lf 1044953867785797712) (lf 85772108734610)) (node (lf 1107989974220062870) (lf 8043618185729653817398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 765693304271880212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922748) (lf 9298239982621621616704) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621361844068098150) (lf 134153237332024) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293449) (lf 882796790993584166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 1062957271447273520) (lf 13355835527)) (node (lf 15101075617) (lf 7084369463003828371480) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1004423672310235144) (lf 1695823) (lf 1695823)) (node (lf 140753663525096) (lf 1062977070374420584) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892722831) (lf 3539321) (lf 120952453726264) (lf 13892722831)) (node (lf 35737416622097) (lf 138548935098396) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709622509721) (lf 1004396186532397094) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238745) (lf 9002677717688710758412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429659287) (lf 1008911876090257472) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 138550679928886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764448) (lf 5369225264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105567) (lf 6936777493816350752788) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 9150368766067990708240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 9150666037728258162766) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 1004411581708681284) (lf 7449960523) (lf 7449960523)) (node (lf 3424537) (lf 8707908129171172032550) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268778631) (lf 3227987) (lf 1062964968028782640) (lf 10268778631)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 105012756152332) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072140) (lf 864770297587589136) (lf 7969885255928744820796) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 7084387489496965791790) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694811) (lf 1004418176765280294) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 801717704855011340) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 16107724912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 860290894866645042) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 7453331363877431509012) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 105562780467216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564253893) (lf 138555109113976) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930661) (lf 122608834707526) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227943) (lf 909820588183715882) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 1062947375842476080) (lf 155655)) (node (lf 1564827) (lf 9298122862643030704144) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 122609103093823) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 122609640030288) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3195235) (lf 972875381953134642) (lf 11476787339)) (node (lf 102816082649227) (lf 8043564128240474112028) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 860278798225293332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 1098953083654176776) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 13087506460) (lf 1044942872669454404) (lf 12013707411)) (node (lf 1387172460931514388) (lf 8265105211006091182126) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16980353243) (lf 1004410480452206634) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1044912086343876620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 6862873421732043227152) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 131954281152576) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 122608834625592) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 9003056024455457079316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 103359462211632) (lf 1543577607)) (node (lf 4362346513) (lf 8264843990133075312664) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 846751500964691976) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695729) (lf 1004423677678944344) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246859) (lf 3285391) (lf 107757508788280) (lf 10537246859)) (node (lf 61026049810471) (lf 8855301932278463594524) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 1004413777510744084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621024313) (lf 1062924286098538504) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10470228117) (lf 1135014320695902262) (lf 1062970465587003472) (lf 10470228117)) (node (lf 8120639543) (lf 7600923349557583544374) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 9002776801278559600660) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 1004413780195098684) (lf 16712016103) (lf 16712016103)) (node (lf 3244301) (lf 7969840207837843128358) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 1044943972181000240) (lf 7305658333200028598407)) (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1062972116733624328) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896947) (lf 630578717843881992) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3391869) (lf 990907372917112888) (lf 13892706439)) (node (lf 1369129474381430800) (lf 9150593952646429409308) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950553) (lf 1004400584578973734) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521933528) (lf 8560036924712169029644) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 9150593966940080570422) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 118760074313776) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 882786895388934164) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 131955757547606) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 882798990016774186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187977) (lf 3490135) (lf 1098997064119550000) (lf 1187977)) (node (lf 1035927981531652230) (lf 8855364980474223640600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513271053890756686) (lf 1004410478438940684) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 6936741458422261956616) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 13087408144) (lf 972880879511273532) (lf 720655664502898824)) (node (lf 133053122240658) (lf 9150422825756193669166) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 76971183112204) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 131953878499386) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8117414150532183326740) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615890572) (lf 9150449830861283524624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14564253833) (lf 9150593984532266614870) (lf 14564253833) (lf 14564253833)) (node (lf 1639378441600868458) (lf 1044943978019749958) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195179) (lf 846770193803214890) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 108856349229104) (lf 1204359)) (node (lf 1826967) (lf 9298140877041540218896) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 1004379691844468744) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 127556167467088) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3342691) (lf 9003056040948131495986) (lf 13624500363)) (node (lf 1941675) (lf 9297942725255005323292) (lf 1941675) (lf 1941675)) (node (lf 1761367) (lf 105013292957716) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 846751502105542664) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 14161436819)) (node (lf 65424767508519) (lf 8855446057362144362542) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 1004413778987139114) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 9003056020057410568204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 7895891089861657165840) (lf 6107127819) (lf 6107127819)) (node (lf 1564847) (lf 8855401031261475225664) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 118753161895992) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 882796790993518630) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 1044938474622779440) (lf 2617434119)) (node (lf 10805813393) (lf 6862972505321892069400) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 1004411577682149384) (lf 15906414733) (lf 15906414733)) (node (lf 111225898279995991999184976) (lf 1062972122102333528) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286285) (lf 3506545) (lf 1098986069003108408) (lf 1286285)) (node (lf 96218744414351) (lf 7896134290838605381660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 1004421474092253204) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 8707836055084459556872) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838675991) (lf 981891933633462330) (lf 8707908156658962727000) (lf 5838675991)) (node (lf 4362543129) (lf 9150449851752004452406) (lf 4362543129) (lf 4362543129)) (node (lf 53332555735073) (lf 105015977410608) (lf 53332555735073) (lf 53332555735073)) (node (lf 1007735) (lf 882786895388868628) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 6715398548333900709904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 1004423675799896124) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 7969885243834116915238) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 1044946171204288560) (lf 9739988966106397196292)) (node (lf 56628540137479) (lf 8855274908481676066840) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644899552838074382) (lf 860278797688422412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 7969624018563054534664) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 3539325) (lf 1098997064119550008) (lf 26939175854093)) (node (lf 1369155863667154960) (lf 9298275991627431346204) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1117015867454570648) (lf 1004406082137194534) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615731) (lf 882782497342357516) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 1135020368882270286) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 9298276005921082507318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 127556167467056) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 945837291111645204) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 9297978747454954586128) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 131956025983066) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 1044957722250641476) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 990885382684278826) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3490139) (lf 1099005860212703280) (lf 1812045835)) (node (lf 1908873) (lf 131951596797976) (lf 1908873) (lf 1908873)) (node (lf 63228026216531) (lf 105012756348940) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 972852292208689160) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 87970662170760) (lf 878304192119652376) (lf 1098981670956695612) (lf 87970662170760)) (node (lf 3825623061) (lf 8265006131814288850990) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1098955282677432332) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 1117010368419266646) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 1044957721042681906) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 882786896194338836) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 8855364976076177129488) (lf 221199) (lf 221199)) (node (lf 15637979273) (lf 8855446081551400173658) (lf 15637979273) (lf 15637979273)) (node (lf 16175177963) (lf 1099000917913403462) (lf 16175177963) (lf 16175177963)) (node (lf 3359023) (lf 972870983906623530) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 872488965) (lf 3440955) (lf 118753161838640) (lf 872488965)) (node (lf 1318945) (lf 9150666003643397701648) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 860280996443275272) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 134155384815696) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 3260777) (lf 909830483788398648) (lf 15944059559941)) (node (lf 1941645) (lf 9150404801462079504412) (lf 1941645) (lf 1941645)) (node (lf 47834326425623) (lf 81368088772628) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 8707709954294892953608) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 1080971124630487086) (lf 8560262136579375169606) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 9298239972726016966702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 972882534281707562) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 747678907372978196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 9297843639466133225488) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 8855446067257749012544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 127556167467064) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 1062940778772693030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 909834881834975280) (lf 10134560903)) (node (lf 12953329817) (lf 8264925054926368129048) (lf 12953329817) (lf 12953329817)) (node (lf 129755929673868) (lf 122604673957896) (lf 129755929673868) (lf 129755929673868)) (node (lf 1153054011731837160) (lf 1062972122370768988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723147) (lf 3375481) (lf 1098987168514752568) (lf 5301723147)) (node (lf 1071961176664260774) (lf 119857237147676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769369) (lf 1062972117538930708) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554793) (lf 666609714423037964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84023517546404981246148614) (lf 12885426211) (lf 9003074085033454960744) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 108864469516336) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 1044916484390125588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 7895990169053459496976) (lf 51129237020685) (lf 51129237020685)) (node (lf 178127595151426) (lf 9298140911126400680014) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449976939) (lf 1062972120223285308) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 1062940778772955174) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188963496839159814) (lf 3244369) (lf 120952453726256) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 105012756086796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 666607515399782408) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 3441023) (lf 1062977062656868408) (lf 26939175837705)) (node (lf 3959840787) (lf 8264961095818015064110) (lf 3959840787) (lf 3959840787)) (node (lf 51133398278171) (lf 909832139229970470) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 1044912086343614476) (lf 8255266907) (lf 8255266907))) (node (node (lf 48929945329673) (lf 15033172003) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575931) (lf 8855301948771138011194) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 134153237332016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1062930883168108564) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 8264979093723850162192) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 136354475212896) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 801734197529428010) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3375457) (lf 972875381952938034) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 9150593950447406153752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078690807826) (lf 1004421473555382284) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16913465589) (lf 1098953083654111240) (lf 16913465589) (lf 16913465589))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 9002983988851651575868) (lf 3422724115)) (node (lf 7852154901) (lf 113261375242286) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057755) (lf 122606955397162) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492573) (lf 9002857861673805905932) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7969714099905612644488) (lf 1080987068958376032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123837) (lf 9150666026733141884986) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 1098976173398679602) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 990873288056635412) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556637982856) (lf 9150666047623862812768) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980517101) (lf 972888583004946506) (lf 16980517101) (lf 16980517101)) (node (lf 3522863) (lf 9002983978956046925866) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 972875381952888880) (lf 286725)) (node (lf 1826977) (lf 8265105194513416765456) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 122606687084582) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 1062960575552520266) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3514795) (lf 882803388868755506) (lf 10403029131)) (node (lf 12550758539) (lf 6862972507520915324956) (lf 12550758539) (lf 12550758539)) (node (lf 133605092909203) (lf 1062972117002059788) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896983) (lf 990866690986672136) (lf 7986896983) (lf 7986896983))) (node (node (lf 82814444134824463330082835) (lf 927848736091652124) (lf 891820483728162884) (lf 82814444134824463330082835)) (node (lf 1387141674337452052) (lf 131953073193006) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 15101305051) (lf 860290894329774122) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 9002920912068589207564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 107764957872184) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 8707836061681529323540) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 882808885621522480) (lf 4630683653)) (node (lf 2214797329) (lf 7084252369413516525592) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 1004400582565707784) (lf 15906463941) (lf 15906463941)) (node (lf 62129856946257) (lf 1062972121699680338) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1206980094371930116) (lf 3244397) (lf 1044938474622779448) (lf 1206980094371930116)) (node (lf 26941189316623) (lf 9297996768450533867548) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 882810540257738772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 972852292208951304) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85772108734610) (lf 1008913531129298998) (lf 1062968266563715152) (lf 85772108734610)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1062954526829281322) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 6936741465019331723284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 7600761199080276983824) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 9298276011418640646208) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361844068098148) (lf 134155384815672) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326217) (lf 91264834273318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 1098986069003108400) (lf 11208417415)) (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1044940126038065160) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1099005867393450088) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3187075) (lf 127550328799288) (lf 11745222795)) (node (lf 62126769446959) (lf 8855419025868775440412) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711885015) (lf 105014500917286) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 747674507178983436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8265105215404137693238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 12818448432) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105535) (lf 801722102901522452) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 9297942718657935556624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 909834889686761540) (lf 7449960491) (lf 7449960491)) (node (lf 3490073) (lf 9003074048749571244070) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3277139) (lf 1098993765584617520) (lf 1122439)) (node (lf 12282290311) (lf 9298023787849274884120) (lf 12282290311) (lf 12282290311)) (node (lf 53331750412305) (lf 122604942196748) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 864770297789153296) (lf 909830484191166524) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 102266258800686) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 972882534013272102) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 9002812825677532119052) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054144109948558278664) (lf 16643981347) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1004406082942500914) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 846758099175309332) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 7896071233846752313360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15637995717) (lf 8265123247394833252438) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 1004418178912763974) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 93463857528874) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 1098976173398310960) (lf 155659)) (node (lf 1826971) (lf 8265123208911926280208) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 14965932095) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 118760074313808) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3228003) (lf 1098976173398556722) (lf 13624270987)) (node (lf 1053944579064422538) (lf 8264925057125391384604) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089988771729391762) (lf 1004393986301149204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 7231970428395444469768) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 1062957271447371844) (lf 14161191059)) (node (lf 1499191) (lf 8855401021365870575662) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 891817740988891178) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 1062926485121794060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 7084234350616960499728) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 136352327729216) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 122609103093816) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 9003074038853966594068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 945859281344233520) (lf 2617319431)) (node (lf 6509830161) (lf 8855139800492854706200) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 1004406080123928584) (lf 15906463885) (lf 15906463885)) (node (lf 70926084186193) (lf 1044953873624399960) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155211) (lf 3375473) (lf 972885277557686328) (lf 1155211)) (node (lf 91277957943850287122169870) (lf 9150449837458353291292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 122605479264276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 1098953083654373384) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1062977062656868432) (lf 1237015)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 122607492284464) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 801722100888240148) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 122608163618876) (lf 16712016103) (lf 16712016103)) (node (lf 3293453) (lf 882796791798988838) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1062958370958917680) (lf 1122313)) (node (lf 30239724199943) (lf 7084387477402337886232) (lf 30239724199943) (lf 30239724199943)) (node (lf 100948774286038799349235726) (lf 1099000913752653832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255332435) (lf 630578718380752904) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 3416479) (lf 990910671452045368) (lf 13892968591)) (node (lf 1369155863667154990) (lf 9298167905236374257692) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15101272217) (lf 105014500982822) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315186392) (lf 765688907835981836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 9298167919530025418806) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 122610042732592) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 891794094777892884) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 8264961079325340647440) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 136353804124246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 1004421477313478724) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 909820588183650346) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1253513) (lf 3178841) (lf 1044956066809086000) (lf 1253513)) (node (lf 1368201) (lf 117657945423896) (lf 1368201) (lf 1368201)) (node (lf 1513271052884099088) (lf 891817738975625228) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131109) (lf 74770549178376) (lf 8121131109) (lf 8121131109))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 990895278289190972) (lf 720655664502898824)) (node (lf 133053390676114) (lf 9297996778346138517550) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407855819) (lf 1044940128051331110) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 972854491232010252) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107194376) (lf 16913031292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 136351925076026) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 972882534818578482) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 8560136008302017871892) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 9298023783451228373008) (lf 270363) (lf 270363)) (node (lf 15637995657) (lf 9298167937122211463254) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441399517284) (lf 1044957722384859206) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244331) (lf 7969840210036866383914) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 111055640920112) (lf 1204363)) (node (lf 1564815) (lf 8855446040869469945872) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 1004384089891045384) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 127558314950736) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 12684976269) (lf 7084369465202851627036) (lf 12684976269) (lf 12684976269)) (node (lf 48934106587207) (lf 122605479002132) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 7748479262460251439112) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 990900775847329862) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 9150593962542034059310) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 105014769614890) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 9003074034455920082956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 9150548936441364922432) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 118760074313784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 891803990382477350) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 1062952873400696880) (lf 4764917767)) (node (lf 12953329821) (lf 7084333434206809341976) (lf 12953329821) (lf 12953329821)) (node (lf 15906611341) (lf 909832137216704520) (lf 15906611341) (lf 15906611341)) (node (lf 111225898279995991998988336) (lf 1098997069152944216) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 3539313) (lf 108857020432440) (lf 1171471)) (node (lf 131403384971431) (lf 8265069172313467502620) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 1004423673115541524) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 8707908112678497615880) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 9003056061838852423768) (lf 3691175955)) (node (lf 8120705081) (lf 9298023804341949300790) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095537232) (lf 122608163455024) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007727) (lf 81369229557780) (lf 1007727) (lf 1007727))) (node (node (lf 33537319477261) (lf 6862972500923845558288) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 8855401038958056620110) (lf 1663171) (lf 1663171)) (node (lf 1974505) (lf 1044940129527726140) (lf 1974505) (lf 1974505)) (node (lf 3522833) (lf 8707755006783841157158) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 1062960569982206000) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 9150422813661565763608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 1004393985764278284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 8117197971152999383048) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 3359103) (lf 1044956066809086008) (lf 44531361898509)) (node (lf 1466419) (lf 6863008546213539004462) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 76971183046668) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 105565599039546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843811) (lf 127558314950704) (lf 843811) (lf 843811)) (node (lf 1958111) (lf 972858889278521364) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 7084387473004291375120) (lf 103914654638229) (lf 103914654638229)) (node (lf 14430101703) (lf 136354072559706) (lf 14430101703) (lf 14430101703)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 1044928579018031146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3539291) (lf 1099008059235991600) (lf 2885787659)) (node (lf 15570616456) (lf 136349643374616) (lf 15570616456) (lf 15570616456)) (node (lf 50033618214931) (lf 122604942393356) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105330) (lf 990866690986606600) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 87970662154376) (lf 927848735823216664) (lf 8117540273311982485564) (lf 87970662154376)) (node (lf 7852204083) (lf 8855301942174068244526) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 846753701128798220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307817394325) (lf 1135024766928781398) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980091067) (lf 8855446063959214129210) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 1062954527366152242) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 9002893894868871446548) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 9150512881256066826256) (lf 778267) (lf 778267)) (node (lf 15638143113) (lf 9150593986731289870426) (lf 15638143113) (lf 15638143113)) (node (lf 16980484331) (lf 111063492853834) (lf 16980484331) (lf 16980484331)) (node (lf 3408175) (lf 1044928579018293290) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1409359877) (lf 3506491) (lf 120952453529648) (lf 1409359877)) (node (lf 2214830105) (lf 9298239956233342550032) (lf 2214830105) (lf 2214830105)) (node (lf 15772246155) (lf 1004396184519131144) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 972892981051457618) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 103359462211640) (lf 9887580933094851559428)) (node (lf 15906349197) (lf 102265050841116) (lf 15906349197) (lf 15906349197)) (node (lf 65426781003799) (lf 105013293023252) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 9002857859474782650376) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893637) (lf 878304194132918326) (lf 8707908146763358076998) (lf 1677893637)) (node (lf 855784546461073558) (lf 9298276001523035996206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 1004421475568648234) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 7969741118750436147220) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 6420169578360718196752) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 9150593972437638709312) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860044900) (lf 127558314950712) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 1098969576328527910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 107757508788272) (lf 11208302727)) (node (lf 15100813465) (lf 8855220865286147522584) (lf 15100813465) (lf 15100813465)) (node (lf 129757137682572) (lf 1004418174752014344) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507124990184) (lf 1098999268176199772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301723143) (lf 3424633) (lf 972888576092618808) (lf 5301723143)) (node (lf 1071961176664260750) (lf 123155772080156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248486510616) (lf 1098983322371915796) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775554777) (lf 6936642381429482881036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10268893331) (lf 12885450816) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 123157516910646) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471083827036192) (lf 122608834625584) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105595) (lf 1062930883168043028) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 8043564121643404345360) (lf 51131384569877) (lf 51131384569877)) (node (lf 178125514752004) (lf 8855446074954330406990) (lf 178125514752004) (lf 178125514752004)) (node (lf 8255283307) (lf 1098983325056270396) (lf 8255283307) (lf 8255283307)) (node (lf 3227927) (lf 1098969576328790054) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188963496839159812) (lf 3293521) (lf 127550328799280) (lf 1188963496839159812)) (node (lf 88859811120685952352403462) (lf 7896071238244798824472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998050958) (lf 122604942131212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 6936642379230459625480) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 3506559) (lf 1099005860212703288) (lf 44531361882121)) (node (lf 63225878437907) (lf 8855256906177794457646) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266875) (lf 1062926485121531916) (lf 8255266875) (lf 8255266875))) (node (node (lf 48932092846101) (lf 15033172035) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 134155384815664) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1098959680723943444) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 8855274904083629555728) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430036103) (lf 138553498501216) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 909835989198389318) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 9002812842170206535722) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885902347) (lf 3408225) (lf 990889780730855474) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 9298167903037351002136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469747699730) (lf 1004423672578670604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147507) (lf 9002812823478508863496) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 1116999920173121560) (lf 8560280145480326545468) (lf 5570207763)) (node (lf 4094107669) (lf 8265069182209072152622) (lf 4094107669) (lf 4094107669)) (node (lf 53332555816989) (lf 860285396771553322) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 882782498147827724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972865490711134356) (lf 1117015865977405536) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472861) (lf 9298239979323086733370) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 1099000916571226162) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 1044916484390387732) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 1044953874094915720) (lf 9298240000213807661152) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1974509) (lf 1004421477716131914) (lf 1974509) (lf 1974509)) (node (lf 3178801) (lf 97860293378096) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p37644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5229fc51f0a7d183e308860f0ad549be1c98143063d49b644088bf918222fa731d26d1cc606fc0e08e4a9cc7398c0dd8e56a4db397c72881bd1d3549ae3a087490e45123e331848ea4d3067405581e2a4cf14ac34d83dd0961123e08a848ea4cb0edc2ee856aa4c7149c267823f0ef2151a1aac39106a949860ff820902f5497e267823f0a8d49762e180770aba09f444a87f390461fca92dc207042a05ea92cc10f0921495e295852709a94956294852b0915494e2c9858f0eb949461408352a49f08cc0bd4af985922be2926cac316de0d7c5c7524b8772043c24752498dd20d52923c5c304924722922c3b9091d490e2be80310b46016c3d2c89f0f3b21ec3d2464d9e0a3c1c2238f108b0702e415843178b06193418b855d04ba1e7444a435787220d5a920c3910dd20d5a91fc19f03d148f63b0866d0e150b061ca82c0a4770e3c11b83a2a45f48bc91952398ae2168a91bc2bd246b187430c856a897f125c25f5233849201dc13f454b8f06152a1d4c78707510f0e2b883c2a4630c8c136522fa30a1ea2916d22d1cde037c768522d81c2038c727522b9e6239bc0ae901ca4531d2439f86cea44f1d8c3855225828a12ba911c3910caa19641ac5177875e172c8bb87ea878300941e0522183fe08240be521f8722195432c83528fd70924041827e878b15d42e183ab049201dc012827f0fd60f1241dc87b107548760ff82090305486e38f867c8feb20f43dec8230f791fbe3c385488f671dec394468988d608bc3b7851f0c0e0e3405c833d10fa220c46c88b30fae1fd446b87b31162485c15880e501ce18dc31c82790afe00bc03b801d0b8615b413f87f10fde21ec45d8797111e1f94008855d04ba04dc34481fd0e7a061c3698356a4331e1c12283a6a42f181c1c682c901720aba90ac0c301e50dfe1bf92138ef60e9a908c7670739483e28f876f08d614f2906c3ab078315d41e0520b80ee4742433c57310cd48268f587750eb9481e1da852d0a560f8a902c787240903de041827c81e303dc10180f0a40b149c122854a830b06148878577226506162b98575222106060c082010309480e08a849286370e2c18d520180420f0402b91ff8f4220d28fec021003a3bfa8eec38723b947ee01083c0a3f30ed402280cf07c53f76124824b1fb90b9600d915b05ca0c8a8fbc82523eb23643fa51f3840a085c07741c58a3e14f40e291f190fe47be46787cea3db05140c151eb8dca1b8c2b551e9871e1e041d451e7871e0ea28f2c18f09d5117e29680cf08bd478e28f823123ba14f48f0c82d110b221c44251df86fa1c928eec2310741476e3708197068d476629483910de61d728ebc663022a0bb20f6c6530ad61a4433c41eb83d607fc0f651c98aba47242f751d58b0a00e41ea47a191921e82368c6150c811b3636887410d99474e37f85eea3a3007406f80a0a39f1e3441951cd867a0bba8e5c55d2393228c463888aa38f18b42f551c5884a42fa8e1c62b238317042f551bf87560f128dec5c30bd546ee31685a0a3730c147ab51b7878217bc8d9c837114f22ec45347eba3661faa8dac69f029e0c8a425c84b2367231c41951b19d0a037480e43bd87560ef20b8c17502e2086a8d7c577004e0f128d6c69f029e12ba8d5c22503fa14ec3eb88d910f946a61d8864901fe12023ddc8ad0f751f6627581fd10e6233c3ec51a79096231c3d451a58d7a1b043ae51a3837a029a8d0c1350d0605b435c919f8f8e221c461519d8406080416087510649466e40788d91179191637384f48be3149c2a545ed8be2153c2f6463f8c7e1d0c32251998b8217ba8cbc1630d56266a8cac56b0c4219543ae51938216042410d51918afe462c8c3c5a30fc3461c3f0445f8c3e117a15fc395057d1cb6296861f08c51cae395873f0e5945ee004800322f51fa6296845e8f3b1e743f4518f8fce211e43d8846a2df45bc3f5518d8e7a18e446b88d9115d20fe463884a8f1b1e3441f518b800e00042bf825aa31320fc8c3c8c7112d461646387eaa307210442651798b8645e28c0c0070006170c13e48678e0217ba3cac79510cd45fe0048001113315f41e947918f2222628bec5a30aa619c2420c791108145ee2e08410a2f3228c2f75177882245d63cc87f0a2e717bc8b8c84b22df231c451516d87ce41223f1c8c90fc52146769829b1dbd0aee1ca82ba8f331e64428516b8fc623243f65169918e1f828b3c8bb0fdd45963b2876f0bcd458e2bf85a2a2c3043c095515f910622cc3d9515d8292053400d515b8296051c00d5159828204fc00d43a7871e0e9a8abc6e7034213d28aac0b9058a039a8a9c81911b2232a1cfc387073d2cd608682ec80c3018400d4a4d8e8e1d0c14182be948b293459a8339065a291259aca4d166a0cac5324a4d866e0ca419a8a4ca2a3280c4ff84b713f5453e319863121b94536086865905d9251e100820903d1247611981430305245e48b891d20f60bec865491d86020bcc8474917a106427c17b90f491df080c10581e891d31584171826c91c7238c4a388e90592245a471c8e3123a0b14477514b821a006c2b482eea2930b1c4dbc2cb136d451e8a386310c5640d28a3d0370c66440a849d147201a18cc84951478c6218ac8055145a14e18ac85448e3858e0b2c47151438086011c10d5141858e0b2c4e243bf87560efa89fc2310739) (ReplayFast.packedGroup 6 0x4c763c888a4a637101422852f98ee24be298cc7790a264ab298bc5fb25e54b56289877925a94c56108817aa6270a142ef5311873a4a9c0b6530fa2b60c92986c0c108a54c2e37984f8a61316dc3215307847a479a11dc5ff0c7d01a6034823b01d94c1623582cb25714c0e0a18322a56b181495a5301873e4b0c07252ff8dda068c1738358a5fb181c16392f8a5f70a0415f52f9a59222dc31b52f78fa21f140b452f58bfe4bce2db863ea5e3108c21e48d58c222352977c06d01e14bb60cb86e106914bae0cb84eaa5d3050c19252e7826a05b2972c2390a2e1522971c5130a914b860d084f6a5bf181422852dd831e140496dc6d709d54b661f680f4a5af105427b52bd844a4af296ac2450a914b16058823525894b4e20c8096a5a3105422f525d84724972967c415259b06ac37984f6a597089429e52c984464b1e3b8839ea58b031407952c38f6a20b2960c0c3057d4afe3b9839ea57b483c95dd1f103914ae63b9839f256f478429e52b581761142959c8ad0c714ac637384f6916f20bc45b52af8f1620ca956c2430a914aae8f787c2a5534a8c29f52a78f8e20b2952c53d2547221445a52a18c3e0afa94fc60d05614a763ca8838a53708440c15299912a21fa94bd20f252b457c0735293871e0ea2940c4cf047e17c292ec5150a91494641d87ca8fe71fcc3eb5237a0463f2480983c51da14846445887ca4031e6c43e51fb846e479a01ec03b007a086a8f2c1fd111d478e1f384b0a3a7184c31d51b787ae12c28d5c6130c85468e3b285030a75468640c8346a33b045433182eea2fb00540955177813203c28aac70b0ae61c32344c3910d1144fe1ca928091c3092492e42e587260b9246fc51f235523761d591b691b715bc8be4317848e0c5a46cc395246d071611281c491af0eac90048cf89764682466c023234523262b991d2918f0e1c8f143c380420f0a460c08322ed160e1c6858291770e5492847ef8a4e1fba45cc387242122ce1d591fa81ef172c07b48b18a42479244cc2052339221e1d6889887430e1c1d042af871a0aba13fc24904fd09f6124827c90f708b48aa453d8a3e14f21e7c3ad079d0f561d683d4863b0e2c18e425d848e097212cc24704b1096e123825a84af091c12b425f848e097a158c38d056110461d7841086330e2c18c434587120d12159c38d056521d61c3913e873b0e1c1ce439b870e0e6a418c027077d11fe1d8847e87a30eb41e843d3875a0f4a23ec3b108f9139e29084e689d7148427544518a4a11423dfc8310f7d20be418882e904320c441048179062205a3fec8310ff91f2641887c88f6f20c43db41fd910e07f2083c887020d1f4e44387d290af221c42b4823910e21d23dac8870f691f1e44387c68023208c00848079046201a3d8c8230f611e9e41187a68f2f21ec3cb485f90f6217a3d7c87b0f5d22b645988b090ab22cc42a480d91822032435c8c110d5225646788cc90e7233c439481b919e206a405c8cf1015222e46c888a8f3723643cd487191b221c2434c8d910d1214e46c88529033236440c480f91b2203a449c8ad117121e64568878833322ec0cc485d91762172427c8bb109d200e45d88028f5b22ec3d6485b9192216a400c8c910011f6e46387da8f17231c3c54863918e218a39ec8e10e79224646d873c911f237c39e488d91ba1cf2445c8d70e791576448855c8fbf223c2ae47dd911a15723edc88b0ab91f5e44a855c8f97224c2ae41fd8fba07f23dfc7df03f91ee63ed81fc8f371f5c0fe41998f96066209ec7bf0279041e3dc810680231e6c00847978f2e00423c9c79300211e3e3c780108f171e2c00847cf844a147c29e887f119e1f3c0c681c7119a1b64385887d11b2206417e834787120d1a1a4c389069113a629084e88943148c25044a58a461292251c5230945129e29184a6889f149422744558a4a1152229c52508a5103e1d7840e88270ebc209440d875e1032240c3b1090114ee28f853a8a6f147c29b45398a3e14e293cc23124f1191629486448a97149c2a543a9848a0ea292fc52724bd48962959224a4930e44924525987724962907c22f241d47763b991dc8fd7172c3f552038cc6480a8d7c3ab235d476e1c491daa3ab0eb48ea51578a22455a15ec39505790b0e1ca82c288c714b423144f18a5213c2211c3b708451176296845c88b714b422d44618a5a1182190c39306410c961c98324864f0e4c193448b8772122a1acc39106b10d4e1c8835286a30e441a844938772124a246c3b9091912ce29584b2896314ac25844af8a5612ba18fc393063d0c8e1c98322949b031c52643e3876a0f8a248c3b9092112ae29584aa895b14ac25643a5871e0e921d1c38f0745151e293854689f314a427c44f58a5213d2279c52909e513de29484f68a8b149c2a245438a4e150a2a4c5270a9149fe1da927ea4e713249395255877249521bfc23706fd46b629591aca36b0e4c8da529182d24a3e44087c591821f12946c1d104354a2e01391bea513158433b486d910e21b2409c8c110254a1e0cf81e2a50b08dc1d34593847a0e9a2c5c5930b161b22941c23f099e060a940c75d0572086a93fc04b0b2a0f8a93ec0cb018e006a93dc3930d2a050c19152798a3e1dcc29d52779e7640cc0dd8edaa4eb183c31d448f8772123a939c14524cd49c6111835f0fab06340e346119062)) (q (ReplayFast.packedGroup 6 0x33bc665545f8dea19eaa2ec5c3246533be1798cce99cf1ec44558391071e0a6c6798cc719ce0e0c37a85ed0c623382673c3810cfa0a4466187a9230a0a6462a8077053633cc2e1827d0f6222ac67385eb0ada16e46774ce7999e331c1098217040a0e3c163862d059233bc13a86c5183203b4673818302c6263a66eccdd0bba0a3aa2dc6570cf1516641d91bea8af077409554558e3619f2a29c57d28a300c41ea544f8afa48e2a26c4a92495512e0378182a8931944082847ea88f043c094544587e61b3aa21c6f5288306b41c152598cae49629e3c607278d500625d9400a87f0dac45c543d87121b6444553bb8406082c9dd543b86c204ec34682d906520c6c45c9439901e2092a1bc771045a0b2c9805435905e1cf2a19c487096550c6118822f13c550be3c29306a85b1df42da863c8cbb198432e470d8db21c32509c01b24fa284aa15c2bf05820a14132856aa8531d0425854278e8617c2a12c2030fd1508e0609344a8431d4431e541f816208d40f4541d847a0e8aa0dc02f0042016c8ff83bea8331a0c09a876b045605a43e087c710d2230c25386b9282f0f1c2cc83fca82b06ac37984f4a5331d9494c54138efe1b2aa08c23f25c71de497152c3a5860e82a07c18d281b1b641a3540b86ee4902a04c51328111fbe12287eea8131de430083770e51501e1bd83a6a80b1a3409d831ca807140c0e45401826a1a0c25253ff902620729fec81b11214fee2808bdea57708940c784ff257614ea9fcc33302661a1418e53f7a7ee4374355913ca7ef1a9c35790e0a7eb12ec5e54b658db21b5c5b253f3829e12ca98fc22b263d4fc6115816ca7df1a0c35a53ed8336078a515c4b714554fae114836b0ece0cd41ce53e98722067c10d53e7833e0d5a9f2c1a1083613da9f0c6d70ee6065c275887710e220bc41088cb10ea476c17b870aa58b2ec42338a028947082c1e38459094611cc2794bc5a58a4f842358bc514054f8e13082c2a7c34b945ee52c5a62e2f825e2d2c525ca4c5c99889f793ee2ff450e8467178927de4fb846b08d22f024fbca1908ca27da9efc61f019e1182969c0c925a5271609d89c4a7bb075c8c9537ba6f646fa9edc06d01e94d461bc9350a57f08c495f52eb8dc24baa9ecc19f24914f5e19489d2a7ab196433c53d3845a485c3b891f5104a0e829e8d15f01c94d560cf9354a40304ec34681fd102a0c6a06cc51f097204d4900853e81ab06341c4822101b2070c06a80dd0f721f140b240d98fa21f343e2879b01b205929e1d3c3034a0ba29e7c02f04b94e9e30f93a6a787475c9e182eaa79b071c0f98164a797047410f81c6a7931b5c38653c7859218da9e2c2c915254bde97b81cca7374e6c0e343a987524ec45c753c38cc213d29e0c29103d1051e0a3831e90ab215444153bf816a4ef61ba923ea77702d40f153b985b2476a9dbc2d9068d4ed608682e8a767053c25853b186f60e8a9d7c14509614eb62358bdca53314ec94c870a902f0c6c40b873ca75749f416053a987720edc27953a7819e0b024e2c68d06350ea64e283a9171d4e9620e81a909ed4e8e00a8124a73f10549cf52aba556070a9d0c13b0d1a47929cfc73f0e8613dc10587e887530e3c1d48bdc96eb1b6436b8b74a71b479c3a0874327194e7646a81c8a7371f4c40f47f790361fda9cbc7d1101a0c329c7c7c50f712dbe2b891be938b27149c78b8e938b1d944e289ed17462d7c557846b0f9f140c3e749c5938a2b0a509c283057d27163b2850316de28744f0818d0db21f3c23289f7272e2714303818d0712089428f91e70e821d0c50989d305b20d1c40f881b110a1f4c448853b038e1a3425a811d1416266c9b4c145236d284e0c682250a3e284c43e87cd0a76071c25a8119023a4da44cd4a13831a21c49cd80b70fd2101420a88b114254e5e22f92a1080a105413c8a1306924e5c2754b6f96de2f829cdc38910321e6c1a3812f27330b5c19153979046207a5b7c5030eca11ac5b75395841613da9c9c7910fb94e46130938b857a0aec3a8938aa71f0dc41d14b6f8f9e2dba3ccc45308a215f43cc8412a71b0984160938b84220c929aec37126b94e2614092a1819e4a829c3c025237e4e1605093838f6220f29c0d2af237d4dfe41e91bea6fb1e5c3f8537b8b464de63c88834a6ef013c9bac24d0b3209da9b9c74f0e511e0e11c8782a6e31bc49b7c28906ad00f601e801aa6db082c07a52d78dce4b5a24cc823031e1b5c0fe849909d14dae1ed845ca6d3050c0bf450b8342142c0f452b984624ae29b3c5650cf14d661439358a6cb08cc0f45363873e07249b0c7d310594d7e2cc804f07f94d7699a8281074e07fc1019332a6b71d2c97d535985c2006a9abc26f05754d561409240a6a7066c0ce801aa42709049095351833e49029a7c53f251e05ba9a6c7410e921ca29a5c5ef26931ec445553478d2e1d729a2c60d08a1197632e875ca6871d0c1605341905a221429f47998f321f2a99fc0b505414cf637385090e514cee3298678a6730db43b3839ea66f140c3b2853c8b271dec2c9533585021cfc3a1835704164bea344c2c90d114cce97d874b06ad1e0e3c18548a66302c4977532f8ece4cb61cf870d2657225441353298246006a993c857111d4c9643584a6a5cb1de497253238f0e4c1a990c51504721fba954d2a90c6d4c7e29f928f02d9) (q (ReplayFast.packedGroup 6 0x1d1c21391f30c86312c62394b91825312ea568c1919e6007463a4c37990a00746254687800652b460c8cf30d0e10a421a8e191c0e390c6f8844722fe210c42784110b960a4c6934687983209bca574107a962041c3438c3719ee0a746eb4cf7983209bca568759042e1d1c10284350c76386407a8e43189618cc0718dde986f34e421a8d588d0f041ca5894ad183233cc61b826f1aaa34f469c8c21085200c43438d471a82225c2239464986f041ca588c19042e081413780f518671d643a394ad0bc218f460c826f13ea18b46198ddf0b8617046e384291bee038c61b49f5a95a374c4fa84291c0530ce60c826f0eb21d1ca5685e10c7a33cc2b6862d1bbe17ac45287910d0e378c0718c3293eb1d6460c8cf3042e10142318747295a178431e8ded188e3854318844701c627d2083d4ad18321d6410b8747040a33dc13780ed0c7a041c6238d551c86320406e8ddf0c623852687c0a118e71eac3d08058820f1d643a394ad183218f410b820504de03b468781070b86170462c8c3b19f651e46a04c3b8c5a30ea62ccc5928f231ca61dcc1904de377c06e80e11875377e1c9838f13d62744a41949906523582687c7590e8e52b431e8217040a03b460c8cf31ab237c46258da1190a15f401880dd00b21e9c4508d0f0c663862687c393071e16944f5833113a1041e60c826f020e377c44f879d0f5e343c6738c2118ba00c4a3780589a1f15b460c826f19e630cc69e94b318de0374a3f8d0e9bbf15b460c8cf30d0e471c69e46878afa11e62b685a10c5a18ac6a341078ada30641378cf307260e3c45488a50f3a1ebc3c88479020e1a1c69e8c211a6215f4a4894970b451a1e2b6862d02ae30646798c331a1e0374a3c80a100f2377a23cc56d18ba31bc16fc62d02af15f42d04107849222943c888a90f5e1e74451878d230a15b460c826f19e60e1403b8ce104fa0284919818d28fa34f46048c211a620eb42be803129221f6c3c588870b420f540ad81570db61a1c23c82df020e1834314888ea8fb15b41378393071e18b416280dd166651ec614832d0b3d518ea5e88a89b1751f44524d178ada15f43158d138b424c742f54cf7a962362ca568c1919e61d6410b8747040a09bc14a8cfb01da342c6918c1d1a1e316406e842708c2345c3218cf71a25362ea5894ad183233cc1378d8b1ba637b46238c81084e51bc03b8e151c0651fc22385cb0f5220fc2084d8ba902109c60c826f1b16518aa40cc1904de52b46188d39290231ac06e889f297b1ebca3f5463842e081407694ad183233cca5e8c1318eb317463a80e328c552f63ac94ad0e8e190c60c8cf3297251bc02c87a30f5a51fa6c5cc1904de085c10280ed19e652f42138d8b182600c463754bd986200c46e14d8b8eb252b43a38c190c8609bc6798393071e52e4018946f1a7a362c6f1863313d652ee19489d0a973085c3ac84611866308461d8c370c66038422389f4a96f190c079863301c227d2a5ad183082152c660c826f296152ce60c8cf328f20a546ef8df10b82471aa58cc19077652bea568cf307f928de16482cb146d52b61388c18a957195c92254a98cae15aaa53c565051d52968ff91bea94701dc03c8dc79a1651e46e354a1804246fc8ff8058a93f211c3e5549d8b961fcc3f5549b804220f441a87a70f22016c1999238a9330e441c989df05b22742a4bc1530d422912a47c01d291d52066798dc30afa34e46c394970b461684354862d29015166a2c889ea92f525c6e985751c863674a418d7305e60a6c6db54978ada15c42b794819bae361c14d8da905e65202a4ad19f02d1524e16582c915e15246018805aa91f037402c548d8aca19daa45c657249552269c18ce0a90f005409454858062056c02d548387220e4c1ca82eb05d2158400a826ca9030e441c98ddb198e35a2a3fc077014151f63c885a0a8f733cc1c983950af215f4136803f186551e61c8839528ef177404a828ea8eb4e4c2d154738b861f6aa38c5cb082151be06e80df1a8d2f9e25e8be6a8db11fc422c795108951ae25c8bf6940f12ec25e8a069417282c4cd84b9143151a629280c103f9519e4c58331131d51963c68886a8c71d643a38643042e11846408c6f18e6317467bc4470c6627d2679c393072a33be2ca804b04d933ae2d986c699bb4d840e34cd782c6016a669c62b0bd5333e04185cb082519d632b867499870e441c981150cc60bc2646cba306662cca62ac7fd0e7930663a383930eaa0e3c6618c8d18aa00740128c1919ae09d466783f30d9e332e0378a44991b0e441c9829919a633746778c8c9987330c6468ccb199d339e2b691c699970e441c982f50606332a66ec39107260c1417c8ccb99ee332c663c65905d5330e6618cf707260e449da8ccb05ee333a661c391072a339c66381ad19d6330c1498c55014a01c403c8cdc99d706b467080b518a9338603b80a4998f084c102812d198e3384a31818299c31d1c3aa827528c1331e0958017025a33ac673839307224ed466583950cf215941478cc3198e01bc60c4cc799c2315403b80a101ba331a670ccf307221d643a382990166334c663833f19c2190431880e313bd518e362827699d70a7462a8295198601dc663829b19a6339c3a38755014a02840d681c101ba33ac60c871b04ea04b433e946182f21b3a673cce719a60e4c1c88cefa76a) (ReplayFast.packedGroup 6 0x5504aa181e906f6355c15f863d2a8a1bfc723867d0cf61b3c2b085650cb205e42118277002648c2aa2cb9117c60b1c5855543aa0e54e43dd8cb92a5e3914a9d8e3b2a821d343a2820f2a8636e4095810d06b24c1c1c155438e0a07045625541aa0e1eec65c952f2a761d343a287290e460e04a30553d8aea2372a30c2192a721d5c15f875b042a1d143a985290a5a04ac00b8015021a108c2af8565246219e4a308276aa771eec65c952f1c8a54e469285c3076254ec0ef953d0dea1c7c7238573084a17bc6ea953f915220ec1e0553d8a4e14a428d553baa72026415055398a5214b4a9bc0950bba108aa9ac10d2a671964177552f8a5214b42e884271c2e108c6ea8071004a0efc41e87b1014254b60708d56aa470a6c6dc47bb81fe008ca918e45084e10ac6ea8e3b037a04843dd8839077d548ea91952d2a5e375408c80990432081c10783f3189210940f28e1701de54c606f89a8aa5f008c07f83b10fea0f02a96d523004603fc08c83b12a0e53fc10a82071c6205f424b8def02421eec1f4883907823752a91c5270a5206b40de81bb1c7636e4a918e472a531c7c28d552580de05f2a91c3031b3d546e37a851aaa0f546c7188219040e549464195071c0a54a46f783ed1c2e03bc62480df1325541ea8387570e8a10aca915529aa5254ae2238e16aa5314b4534552785fa35d2a92d5070eae1d1421b9522aa371d4c25a87450d9e546aa91ce170c76547aa90c3e901dd547e293852d017f29cc534846514e902f605e80bf0f15546ea7f85270a561354a8d8e30aa3b1464096551b94ee12dc5395507aa0e38ec294951b09fa29c2a8dc52714e553c616594f0aa2b0a946ab550794f2541ca8a8e3b040e083c14c81e52a21546692b8e30aa23149c2949510aa0f541c0965517821a04a2a8ac74d0e8a544e3008728aa2329c453984ff1451543e32c867aaa1b479c522550b85fe0bcc65c9509a9d235d2a83c74d0e8a081c107838103d20a743945505892e37baa81c207041e079414c81e6aa03134c33e54ff8a5629bca7f8e3b0a5614a45e48527179613fc55d8219040e385ca7e80b129d953fe2958527179614b45d494ff179a119470b54ff8a56149c5e5875704321d141038e170c7653f421b94ec8feb1fd409054fd8a5614b45d4846713f553ee3ab87450c8553e63ab87450c7953dea738e24a9eb1eb43d154f387021ca2a78c7710c0a08b423492b3074153be3b7846b241e4a8e9518638a9db01ac07754df805e235aa6dc46517514ace959882aa65708c43b986d709fa0daca1f9191a6561c2a693cc83232231f469386af18cd5296152825a9a4f320c2b88d2729b546466418571053631a48c88c53004e46fc41a879129b61a84a5283051915529633c865905f2318a8c8cc830ae2149c29594a5004230540bc829504de135462f8c5b18ae1a841529190a94b15c4a7694a529bd53b62b885270a561354350945929b553ae295852929c953a60868124a9cf195c92a54e5821e1232a71c3b9240553860ef851aa9bb537463854df8a5614b40a98179182a524402d8c71005e537693f8c56a9b715c4295852d289e31c493f916318ad536656294d789fa2af2a6ac6f303560d5a996c7670dae4cb2a69c5c129a315d468954cf86ba0bf48ed54cd8efa1b3aa65c3bd29934de42d054c78ae2304a503ca071415205e01c825a8c17096c12e860b0d0a205aa62c81b068d530e2ac8480a8431df4a1086c6a983472c66954bf8dce13c2a5ec0df014d52e603c80a0a9670ec408180750f1552be03c94aea96315f401883d2a95f170420846878afa1a1aa56c57f279d52662be85a2a92f024c04a8356a7e71a7c9f9548387c60104201517380f217048b98410a9030a1c0d38350a8fb096c168947b90061f9270ac391071e077c70a547986223192a34c7730a7951961528d4ca6c7371c35a51ffa6721e6c41251838cae45fe3628678a2f7088c9b14e1986223682703c1051c0d385638f83829c0f19442404df7a8d2223a6f8c71b0cf537b60ae805a9bc7170c2f74ddf8eda1ad41d08dc7905e23126d2d2391a4f227c41d83bc99ef1db41d04cbfa3fe016a644ccf7115217ba628cc5918de314465f8c89053236fc17f8da498a33164693830318a20a641808ca29a4f316464f8c6505320c146c04d13a37e46cc2f54cf7907646ba642c02f294131be1c88393198d31661c883932769311e152839905990b3e15282ce9193170c4644c3b80f21364209468780621a1a61bc57d183b18ac2d049f58afa27d260cc7a50b41304e35785a293eb18cc2d04687888e0f4a23cc5c30b82348ca3c8e02820f52b460c810713ea11e4640826f003a311a23ccc1904de041c4fa8687183233cc609801d18de15f462e84791136229c67385c30b823162609c9f518261a1c2f094ad0eb2085c3a3820501da18f461d8c2093eb1a1c08394ad183230dc4fa80210aea311ca3d8293184230743168c338b86344a4facc370d0e52b460c8cf313ea30cc21483fc93eb52b410b820501ea27d46aa4c33986e1a1c60c8cf3042e081467b8c8501ea30cc69e4cf7842e081407a8c331a8132163438c37020e312c10b820501ea30cc6a34c4b888e45ec8c1917e986f09bc60c4687820e30641378687186e312c63acc75004200746354c75986200946094c4b983209bca568cf30eb2)))) (q (q (ReplayFast.packedGroup 6 0x149c2958425084e38ec70b8e450e4614c437f8bee90f30fa46f7806b0a5614b470b8447176212ec5d4484b990600346ea8e470e9a08643a282071892212c7028e1701de109421380df1c76391439186ff1409212e4258c49190600346ea8219040e385c07780df088e37bc46788791c761d5c3a2852713fe1194218863b14014b662958529091a495400a8be78ac2481a43cc4fb09b221e471248cf87ca2f9a43cce3b1906081c10794eb197207940de89a8909731246418219040e14b470b80ef0d17037c4f845058f26078642794ae80fb1b2492b400d801a009c65c80251906391c6cf83012a925422006ce470aee01ac3a285270ea646fc419883910c6224c42592d90c92003407f847f0a0a19c4181811d060a36e40f0868b00fa12d425c86c717b91a2e37d953a83c3391c71d86ff2a7501f66dc86d70dea01ac8df883310c611fc09a883d0f620eac60885270a3a14a429684fb0a36138c15581e11c0a320c03e8079175a257404f8407017a1e2c3ed82270f720f2c345932489c7138c0cb8e052a7210ac2168d251c8a0f1464147bbaa72349203ec22b0a76220443e87c510e21e6c0b684eb00fa034c04f450580d6391c96c86490aee46fc4198863001a03fc23f8153119d0aaea9c842d1a4a3384641425f80fa00cc208855b00210036a358cb91c8e4b64324884b0aee46fc41c88791066218c8b4878d077601ac0a983390cda541c71d84d909ba3814a9c8d25001a5464282400d80d608ac3b584bd0f7614ac03584bd0ed608ac608851d0a5a11fc006810102d21f043e3879b11861ae4340868507aa37bc93f8cf10556097aa83ce4700d6054ca8381df1b720beca8b8d74aa0f01ac0a9812ca8d732e472392d90c92212c2bb91bf1072224c41e87b100d6054c338946b1c76541c72287011b72549e0ef812caa1301ac0a982f72a11541e65c8e3b00d6054ca839519835a04b2a83c437085653b66418e171c0a01e4a96809ea8d714a429684d90a021bfc7028e45085e17442118c8300e2029296cce470a5614a496c484b9c8e14ac294884b25b34b647124be990d61ee25f3c06b0e8a149c29587530a5238c43638be728d62fa25f3c5270a5614a425d8be6a5b30ee49018d7529d65502467c6a109765462425ce470aee46fc41988630c92120407f8cb901f201ac0a981288f77233c027941880d71eec70292d90b8253b46ea806b1c76549c71284d910ca541c72386490902003c002841310964832a83d5271c4a01ac71d87bb1c0a1364a768dd525b221947038d752a8e32e4a83914c90cb17044328795109e20e420980032419541ea768dd500d638eca938e250f76381426c9507042a081c3a9832504de31240c180212a99551ea768dd500d638eca938e250f76381426c92d90b82009c07f920d106620f441f87bd1876104c0908c83010606fc69282971b71549e0358e3b25b253b46ea852b0a520ee49018d7529d632e401380fd241a20f43de8121037a06fc64182991b7153fe020920680d713ec96c85e10eae1d1429585291c2e18eca93806b29fe551aaa0c2fd197153fe96c94ed1baa15d4a7f847708ea5504624955110660ef2aa8d2d929da37542ba87bb1c0a17041d7852b0a5a20fc20884471bde49fc0208cf1240e091c2bc87daaa834b64a768dd50aea1eec70285c1075e14ac2968021116620cc41f8411088e37bc93f8cf1048e00bc3c5406ba5b253b46ea85750f763814a8385270a5a002c2048bad175e189c31894ef13e2235c0358c48a9ef22a441d920ca9db53dc219875725b217843a2863b1c2e1eec70282190a4e081c29694ed175a2f6c22384691bde54844ff54ed8eae4b642f087450c76385c3dd8e052a0e086410394ed088e11942338def2a422802a76c219040e14b45d7846b29da27c2a93c52d0a522eac2938bd30eae1d1470b863b2a8153dea938e2529ee391c96c85e10f7638143a687450a5238ec39184d90dfe2f62a93c5290a5653dc72394eb19720ecca9354f7a9ee554471883f318921eec70292d90b82541c26983e51c2e37bc22380310cfa1bd4aa9805d01c6355aaa9c79f0f461e3445383d30a9a17baaa8d50729fe085410384b5092e37bc1f48182aa93076c6dc52d98a5614a496c95479c4a0ee490194eb29ce35d465c82fd1c8d55062328bd4a5b355046418e450f7638142938529086e38ec26c92d91c622f4c2988e16a5b31eec70284d90f76381410c8527040e14a42968bd31756385c22384671bde4b644fe55419c8a1eec04c95472a92550421d554f862235d2aa6d4e71c4a0efc41984d310c64f547038d74aa83552471d87bb29ce55024f9c0df088e27caaa5c099040e083c2948119037a079426c8abcaa93552465c8df10cb235d417a8d9eaa931c6ca8394ff086253ac712867d1be215842699504aa8f39147238d9f0602548aa93d2032a4d550e04c843aaa83389470284d90a4e14a42968bd31756385c29884471c620f946f7553b853639123ddc52b0a521eec712852d2a76108c00b848caa771eec712856524a91eee29685290f76320c0458423085a38ec21785650e8a1d34a9d82990e515416295852d1c62520ca82553b9c8a02d4a9786ff0cf6391aa97c5270a522b145ec84ff17bd1eeea9c95070eb61d5c10c82150e8a081c10787530a5214b404c87bb197254bc722953b1c76) (q (ReplayFast.packedGroup 6 0x14ac29683cd09c205646f544e19c26026410c852b040e14a4296927f07d233b40778c45048e00bca7e801d01be01644fe879f08ee1e2a1e6ce1301320864293852b040e2f2c24b8deb07d203bc1e68c4489bb539c04c82190a4e081c29684dd1c4238342988bad088e379c1f480ef079a30fa26ec099089b136410c8527040e14a42968bab17a61134298844708ce37a4a9089fc889b149c2948bd30a562f243a287531c2212dc3678bd684bf026410c85270a56081c6fd8dff1c0237e42988bcb092e37841f480ef079a30e2040c09929ce0864293852b040e147429683f307ca03bc12f8c0d1bf638046fc8c391bc2020406f84dd09b627fc4f889fb0a6614d4225844d093612748f2425f8132086410383f301de0f94296825f1c260aae62282ab1bd5097e04c8219040e0fcc07783e529ce14b404084d9032b383461f82ab1bcd02061f980990432081c07785270a5214b45d58bd313fa119c61e80dd1a9101ee08682ee80d733849c1920c80671c142e185750bdd003670b825f1c6206540198dd5001a539c712806b02a6149c103820f0a52020471d807b0a6232e45e984d91c0a04b421481e8810301ac12f8e31001a00cc6ea94e71c4a054c295852d0866320c2128e05010204b40d684091bde49fc1f48cf1189200bc00e80df18e652f2204c497088e102222ac4bd27e90206641825f1c6206546dc806b0a4e14ac103820f1972078c0dd8080881314ac2968ba884bf00cc6ea8219040e14b41f983e51892385c6f7825f1c7610cc2128c8301de3814155c0df088e27c212fc0331baa00341f28def1c2e06546dc94e71c4a1d343a284fb04be10d42148e450e52381438284471095097e27d80331baa385c1f98c49032a36e410c8207041e320c0f480ef01be07044d44195801a00cc6ea94e71c4a0ec40358153032a38ec03d8cb9025204b407c810d03b635d4641824b0556312400e825f1c620f9470b8def01be00c402c879f0f1601e403b87ba84bf065471d82ab189201ec65c806b02a604b40ed8c830432149c103825f0972385c07783cd81be27fa12fc5270a56097a155c0331baa0034a738e250a4e14ac1f983e9055638c203dc00d00663754a738e2500d6149c295807b1c62057462483e9055737bc24b825f9c2e14c45e541958066375400694e71c4a01ac293852b0a5214b438f851b03be109465c8e171c0a01ec718815d18920fa46f78159892e111c5d4407b8066375403583f31892056c6cf403380d6054c3ab874d04321d14103807b006600940138021190632e4624812d053a0a64137940703ba39146dc87291aae18f41608e3b0e0a551203dc57500f63912040cabb09722afa03dcd9f00f635d4179952280f700340358153040e083c32c867b1be20a7438e8db903d2542a019c00d29ce3894035815310f205648df8833081211546f7800d0a5612d443194e71c4a0ec4294852d00662eac4ac8bc9090202f41e5864f0f1601ec0ca807f01021eea0cac00d29ce3894294852b1792126c03581350a5a2eac1158c110a3a1efc70b844b0a661cf203dc06b0a5214ac5e48135045630443a282070a3a38ec03d87bf111249e48f38b8880f701d40408c83085a3812019c159237e20cc20484551bde0034a738e250066138c204952b00d608ac431878d001a539c71283b11822147470295391a4a092405e807b08fe154c323865107aa35d40ca864f006e1f620cac52b09f613f427f8bd115764d44177810d2a0501ee1d88475055500ce0ac91bf1066102422a8def00d608ac006852b096a20dc453883f0f1a20f4a738e25076230443ab87450a3a14a42968ba9129204d424d8e1700661e2c1e98071032a15442c0825f1c0a54e42118d250ba201dc03d8e450c76320c0fe8baf085a18bc71d84db111d097e0ca806b04560034a738e250762304428e84e109b201e412f8e3b19061efc21b873d22ca3912019c00d29ce3894296852b1752126c23a806b026a252411583b11822147401983cd0fb6138c3df81fd111221dc2e384d90b8238ec29d8e450eca1c6c5d945c78dba304428e8e0509d654e42998d250b8e223a271c4dd09c638ea3ddc7bb1c09182601c858507a51156006852b00d6367c10a87530a5a49fc1f68cf1064a312470b815b005e528465c8467229a553c59c4409801a149c295806b1b3e539c71283b1042a1d4c294852d17a62f2c5d6895d08ee11d41558def24fe0c941958b3e855714a429683cb07921e2c3ed8071081216ec2118e0482b346fc41e87b110660eec00694e71c4a0ec40358c110a4e14ac28e85290a5a38c44678bd317962eb44ae813508ee11d424b80bd055632e40ac95050abe15e43ed84070c12381422a842310b201c404587bf1906063c05242ab919e149c2958e31001a539c7128bcb092e20f43d88527001a01ac0a9812d0a5a14ac6f7927f19e214a45e994e71c4a1d5c10c82ab1c76136470295391a4a0b0ca8a8b04855706b40ee82ab29d9233e718806b0e8a14ac3a984b9097a1b3c5e7487981f203fc0948cb8909714a42968bbd09b210a4702400d801a375442584331c76391c3ab874d0e8a149c2968e17086a3914391863b0dfe2f7c5d9846517c5212e0068dd500d61d14293875310960fcc71886c710f212ec25c8bdc90f3391c0068dd510960fcc71887530e8a1b1c43c8e050e9a) (ReplayFast.packedGroup 6 0x368a246c041006e00343ab87450bc218f424694eb0b9219a4305862b0d4b18b46a446698b8201e42b68d4b238e22a43d794b9014a03740d68c3f00de04b2305c5c100f215b43a282070c16357c15583a71a6e2e342f588a90f5e0da4052460b8b8201e41d7856d0a4e14ac29491c7114622a4453883f0f5e52bc20994b9014a03840d6851b0dea258c5e6847508ee1b748e487930af200a49038de48b931d141038d431c1618b415583a71b5a2e341cc8d8e891b1d5c3a285e10c7a003401b8041091a17166a1862d1a86026410c82071bf214d607984a181c22802246c00d0ada149c29485c1091a1ec445585ef10ce471c37a94e11a6d123603c87570e8a178431e800d297202940d6812d00de123406e84a11a91137e2938529107a20dc3d888a7014a17bc0d6951a894301e42b691c326924742246c56d0a4e30e461e862b2386228c454883f0f5e52bca5c846717b51026a758e2707d20fcc6f984091c6911ee295852d006200bc207cdf324fe33d2155c1df0a4e14a4a94425f8a4e14a438d851b035a02946708079052a34520cac6591be1056611887730742478493c4041995a01046578447195e0264006875704321d14103852d296e325a04fc8a3114a1e343c883d5096e1672040c62b175d01066568037001a32ac02080811952027c2188cbc813f14b4295927f191e0fa460b802f003a4b64658824700f20ebc2e3856d0b82027c44b8c1d195d027e3c5847b0fb5020601b8cad195601e40068571004a46fc04f8cbd0b82020437a8158813f00942b891bf106a1e4441e87b10a5a171c29385290b42065428d81ad013e32bc0dcc46b08d22eb20cac571004a46fc41a87910b8e14b4295927f191e168c350871b19821a9c65a83ed24ae32bc60b815301be537a040c837114e15c42e080810bcd0566656800d0a5a14ac655927f191e091c2e380250ae246fc41d83af0f96191c41b88a7106a1e4404085e70b3a19a43508677198102063168c96808332ac103820f013205640f18195195200340408c1707da01040dc92071982158409bc71f0cf5020601285710a5a14ac655927f191e091c03c83af0b8e301428e802f010246fc6608833106a539c8b4883f0f161e44658825d082604dc08285a30b42526c2e487690c1505666558159195206561f48c17013200343ab82190e8a081c2948431195e03bc65e863b01be18ac5084159801a056403c8571004a46fc419883f082617040ca8cbc837301e4012800d0ae232d48df8833107e103c41a87910b8e1d1429387530a52199c35386c70b3a2fdc2328cae832b32d400687450a4e1d4c294851b0e36330436386a717ad0566296852b195649fc64780790b8e3014293851d0a520fb460b801d04be32a40408571237e3304419883f0a36104c38d82aa810315bc017801d00f246fc419883d106a45a441f87a70f22097412d8413081e01642d185a10d0a030430385c901be1a949938452806f0264006852b040e083c28e852d0102056465b8cad180a079466083af00f215bc0ca8ca9004a46fc419883d106a45a441f87a70f621e4424684b50b8e00dc209855b0b8a17242508cab24fe0fb46478c17005e06e43c5923900b6097409b86a30d521a943dd81688943330465b8ca90ade00948df8833107e01e404c8207041e079425a8037081e111c65740378b8e15bc01291bf1072224c41e87b110661e3403c83af180a14ac28e852909b2137c65883b92406326c125864b0a6a1a8c35287db0b8a101c447886d0f921284252803707a51f26293852b0a5a2ed427f8ab48b8f14ac296857f0afa323c93f8caa8a6b192c3388501014912366608cb7001a1d14293875309190656660800d0e8a149c3a98195091b32d436386a7089b171c5ee84ff158506560ca8cb109b2097a155c5c11979097e65780990432081c294852d07ca0fcc6558c1701de27ca0cac3b300f20ebc29585292406326c92a848d0496158407c801507e6481c60b8cab195e007422380310f1e2104a5841598102026410c82070a5a0564aa194eb04be113415583e507e603bc0ca808102b2550c12f84d9089a1d143a985290d922f5a155d4eb0e8a1d4c29486c70a6a0aac2938bdd0a62383229ac52905563882226c1590102550c12f94eb0f92149c2958529089a14d471c444d81320034353844d1c411f2635094eb0132003410c85270a56081c294852d09aa05e41f280ef0f9238a46278e1d1bea13644f947c98a5214b43548d931b22363426c84471755097e0068e0b0f92097c3548d8e8f931d143a986c884bf026410c85270a56081c296825f1bfe13545ee8df902f203bc962425fa9d612d412f41b9804a06e406d809e8f771f2439e46dd88ee0f2c3c5464f8a5614b42bf857d0c5f336493f8dc48b8f14a45eb4581a4fe0ffa2a9c52b0a5a33a493f8de88a6b38a426c8bd3096e2f22299c52b0a5a33e493f8df4855713645eb415981023804a758e230556009400e8dd1188a0fcc0ac8e2c855739040068099087e53ac7118e0101320864103852d0a66374470981591c5a0fcc1f280ef055514ce29a94eb1c461924271856f1c020ebc8df88330fb6172c2994535849214ce14a8d2089c714ac296857f0afa1386676927f1bd50206040954289bb009405283cd8f624dfa040d4e70102097c26e8e2d1c4605667098079075e))) (q (ReplayFast.packedGroup 6 0x1284004807d09b654e412f857b1a5518460b1941a8af715b401291bf106a1e44a9c86a71a3218ac2d344db801a06542b68025000e1284004807d237e20dc453883d0f6220cc8c283ab09c612d427d95390e8a14743a98529049201dc2e1825f09b6517405088dd19c217ac3ed86c707120cf45ba818d06ce088431286290af6071c308873c89c753ac2b695390ab2191c37c8025237e20cc8c284e30c92194412f8d7f1a5604348e6945c89c715b401291bf106e229c6698e0c80fb53aca9c807d0df21f242718d1a8f9354e4324825f09c634aa37cd4eb0e9a083c6e686490ca237746b582ab06ae54d203ed4eb0ada54e403e859b9a1a193c6e682490b860ec4a608dca80fb15b4a9c802509c6347c03e86a124ae054c0bc91bf183e341441e86a90f4e34aca48805b0cf234440148be684bf026412f44e3804a15b426fd1bf0b8601dc01284de80fb15b404c807d04be34aa246d379247101f61d585270a520f0441c88930ce21bd4380851b03be3422004c4a1001a15b4a9c859b0012348468683ab29d6346c1e08839106a224c3c8848d0c9201f2246c00d0df248e203ec6ff0ce1002612484a1001a15b4a9c94eb09c61be42468dcd076201f445180091a75123600684a129d6138c37c856d0cfe191c2468e290ca20f146bf833d00f51236246867a8df354e4006875b0eae086410a87530a5214b42bc857f0afa14cc246867b0aca19642118013240e336c15f92308cff0eac2e182490df1138e2e182490ada19fc1d586dd09c6388c32486f9a4a20f0233fc5c3049215b46e6864f0df237422cdc4a1001a15b4a9c86a129d619fc2cd8d0d1b9a193c6e88ddd0492170c37cc3b10dfe19248e4459baa7210142cd8d2b0d52341233fc48d0cf9166e01287c90b36170c03b80250ada149c28e85290a5a237426d91bf0dfa1be433f8833107a20dc8c287b1114e517413e8ce128fe334c2f583890a02140c05c862517724c9c9a2459b8b3639023e4c02529d61b74711864909b51b761d5953f1191166e2e186a10ada237426d86f50c8e19da26dc5c3049215b41d591bf106620dc3ed88a70b3617aa250c4a10eae1d343a284250e4618ec21294eb001a15b4a9c8405076e1d5c10c87c92856136c6958e1d0dba170c3158cd30afe362a26dc56d0a4e1474294852d0f9609242e187d9181e383470983b10c921bfc5858bb317be2f648e48be30c0e508c3b784db0af64c9a3ecc56d0c56334c45287910b42138c37f8be28f97348468c86ff0c562f8a3e4c00d0ada54e404c874d0432085429382070ea614a429685610aca1994211810d002604a4095920702a601bc9df80ef08020ba42698325049a1b743e589f70f921aa42e18d048f9737946c88c3d0d52007492147c98a4e14b468b89f70d52363236ecd2b1c3a14cc2e2c5c31a2d128610a82070a5214b42504195800e003410a82070a5214b465e81950ae215bc6ec8e4909431094246867b0cfa15942118017025201bc2698182891b1d343a2872907025184096425f85560a820cac00d04be001ca9c8d29032a000400e8c4d1c3609bc6ad8cf501c218cc23dc2a528f906560068007197a53ac71395391a52092412f85290a5a386c23d8897113e1ebc0ca85bb0846005c67081ad025511ee12f85a10c66356a204c0170255097e295852d0afe15f42074195876246143ed92330ca2192419e8d792a6a392204fc83d0f6251fa03ec5c3230a1f6ca2e86510c920cf46b595351bb90106185880d103900de5fc84ff17fd00266ec8d0d0b86471a003c037008201f4012800729f610c40068d3b013208641038dcb01e618cc2504007803a009400687570e8a18f400480071bb20fcc6264007a9d6009400e800d0eae1d1431e8009013e001c00e80990432081c1f980f31872097c61e409f9b9a0fcc61f4009803a0094a758195001237ec6e68c3f07d2379c6258e0c8013026410c8207000e027c6ff80f304be3842003c56d004a002400180070a56372469d864f0b8218b48e388a3107e1f6c20984751799027e2e2820704320264079856d003a0004293852b0b82097c6a48c3d0c5a0fa48e38de50afa125c04f8bea84bf0074625862b1402038461183e91a7d06567048dd9189a102470d407d808200343ab87450ea612340ca866704be356c31e807d1c6a1b1c353860b17c101f670480791ab601f462680dd08f6343a2e4c7a30f5a028203ec7450ea605e403e425f806e0104218800d032a15bca7580990e9a086410794fb04be37246e68d3b0c9e0ebc324829b1b560a5404b83571a1a09242e5949d0fbe0cfc8b38d6b01ee04348a582e9054a099c66c425f801a15bc12f800d0ade1d5c3a682190e8a081c107829b052a0e9c15f83570dba46fc2e4883d0f6202840708dae8f77111c30445c9801a15bc8df883d0f62172236ec07900ee34522e4c0a1014a0d8c2e4836d0cd32d741648ae48b930d8c1b4860116c1097e6a18079053646fc69b8833107a46143d880a5052a33f41b187ea832b1d5c3a28643091a010401b800d0b9210c40ca8d5f04be34ea0cac037008212342e4800d032a19a412f8e0a8cd319a40cac4311bba0a6c0ca8dab1ad60bcc6c4466980f200342b8825f1c3a46fc070938484bf15c41e6825e8b9300343a282071ab639241558dbd074e1724305c6331c3517266ad8b8d0732) (q (ReplayFast.packedGroup 6 0x14c455f44078a4e14b467184470a622eb21e1ccf90d4e33a207cc01f290900ae01585710aae15bc299856d081e16640048493086a03e421886f9084e37ac6f094e72a961f2a015c02b0b320024249875b023253ec92d8de52a3e056c39e402b8b320024015853325b21f2c1d884930eb6007c07c8557078620f441a87a70f22100c203925702a619e42b087c8880f02f4350923881f314b4295927f02321d6c3ab82150e8a149c10383e50aa605f4671815d14e614c4a8f8ced086218ea015d2d90f960ed43278599001203e4249875b003e212c28e83b1080e1a8435386a30aa6495c0a983e50aae00ac1e14407876a193c333852d0a5649fc249875b017a1d143a98599080e1b1c2d1889f10760f0c1f28556880f02f42d1852d1762149c5ee852917ae259c249875b017a225c44f889d0fb620ec4498407078619c466f855709fa1094676440f8a5614b420745578a5614b43174555821a04aa07cc0ff01fa03e43e586630aa9124e43c855681f314ac29480f901fe124c3e548798a5614b493f8ce310f218cc66448798a5a14ac93f83e919b216640048571004e46fc41a8791017a16823ecc1190011193e29585290c92192c3e592030aa902f62bc857f0afa02f43ad94ff0afe15f405e875b0aaf09bc66d40bd817a12d4027857d0afe08543a282070ea6166439e81830d9e058c3578a768aab14ac29687d8805720cc41e88630f7a1e9c23f84810242063c02f805b044200b40158be9094d02f62cc80090afa15fc39e804f0232496c0ad857d0afe2324299855310f2193c010884b0a9a15542ab85270a5214b4a7392570f961a8407f91bf14e629a45388833107a20d405e87bd0f4e1e44090805b0b4e063c27f802d0ede237a43cc04f0afa15fc2cc83e50e7a21e408c815b24b6379411d951e91931664181800890f31664004484b8a5614b4605927f180d1f666b6927f19991f2e295852d19ca49fc6f347c9a40e00a402d475b8a5614b461a927f18351cf6295852d1b1a49fc66846f98a5614b4a6e467f84920a9407b45c78f4e21220cac5290a5a022c2114009801a00240ca867f0b8e10cc6548571086e32f42168cad195e18ac6c591c28cff00240ca843303ba04b4295852d00de0ff493f82768c17520c1fc44e38ca215f48e441958012001c0ca8c5285bf0b145834195801a08543a2875318ce06541928c5705be1b2464586a905be322c5a1831118c6043409581df060231a216fc2ab229a31a41798c62832b14b4295927f18e2319c0ca8c87001a1d5c3a2820723ce18f41378c5f0c5a15f42b694eb18f20ec460a80312376225c3c683d505be00dc62d8b8d07320a4463442dfa9d631e4294847517a90656693843118d900de124856d28e50026003800d0e9a1d14295820f0a5a00240ca80370dea1c8c39482910532502c62d8c8718be54d42e1856d0c5a318c2f488a3114a45a43c88c6709c6315c93f82df18e1138e2bf82a50622096201bc1950012001c27180368af718b419f82a515d5138e0068757043208543a287530af60c942718c7f190e319c62b86ff0e0a322c634914d0522318c15f8c5b0c7a317c18882a50c5a2b7a271c7530e8a138c367860b02f2166e05a812c89c70a64271867d1c92166c720460b8af609da2cdc7051b8115ee2bd867d0e8a1d4c367867b0ac21964269875b0eae086410a8207041e1d4c0968129002a48c415f8293278115ee2718c8b1c92390438282991b81138e27186ff0e06321c14c8dbc89c731fc71e8701053236d226dc2ed06b100de0048007001a1d5c3a2863d006e136c5f144df82d24a9c1ce40378a4e14a462f8d5b1aa602d401b8d4889b718b430544a19c12136471340378c5600dc5694195996e002465e800718a600343ab874d04321d141038299052602cc6528729192e0afc31e83a70e0a18b45d28b1d058a287a004c00700120a7463b4009800e002414e8c5280130a5414d800d0eae1d3410c8745040e083c1ab8009032a128414e8c5b18d2317c15f80f30c860e9c31984db2a6a318c5008b8d067e0b1457544db840e083c0f48c690e9a1d143938c8b0e0654ba250c43518fd065614e8c6c80130a746934007801a14a429680072a72002421585d1084e108c03884db09423484686829b16de065468444db813200343ab82190e8a149c103820f0a5200946e88dcb1a7603cc321829b01c218cc5088a1703d213fc4d744a18a5214b42e8842300e2109c215800d0942384c6e5829b16de36bc0cac83d0f620652250c5290a5a17442118071084e10ac00684a116de20f43d8947f01c20a6c0528d370382354a250c099040e083c6e8829b1b5607a40e084a101c234ea250c099001a086410385ff1a7603cc31989ae832b07040524009800e00340ca800909be00242508cb5000e54e46498195196e136c66086dd119232a445483f30f5e32bc9058c1689b700340ca8009000e54e464984a1196a02643ab82190e8a081c26d8ca907e618ec6578c1701de18ac06f8a0089b7170c2e3856d09b5137ea9c8c930ada137a250c0072a720024649800d032a15b425084df884a32a401284de8943002465b81950012128226dc0250cfe2374323945e894300343ab87450a4e18ec657862b0a622f6a12fc50100fb140c5e94009801a06542b680072a72128400494eb09c6166c0068007032a) (ReplayFast.packedGroup 6 0x1c8a686c4bd19e134268c9812499eb49e48f0887499e31dcc9a0887499d31e9402c4ce58afe32b2671c6a92271337e370921099b7087c97b4cd984c24ba2053c6850d71028e05380030145334e936853e910718c48984635910622b431a4cc5a27a0c147c54cc1974a19b45d14cbd8cda0cdc85542b7856e188265cc57f0b42225c44f91691076462c8df4cb7804a32c6a6491be995f15fc2d04cad8ae24dea655d235285532a62919200993708ac9a74c9386d64f8206cc22b01b1321e116930085cb15a41724c058d2e3012464c22d1191320e00e94bc98fb15b46694c798ada46ea63bc225280531ce3b892fc8f9f0d943e74ab58b0e2ad2425c22510951a9611786a4894313fc2504c718afe531a636c025237d30de2b68c3698b715d48cc4c578ada470a629c4ff27f5313616593d293e708bc982414b829627ca625c61308c1312634b9432987f0d9ca074c3d8dd2502261dc37726a930e628793e4986b088c99c450b8472142a60fc225266d307628692d687830eac1e040f7849203da43ac77310e9306e2949156824304846784c1583fe082c0794c118afa15fc7d94c0f8ae222ca606c0770b8609f2605c577237d301e0ef812a980b15a48ae801b07be12c25f5d19302552fa620c80c908b92f9e0bc8128977f1a7c9d94bbd8d0a0c6a5ddc375050253525dbc1a109e92ed611c854496c31bac5b04b75841208040f24b618342120c28784f4967317542114ab58b9a15aa508c045043527ce133832491f702ec233844e919f233c46ec8dd01be038c76c48dd9caa038473a48cfa0b63a9c06e8f0891930b141cd91f70b05231e2bf825a913b19741774879845205a2425c4ff0a751f7647d856a8f97088c1168229130d03d625b80f48f932aa408e8a5c8f7b0b64185478786fa484a3adc6170ad51be62838415273e15240ff820309ee1d2c3f446a5859202e423593d1241d19c63b988c688a702ec234860508a5193e12287870a8d18be3a1874b0e45179e3ba86c68aaf1e0498344a1831e103a249c225038d103e11281c8880f0cc41978a7c81eb1dac9f74081911220bc8ee40078056081c107859901ea124ca738407081e31f47108007023202040f28599000e38b40de87570e8a149c296954b157e2acc6ff84271c2218ec2328ac081031d5c3a2852d0b3210942188dff1c6a18ec0408e10881f124ca73802b0eae1d142968599081e12847118425086237ec713863b1c1a02062238080894316643ec85990056124c24b85270a5614b4250843117522f2ca7c8bcd08ca1a9470d44a18b32002407a840f024209bc10a852b040e05f4622815d14dd103e01584070b32103c24b84fb0a4e14ac103820f09422aec0f28119000e2f2c2988c768943125c293852b0bce13fc5e5440f89f6101ca738527040e083c2cc8c79000e06f408c81e5081e3832203c49329ce00ac219855708521d5c3a2852b0a5a166421a863b080e384c7118e011c7a18ac2238497176d101e3ab87450b3218ec293852d0c5e12843278dfb080e3832327c52b092e13645e6862b1bf118be2f387570e8a166431d85270a52389c706862b0a622fd22f3c52b0a52125c5e44557892610cc21494e701ea00ac294852d0b3237fc7168e2109b210d4a7c8e351c2218ac2238bba8aa7196433b453389a619e207ac2190a4e081c29685990012046424983f324b653ec92b85330aa630f461180f50c660f0a2a9c5990012056c6c88219040e34cc07a863301c62802299c219040e29d4a8f91e901ea352452e82cb1325124e090802b04de505a23ad4d9157d10369f7886911790f0e5d78bdb08ce2802090c5990012124c67c81210c8e0f0c205c6a10cf10f0e2058cd90ae200ac2cc8553237e20d43c8944e8243102c66c85990aa615c48df8557107a1ef42938529078604840d6840d08ea146c67643c38056102c66c85990aa615c48df88350f220f0c674815324ae1a84a2744758dea102c66c85990aa615c48df8833092633e441b88a7081a33b423a871b19be466467a440d8926103467c44938606334223ac02b075a02f4a9c842b198a00dc67a440d8056102c66c85990aa615c48df883310c620fc2498ce50aae11d466f84d909021564299840c88eb124c672840b0b3233642a98571237e20cc41f8863107a1ec423a8837114e20d43c880bd085e06546718cf50b76159431585e70b3a1bd4350867688eb155c62b81bd0c5e11d466f462f89b2530c61d4475aa723384662440b892633942ab83c319d200ac294852d07e6306c671801f08ea337c223840b175615b426c8cf5086233b223acce31836046410c8207041e10942148ced03ca315c07781bd2a61102e01883ad017a14ac294852d088e25245d48bab296211d442488410022102c3ee44938a5614a424945578a5614a407f80fd19ca538c6664553804e0022249c3b92406539c66682fd19f10f0e1e1802b078e166425a83f8880f14c43158447177d0f0e2498cdf00560f0c2038cec87870f0c2188cf4878716642498cdf005614ac2f083c329ce3394a7c849719c618ac5e643c3805612d43a287530a5a166436383c3176214ce2238ce2892700ac25a83c70b32124c21283f88927166401583c7096a14cc62b8493000d14ce21483f8892700ac25a83c70b320fe408c8ced0a4e081c107842918ae07940de8ce3081f))))) (q (q (q (ReplayFast.packedGroup 6 0x18b47564eb79d5618c475b5555aa0a552a062c0c508b9541ea838b5d06c62ab2aa9c76b0eda2e726f0c76d1bc155462ba8c84aa9f53a41ba807aa56f292c1988a62991b4adc6464de58eda37926dccdb90c6618c489a554d846208941158a26aa972e941b78aacaa93175c1474f7b82b63deaaa3cb9d0456298a009c01304ce456c026554385f24202aa0cba5155a0d9c5ae553fa1563d2c17e9078a387087c8e181c3026a47bc5ca88270eda520aa9dd2d914ed54c63368a78aa5b052c1724731a7c21cc2553c35d06d20dac553552b823a4e6a7dac57f1f6954a6530821f1555548e05980f0839b0da4a419361039954861508355051d545656582c7151d1ade67a887509f620a431788bf0d6d542e2ba94a0997b0dac65e550984460da4a41936103852a961b4835d15492a1e1b4835d150d541e1b4835d15455416a8282c706d20dac54a550586d20dac56954f98eb21d2c3ab874329f1540e1ac8382810f1d643ab8087010a086aa7fc2d9138953f624484f4a9f70ff420184c907c54ebe26493aea9f3494c1364e21844a3882a76c4c923d953862c3858f04ed537e25b8a6ea6db07fc9b654dd821e0492a6cc017024d53269118676a98f12f45c546b78cce1adaa61c11d043e1d84336945ea983063c0fe4cdf8a3e337c42554618dae14040c794609013202418445398cda1dac29c54bd89fe063c46f54b7897a50e2720c1330d0a08ac3368dd501c63902a4ec86d1059525608e8a98a867087ca19538f9352087c099811d02d227643e082d9271d52163368a049b9704cc3428dcaa907088c1b4839ca8f708bc233853e9c8f0cdc723431982661ef416c8319101151ce2b085650c4151ae44a923c9c4704741b4821f073a20a441687c50fa6388aa30c1c711ab235491e545f82661a149a254398eca04742819408a8670474a4a536386764fac336936281ab0d8c06a542b8ec20894a03528fa51e14eaa0bc3d70955503e20a84f0814f12f411581330ed2375408e8633014e05a2a03c36f280d502610f853b110221fc3e291ef1c47388c0b454078a0619b429cc5390a754e6e61f8367031a4e6a3adc61b0eb5500e19a84dea7f73d743168f5a9f0b3e1c3168f849b5f49746d744df8452137a9fcc2630099467e194919ea7eb4e349f944df823a0da426f53d18e861d449e853e584c209da9e8c5b927a14f861dc83b509554e361dc86630ad522669c6826111314f4e2dc86ce8e63457425846bb899a481235bc6bb0e621ada2a5c23f0a954f4626986cea783043460353b3844a26929cfc50d09ed4e3e4078bbc8a97133c2a55383919648f229cc88110fe22fc44a86b50e6a48f2207c40f0a7148ce258923309554dfe27c820909654dee3368b08868b1b641a25355809e0f1c1fe4709917e22543844d0d86763432384c66d0e114d3e409831aa68b525435a534195ba0b645745339823a388299bc11d15154c9e25e93258ed614fa18cc80f10320c641528344a5234a4429c5207823a0ce425e876b240e346a988c11d06de307c281888110fe1f148f7816703e6124a710c36f1c414c1608e8ac0993708ac29f887f23de047468d8c9b03e603740e15301957e375454c440fa3e2103a97ec5c700b14bde4e889df026636f2384c7090e6a1ad23e3cf0d0d523c42053c7c71186029a96cc11d15854b5e2838542a56f0cec1978b50a5570b5c92452558a060db467a523382921242909c133263d481e0f981c4a40704cc5de478f80b21e843c7520189ee13c40d29244a3bb130493f51cd8ee64adc43a51c3823a470a8e3c683094d470e10f92ab02d146ee409831ca33f0da46ab518b89722f328b2c03119d333a40ab51578d0a0ccc35c46358ede18d429f4fb3854609b27c5d38f02d13e06382870121b5395637b888a9c8f0da467a4e458356068c2484e41897a1dac0b6919f0d6938ee03b855104f938e60a783248987130c3674e358f8a05aa718d1851819389e1bf867c902f161440b4e25840212c270ec22306da22e2121c873104d07be12180f282cb04740b241cb839607bc0e647d18cda1d8c3e887d3117e234c91e870f0e6a38720b7c4fb0e5105ae0b781f102d5388e0f981c69c43140c60f91f10399387631686b29c372e945ce8aad16ba385e3b287ce9c1b49fc8fc82ba9c1713e428d4e09865a2722702cbe1171a0cc45a04df38eda37ca6ffcdff06720cb44c54dff93a60cac4cd4dfb9bf60ce41968a4a9bf72d441958a809bf3298c19c8ba29beb453c864862d218d0b4e463947b05a537ce11493109be314343914def83560d626f4c80b1021347e0638d1e9a771db41148d3a9bcf2e142338b9c9bcb08a46f0c39d1b8e1ae26eecbe11bb329d425e8bda8f2719b45f143a98752300a0ccc1990f25375611584bd0d0a04cc3b5853f1102372e3e28813117e372a6e6d1310c5a44ca6e5cbbd02d20bf435a4dc98f3e01626e2c62d221d36be0968dad9b5e36b26dec2d91779343e3a587431a1d36e6892862d224d36be31986311f1536b67c0862d1efd36ae33383089b3f1d8433686b49b171e743f84d75a2d6096a423c7e7108e47526b6c0212a79355e1188cf09a8720a440994049a774fe4a1c839c9a1b08a46864d298b8654f2693c021005e349665f91be9a3f022415d4d1ba52214fa68cc7a7107a483268ac1691a2307cc0e14d0f8a26) (q (ReplayFast.packedGroup 6 0x4c1c5fc866b085e145c5fc8743260e239e33587511416239c56f8de58c6a4f549814a91866e2792505c0b50e864c1c505846b2b11282e3a193071bca2e34162919f1521239e11788e7141537963a1930729253456abe89ee97f3557c3a18517260e2e8a31ac74b0e860a7414c87248a2f1d0c31a8516956b0ce425e876b023a4aeca03955328122fe427d940e8f670df43d945178cd6557c4c48517016a2ad2688c36516b92ad619c822b097a1dac04c8cf12b2e2ad45054517816a557c4c4822b0cd612f43b58087013227b4aba84df134a27aca0389ef0a2e18048a74707912a1c1a55acab508d62e3255ac22b097a1dac3a5874319362ad49034cf185960b14a848a9095bf4f5c1658ade89bf0b1cabf89af105a047426f83690fa6344228bc22b097a1dac3a58743264e220443f88890f8a47bc417957f0a2e26949038d15156b13ec1ad951294171dacacb94072b29239ea828cf08bfb17f431f466b8cd6239a504c37d07491ece30087b2933f557c50148e7810e557c11d8af891cb021c11d48d58ed6230c5178a551506063428186d911aa31da461c2c908d6288c51a87cf14851ade09693050f2619f47af466f85922b82043c0870cd71d0c31ac2990749161e25a91ad141510be164833715e10f261b790aa82df09c4974413f85960b145488369023a3d2a043c5b72b16557c2db8af911c6161c04c8751234204fc70489ed066e052c0a19303010e01bc4f589b9161e267c4d2816f1412132491288c3030248749c6919d13c604642eb940b08ca1ada0b7c5870b3212dc341833711ce23943a88603044a56443ad856b13c616ec232853f0c6a220443e88bf10a61ac4986866f0cda19ac1e491c8827f557c2db8af90b321d0c0b7806f085e133c941925f030204fca2b442f853a10ba4dac4c926d110be587806f11c61d4421784c9275e48940c083df021e02bc00d46b79c4227ba217c06f11c61d445ca842f0296050c35b899f81564ca492746b7a34212dc34186b9118a20bcac389e50a2f520c163899e885f2e5425b80b50d6d05beaaf85b711c61d44217814b156a05bc217955f0b6e26242cc8751136a2be48d084bb0d0604d428b89eb2b3226e228bc68309764d8cabc957d0a2e26a20b7c751085e052caaf85b711c62c3c0b78ab5ab222ad20b7d55f0b6e262457c842f0b321d440b789b5137227ac25e8683026a56620b7c5b7234216643a8816f0d0626d650482711c71230e30b83d727e905be11584bd0e961d0c35c8de526c6230c1ad957d110a05ba217d55f0b6e262457c85870e86564c587842f2abe16dc4c489e52abe16dc57c9593161e16643a18751136a12d425d8a090be208048db9473053238d4abe8677197926d64da81330d0a46849b1957d0a2e5634abb55938b6e46842cc959b053a564aacdc9eb1392029c05a89a4ab2708ac25e874b0e8626d434295931b964d8c1ad88812afa05be0b7853aab2302bc17240878ea2052c9748143260608fc139808702f60434994812a822b045424849edab2227b419c898eab230cd419b899aa7af56445994e09a7ae38244f653d7866e4f5aaccc0b52865565e5568a8985922a22712ce250be156565d282c915f510be2e68621086e10bc1f58542ab271a141988de0a8cf27244dac9b513a1274e4e9946706760ccc4e449d393da266c19789d2ab230b2456c558f86d60da44d954f3ab0a0b24a795585ab0a2a3a35bd5770d6e2792ac6d4332b0d10be21b842f0a92080c22e51a18eda1da44f54adf858a2b7a4dac2c7136922f63428d9f031a1b6416c91a11179562ea499589960e0b145c65587935e55e44f5538fa71e273268ac21f023a3452ac2cadd29862c62ac1cb1705922ff2ac0c74b0e86477a35bc2c72b0226bc1b486b6ab0355f41639255135d55f64e382c7143d0c6633683189ffb279416389ba9f873ff41528fc2aaf3088cabc55779372267c4da82230d0a55e2abac9b91386267c3b89509823a137c0f99508a8670b1c3b489a528661ae2505ca07141655ec25b8994a283270c4cf80a713692e565798a09941226f2587cb0f22812bce57982c9058a2e5258dc2c91bb12c3e58d82cb2af92bce57982cb161d4506abb8a16974726ec4f282c7140128264f382c714112c6e5ce82c516292be6aba8af917460b1458d4af9a2822be2abad575143928fe52582c9146528de5408a410592266a4c4ca3f146e263c1638988aaff27aca4189aeaafb0b2457a4a3f94c626641628a3eaaf728f453d82c9132d55e61b48de0aaef270416389e8aaeb45044f64b1189722c42586c4bd09762c32503c153140d55ce0a9930505961f22ab8c3db009955be8f3956d84020c927bdcea71ef6430aab5cbfd1806140c56855699432288428189b09627283c5fa82c916254dfe3a5875126fd559e8658f53060a427aab2c18d081d558e16c939aaac31d845d0555f80da548aaaec36316bd51f601c947caaa750ac5e34319823a1b6418c54f395962ffca618b4a8a2f1d2c3a1851729e5551e14380969c6b1d2c3a186790e49388e3a587430e5213ecaa9804f1c462e74aa38aad0a76047471a88809c4713ecaa98e2309f6013c93c88810f8a4c140b5555b84de0c92aa4c0912a9144ee318913aaab31db41ce551595562d6c1b38ba09c47388ca8a55578b1a0f8a879d0f30c5a43c275bceb70c66) (ReplayFast.packedGroup 6 0x5652020d2f50081091677680dd1d0507ee1b789ee810f00e412e40418e8601048fd808703f6562210ec36b1a2107ee3a191fb292505a61c0874b0e861464a8940878082557c3a191fb17450106aaf874b0e861d44043813f074a479c949835b06e20df410e81ff04020c8c16b919d02d2010451b957b0ed6235446180e1145e29543e78a82808301040fd824505922b4c5518acb0cda1b6425e929909f613f427a8ac6848b2a3c54a8339097a14e427d84fd09ea2a320fdd3c515a101060fd8041023a09145bb8bff2736518427d84f51625091619c876b097a326c0708467156901061648339023a091458c8ae90cda010461f424586721da425e846b193507eeac1811d03f62df42e68c0283f70b243b7846b15da1f3c58f41698b0e05a451b8987131a2674abd866d0db2140c94c4169848a05a40fd8a1f03ee285a122c9b1136626b419c853909f613f427a89aa83f705a43b48339023a07ec27d84f5048a286ca308a0e848b50e427f8a1483f7502450d939b13b905a64f08a212ad254aa09fd58b11cd029e14f89a506ce275a043d55f0c06021c1ad813f06e20df40b48245014e28fc1c58685065a0c645178a5515060b6436c876103f50c6619687690592230c5118a35117a290cabd82d90db212d461f864f103213ec9c140a7814e2d041648ada83ef0ce4a5b40a78c060e2c1998685014e0c645698aa30ec20b6436c92031022204c40d888d03ee0d1a18ccb6d023a04cc1998318814f0b2454582c90666089c1d480a7023a530c33684b50cd2193c27d87d1038e0634573466986662ba49a087bd1bd2480a1d4c13306662bbc08e831985b2063406a92030e7253144084245946e09143378b50848b089c1cb831905922b441d48b7d1806047412282d90b9b55ac9cd431982660cac5768a93163e0b6408e8c3f01aa207439d934e82d3180c6ff8a0302d226644c58987131a26743b4838b0d0a0b6436c81fb987e207440d8813112207ec5de4169939a280c6ff8169135e270c4ef8319143d05a65018dff02d212d425e85cd0c9e28144d484fb043e04743e881c7031a27622e6ca1b13ba26b418c89c082d3280c6ff938e827f021c1ad955f15f2262455888e70d6e0ddc0b484b5097a2c3c289813e82d3089c09983330b9a565c08e81690f82203c90182d90cd11ade473955f13122be4558833329261ada09fc7430a85021eaaf808724322be44c48ab106661ccc3e1812d027e2e323e1d21929251cceaaf9219156204cc57c833307161d2c8d0891b0e6655fc4f589af138620a44128369102634ec6c1920325ee0a9c3cd82d7030e0d52399d55f24323ff22e6c685066637842cc8133066637cc69d804f061b093413b40878e86021c1d28a44810f2bec56f955f0e86021c587957b074e08042e68b9b15962c545a5838d01721a140998dd9023a1d0c1d381ff044e53cc5c281692b021f0c3e2866710164d14186873303621ee2043d55f0e86021c1d2898895ff499c2b540878e860e9457d84bd15be021caaf8ab11baa3904916846b15e618047114afbaabe1d0c1d28af895bf557c4ff899f2abe37fc3a183a50ed62624aa68ab1228212f434281331baa372c414957f0c6650ca2e6d57b0b9a0b246ee8ade8b9b17343a88afb096a2c6c5864afb8c02561256fc60129e52ac656f9466955b3c7c1528f2a94130d8c1b28ab091cb0da41ae89a28a2f1db4ab044df817602e457f42b386de51820e6c11d03990a7e1b0836d1345021e4728bf9016a1d0c0438a09010e0a7c14c9218853f137c04382b32abe0a7cabd44df810e557c1598aac810f1d0caaf82b30a2e021c04c874b161e262458e8afb2abe0acc3a18517163a137c5874b1daabe26241598b0f0e86145c04c88e7044e524caaa8af3163a12d42a185072ae62b04a308bd4963b2c745c64cdb8c6618c489e4cc18cda1d841168337287e371c9f74bf9aabe1d0c98382b325022c3a5cdc2c916092e165cd8acb169604740998b8502d21ccc3e080d5101e2ddc955920297371da41648a8f15ba2e16099811d0e961d0ca2f81690cce1f04393880f09f6480c17d8cda95f7144c61e86010e520d6c57d8339163a565c08e8b8516ba06348e184c10a852e1608e8dae963b0ce43b68cf09637499c8db862089bf02643a589ed0a2630f430087291a1e0d6c33384df15f712d42a144df9312246c8d0957509be26944eb811d031a4e5c0e1491b8452087c4d248bd9446290c51a88bd14650a7eaaf82b30a2e0a7c58d8b04853f0acc057955f0a2e0ce404386b70e861d44164958512362a3c8ad811d074a54b4191829f06e201ec9fd4af3ab2a0b1458e4aada52627fa505c11d2ac5239eaaf8ba289bf1f2c26f48e3a18e1a9c865466ba18644a435491248a2f2be428b92932b05145e9498a18885f2bec1b28ae485bf08c429f42b391ca02d45fc955f0e86145c98388e30ea22bcc159846b08ce02bc16f8b850eb654b45058b3285672bcc5fc822f0e86145c983866b0ed614bc30187510a7e10bc43e91f511ce0cdc1968aad15ee2b7c05c92e9049a0acc6f282790532565470d954b1982140c94c86d729aa2e6a473cbf90e86145c9838af311cd37963a88de495e72fe43a18517260e19ac04387590e961d4425a84b700de2bcca708277243a4ebc0a2922505320a4c1ab83df233a48c2217c7430a2e))) (q (ReplayFast.packedGroup 6 0x3843188a008d1738043458e3d07ce37ac70984470eae1d142968d530c8218c45d7468b886a0f9c6f58e13088e0864103852d18fe03cc1fa868b1889531e12494c580ee1e2aa61c32b156152de06e8c9aa9374e1445944e18a5614b4017803109c11c263b38337117220a438488269aeb1924240480f9aea09f2404c551230a09f21d4c32d05b21b643368809101e20641d447398e722072a49c503044a4a628f0cfe523c2288aa3ec20123cd51c634984aa8c3b0e5430e875c8a131424322540b8a1a19f20d4c1a92815519e2638678a73b4e7438554618e2a19f2a2fc06f080550ce8da81152359506612083a2a81310541eb930aa72b06ac8cd848f2729501e0d593958de60d520e6c33503994b5e34984c7236d4aee1eb93f4a4070edc9ca43e187c2480c95d92d7280e4aec90183e10e821cfc9f094190a8a07fc10084f709ea499c2419408a833480c28392baa40f1d0c3a09206a80f14942918ba925761be490152bba80e148c28f94192576501c1f085230a3e50ca95dd40724060f84291851f07724aeca0385230a3e506295dd2bb179550ce9fa8bcaa8330f5c5e5540f87ae26d43a8845aa577120c95d540b834a006aa04c41b0ad5501e292851f17594aee3ad845b08c2108410892bb0ad54fd625684ab04221d4423053c5a6c20e72901d3f507c24f14292852124060f5c5d553fb8ef2144c2a152038a4a14849018201040612c43a884611755480e2f887410e8612c490193faa72b105c2b5537f88b611743a8821109654c2e22d845d0e964e528cdc1ab2615455e28684f087c35024a0383e128152ef68ab919b17790f8629285210a3e2eb45e9896107ae0f849bf84830eb5502ea0485230a3e2f2aa04c4c127ea130437c85250a462ea21f0c45b0fd212a41f0820b09f21bbe37586ef0ad5501ea0384150a4650242928ba8a813501c20a85250a3e13045d65407a80e4fd21e8c84507a1501e290851f09822f4a9fdc5250a422eaa9fac5210a462f229ecc77f0a854f5e3bc8542909b216c426463b8efa18ea363c77d0d261b1a437c86310dd03e642487a701f14f3e087801a95ff0ecc57f53c58a42147c5e953afa30a01fc13f81910f154e5e35785a69b5f14646d7538f8ef60e929c6c01504ce0ba29b4c5c108254d8e00e8058a69f15fc0178833293645a49e7534b89963caa9a2c50306da27ca9a0c77f24bd1fce12487f2a39b08c48e653278ce61d6a986c3930d2a1d7297bc23f0a894b0e3a18460a287450c13652bb8d3612c2959c65d05d54abe4b7866d12d1196e32f865b0eb94aae238885d90ba20da954c6550ca61d7294fc0c1253d36661b684929b2f36646cb821aa54f1a44347856aa54b18142348636a5230a549c851c7845a471a35cc68309761ae2903c3d7236e480e1088460a34f52e48d394aea38f4b0c07351c38d2a3362511c2cb1445467e09a84bb238d46469538a22a31716b48f551418dce1b8c3a484c724660f748f54fe58ede3f92894c7750e453ff61eb93de9fcb08bc235853e9f2f17b49a480a28bcf19cc2f34f2b8d2612c202fc48909f1017602f800100b93c7e3bf84cd0a852e8eac58ba28ba317442114e418b221d7271cc32d156138d691081e49c47048c1ca927d043606749944e2180c64fe270dc36506d62d5a703c22d073d3156292838d0c1a31541584de9828605ea6f2c5151769376628a82391b97133c2a24dc788d250da6d7c3810c021caa6c1c36b0ece46449f5431990522094409881906320c6a69dc74b0e7e18f22d5c74b0e7e16ac31e4d11816a07aa687d147205916a62d491ea8b5716ac8f54cf1800e0032674c23f09a21dfc2f84cd38b6a1df43214c9b806218b42b68ce8989306f40e08f3298730d84569481190225452605c76f0eca2e925fcc57118d90ade2eb82b68a2f1dac28b491b844e246a5dec33324052e160108c0a8d3f1a7c71c4b4782923122592c6ef18712c761bc93d88933148424c4b1b896e506258ac76b0a752c4e8d983bc813f009404f91be95f7270435586af20e9235646a8bdc95e70f5c5df4ac7958e2f6a576cb8b155213fc5c44adfa54e0e6a563d18b14e92ad60998135168d1fce2e587f301ed285650a8b9e952b1dbc95286368b1f4fcc26a42b78b1e0ada549c5c10b863f92547c22b2521270e96388b713852a3604194709507092c07e8083255d29562bb88d690cb2194703440f844a103a521d1590305198e018802f1f2d045633181149037170c03b934b01411f3e40d87ce947f0894ab24a378ee24acc9644a358666517a517cb8f298e29723e7d54d2a51101e20387cf06762922249c18f09fe124a511c771074128565c984bb14c127be0c7818d1649270e3b886369383407483486a920d926ae3b792a891cf08c43b9853f23c24afa46acbcf097229da461c8b7258d115622a94df14e522f61da83b307fd22361da83b307f5206eaa68229044628b2408c81106c20db4550481196f60d7c567480b8dae063c28084e883df02cc0f747d1821e19923e7c40716991f0e2c2947c8e7719b45c882c516151ce640687bc8e673a3406e8ef481eb1dac25b8cd301e91ade2db82768cdf01bc13b4041a5ea0102334c2090422025c8ac45cd853e54141b79596808301043a19307027d161e3ac87570bae0a3caa4808d04350ea65de831983e60d1a14fcaf30596) (q (ReplayFast.packedGroup 6 0x195c276849095df134c62248658176088c1c38525144653c441694c110c92b8e11f814328952b5e34a92e890cb20ac456882d10ae1ed41658771045a4a9430280bb0ada114407285c1013617bc8b893688e1f0dbc336870e8fd70d7c96447218bde45bc3f545e9831a0d9c0e442558aca19ea07ec8651b620a6463d82551c660a4468e81071a9a0a94606918511461fc43d78cc301fa3384673801d1c5e09d4620425590ca0a6c6d840fd90ca36c41c8838f035a0e0c07e86011c6503f612a88651b6206b471580fd1862084c1028299052231ec68e81bd15ae32cc2b68e2f025a0fd40c14255871e21946d88391035a0e0c37a81070e421c7c7198e370ae62b8c63d8aef198617a445191850522095468e4d6f854a3032661c391072a170c2e08d1d28ee37f2577c1ad071e0e444328db107061c847198e0f0c623532571d50910cb2b8c4328cb305f231bc6b74ae390ca2b8c659486587220e4c9da8d6f10ca0bec71b486586b6084c102886515de512c0964aef840a0834433c0b503d1219607e8c310426085c102820d071e10c42198e3318f621942b68e2f04ea16e462091f31b2e060ca3789ec90cb03f461884311c6610946fe85c1075e383c2198c7b25ea0e441c788650dea14648cc9173025a541c454846902a601bc3ce805d1881219608382470cf619f432386a10b7238bc2bf947481fb219465980fd1c660a6c6d888671ade31bc571c3051c6d219e07e8e330536219465982f91b612196432809901fa38cc14a8d1d020e0e44102820d072a0e3c14d8c591b6235bc19f8d4d054a2b9417d8a8706d638dc0f4871b15dd219607e8e33053a31ea129c6570cf503f61c8839310ce38dc07e8cc71add03f61098217040a083407e829904a636c207ecc7b004a03f468e85750bc221940d682a115af041c1c8838f07061bd46f18d4d11460a947184865820e33843d4918504ab519460640fd81fa36c41098217040a0834129c2f31b2d03f61ca839128ee219c71b85e107760a5c07e8cc30e3e110207ec8671c6e0e541c894771bfa041c123829710ca32cc2e0857501fa494470f8657040a083409b81e481fb0e541c8947710ca32cc07e829718f60d6c4338e370bc20eec08384410e3e330c571825504a62b5a571c395072251dc6fe8079004a15d41d58107048e4e0256bc4fb07220e4c1ca838f15ae2b8c56c85150db22b74118929899870e441c7838290cb37f44338e370e9e083470a84f71c56496470f84d910c9219e4338d1d198632cc18282911b61330e62c8d6f0426085c102820d05ee365a433d1811986219c70f518199660bf4a828d6e9987330c6b7918118f60beca845181821e330c6b786dd078a38ac19f8c071b61219ea828d6f0c9615d408381052a2a46fc1e08c7b1a9a0a948c091851146219aa8ac5c30aea0eac0838247106620dc8c287db114e219c63d8077181a094c012878a90cf170c4339509853236c2a82c5c30aea0eac083824718b2330c6288cb31c3e009403b83c101fe1924419878b230a1f6c1298c0ca9e70df41d3531b905a215c234860501764c6c05d8469105a20ac3da88ad01ca4a9404c85e1087d538616c9078a9bf33c495453478a564d1a946c2cb08d2270a0f7c0c303dd4a2e8c98129025605cc946525187564a2c3289250a9472c741aa86ed0cf54ec67e48fff067e4042951cc8d150145ee1c581330f7d38f63b3818f0a0245ea6e3c0bb1b8d37ae6f58a751ba229dc716c5b5047537ae6e88a771bd61aec5394e138e6a0d1a6f5d55f132611ac6f58dd114ee38063c083a49bd7366c514837d06e229e470b8a509bb71e141d24dd788ce307a6e8cdd314f24a4c350955f1326366c514867d2a620dbc6e88a5126ba0dc451c83a520721e141648a749ba70df49c74dd19b3628a41b18a730d42557c4c9866d0db2385ca49846b25ea37726e1c5610cf536d605892149b530d941d44d9b846e4ec26c3c6950d9d35a616486071aa71dbc7f2846b254534e608a93f29a4316d431f4d0b8b5e15aa653c43b0ba2110a1e6c3cd014531fe19b836b0cda0c2a63ac695064531ae9a981e29893133c622c06f030130c6083839107260e5469c8ca71a1631146188c6b18a235a414c8c7f1b5130c66538d0b1892375c69c8c45181a1fb43f18107102e370c6538d0b1892375c69c8c45181a461445185c319ce374c1f78ca71a1631246eb8d39188a30343f887af294602646188c7519db03740504ca7852236a46538d69052236a41798d869893312469c82951a1631146768d69194f31bc62c8ddb060a329a676c10707220e4c1ca8c7f867e2b5c1888d8698930a6c6d44c45820e0a94685468ba3262fac09481d302e11846114822d132d14d66248ebb037e3b4a0cac1950871138670984e1001a354c31987570e8a190c3ec874d040e083c29a8293053236d41ab83a703ce541a29ace1309c200346a986330eae1d143218219040e14d463f44e19aa6184471684e107ee3112270ce1319da31fc07084e10d1620f43d393628d171a2c6e88ced18fe00941df4ced9a420a7471e46119c021a2c6e8827119da18446cd4d218d16374470985751bd631fc6a9863129be20dc4538293237a3482a6fc68b1ba215d44598e0184ea31126f5c68b0bc20264221468b9c261d5c10c8745040e1a2c214842718fe38f46a980f30c82) (ReplayFast.packedGroup 6 0x1b2a043c585010d17a636482418e921c9211ac3b5076e031206ac3b5076e184a061c0d5046a17a44a0824123d225a400c80c3024a4d7436888990f0d1b4695785690cee4d74498856900324d7417788990fba1b4448047dd823a3d2416c89228f0f241448a8da91205030e0619307283a01a43a18297258117a606a8787128108d606a82351b6903564a080d51b3624322b1c22f1529049e11b91e881ab250409388ed09f6118c1da83b9044217a49ae856301aa1f7444c8921123e149405d8365023a0e240c686d9038e1f343e9879b11a604bc09a923d124a24ac34984b28fbb226449640d58ac64d744768463003215a418782f102a606b43ee89551276149406a47dd8fba24c240ac5b911791f7611084fb1415158e9ae88ed08c6158c05d8955125e23dc2ab87dd1b52254a2b1d35d11da158c3ee889911e51f762b4801905de248c2b3c23d02865194191456388c6159c9ae83b70772158c0c3818f031a24d447a84f90e7e4c1a2b3c3b50772147c2918525129e23dc4a684c52aa5158e9ae822108c6208444488c50ac6155c2b3812f02761f74483855711e20d9c1d4897f1bae254a3eec3b5077224ec49c8933065a1a146cf84b50959159e1c581fd102a207c49888fd130a0cb46de45638716088448088f506ce158c0fe881f11f9158e2b485670ac60ed41dc812f02761f742598693075223fa410c38b26ba088423187bf025e04ec4104907920255344bb48f18aae04ec097921906b623c449983a912e923c61da83b9098a12b2410c821121e241c47888fd11e923c61da83b926464c1c4788972921f0ed41dc890112ee23c49834907920e23dc47a84671c2d241e1da83b9285e4c1c48387410966385c49948f18e8212ca2f4c9410bd225042c9935d024e144c47684fb08c6252c4b0893101760e240c6896514ba54ac3b7952911bd049e09388ec8c2b047458d41279282185409347858f0a25fc3b789828f0b1da43b5897c8da336a4479461580320deca0e81291a21049e4a09515024e23c22f4c7850bfe1b42093d293113208849ae809908c6244409385e9125e247c05d86151ba624ea30ac51f183e21fc44491ef0c2a0d6ca0e956b11ea24d40c7917a8c2b31dc25095648bd3118c488935d003215a444c82f10442063470b83630bd213fc25092bd0f9a47bc40c887f277214f4494876b0c2a17fca16892a8bd3147c1db83b91ba624b406a897b260e1cfc2784127913208849ae8099126e249c0938981121e17a43e6881911fb0b6461f412780320edc1dc95690b260df4093897911fa04741b18f6c92230ecc1db84390bfe241c4be8469129d241e233846b12a123c69ae8463120e241444c89031226244423388f09227486435d835b06fa244c1d4891491e34d7400c856911320bc44818905122255cc48985571ba623c448a832b05b2243c83f55739baa23c42c98da9122937561998dd4aad70edc1dc93a909e207fc39f83a6aad30edc1dc94beaacb24d40c393a881ab0b6448a801912020494099811d06560354797490fa6ba2264ab28911120a240c27e8da9121e244c9d481ff23d15596280850312f224dc49393a91b5207fc8f4897eaac324342818960aaab1e2c3cf805aaaa70514256554d876a0ee4aa5c145099212b2aa4c4cd27f5455e1db83b90dce455a231c61f076a0edc06784628c27184c22d554783424ea2aa0c90d2a6702d4a8a5505876a0edc05c80bb2a0954a625e84b92a5225a43498956aa570ed41dc8133026a5422a94c4b509724f844ab472d819e1cb2a8ac3b3076e10eaa84c92327e6255aa82c94b0e5a24627b6cf651eda13647b454cbaa6646740898644a9871a54191820123d153060c682250ed612dc425888110fa21fc45f881923de476c0e382f505fa4fba363c5b3098e1b1aa5bc23327d113be94e848089231d74277849090bb217423744918cb61242a54c1a72a8d45c61da83dd295245c20fbc36f03ed51be2fc856aa8cb1d048f353ff8e7e19929c2c7750d9d30e6aa08c3915460db45bf4c3986be30e29c0c2030e860afa992c50d0c894a9612a8422a533005c0945147829245c289ac6cf0eea19ea889c7510e861b3a6e2c6730ad5361e6c386331b89361e88686312225338e671913494cf11ac70b4a638f02361a527ca6706ca293a525ca4b06560ca453150f397fa2d2c5ff8b779b522dda570c32b15c12cce8a390f29497292c19a8b328b23164434983e2918f15c42bf94ca84fb0a942e188c7001609f233fc67f1fe1164e1be8592a4b30a840ef8442a4a30f040129384a3e7530c4c44df99bf2466619a833714ed46061f1855f084545c634984aea2df0384a3f4d1d8aca3472243c3b507ba05242434cb98ae232e2243c4af090e15aa71bc5710afe32c23bbc7770c850f362b880e1079938ce070847094bb37ac52e4e318e821d44321454f81c2009403b80a10f521ec48c2883d04fa153c8df4a6d88ce29b2717d19d236938ae0a28693099612ba70fc22509fe14f2707c519088537f61179324891b12346074de989da04526d8ce9f01ba40e26a6c23d1bd1347614288d899870d9416c93b927fe2712609c57f182532ce0b1949098f700bc66b42cf8fda200416842598c5a15fc2b68d6f054a1fb43f18791100209642cf8331059d171e00e94b688fb171ca4843d18062125c1e8847c9883)))) (q (q (ReplayFast.packedGroup 6 0x49f24abc339260125561129310839b08a40e649538d3254b24a8c36f2871253e10f9338929b0e2c654494b89fa324a172c69905c925061ae8a0892770334ab84939a542383249bc4430a1e108a499d1bb105124c660a941e925f1de499e4923a57e47dc158492186ba248213dc34704f60d22490c32929c1178e2f187da92331a0c445491586420c7c3a08201074d09ee13d8316922705149a5490f857624363a1820323cd241e05d91c692031454477486f845a21ba47fc3611c0d23e62d991d291e3140447848f786420c7c3a0947c8637384c18d48ed897a14e246fc0190efa16cc93a48bd8972248243cc6bf0d861d723fac0310b0a11ea3c3c571007251642d084650f0e221a3eec6910b2d15a601380ff0fea46fa29ac53524ed0ede77b90ef037a3d9a1dac225044608844f443b386d60da456240c582b6057c73a40b18452464443c40198fba02c426689610fba02c41d983b509a603141db83fd009e00621dbc5b9016103162b483b5076e119423588ed018a252a00cc8f90ad21dbc00c88bd2a564c7a40ac77d19d502063b980808ad34bd44b240198162006426988148033006447c41f18efa16d436440d58b7209da00cc0b101aa15a400c833512821e048f3820105de31d40f840d5866a0352468c2c5253d20863bf84cd27a51e1626694128d6b0e1c0c791fe87731a5419243738eca14ea0f8c32b12450356058894101871e041b883a48163030c48680c301621464aa040c383e224c41dc83b72336030c4b4837306760e1c0d680d50ed622f44ad952b0d6a52f444089130f8a23b49f88463809e548a061c3b9076e466c4b480d50ed60dcc45e80c308c6256ca958919297a02e4060893681ab03544b04373816224bc058915701aa0dcc4ad890d09fe258235ac0d512d222f44ad890d109625821b9c0b101aa25a445e86b5121a23e44b083731c8e25021b9c23d0ef60dcc1d346b583e224c229bc373271d08d60108d2481ab23fc058c1f112d20edc1dc8933126225bc8cd876112b6148436b84630162252c06a853712c102c64b783b9076e07c4498919b12b6148429b846312de0ee41db81f11262466c4ad86d70a4225a43b08933016222f44b084fd046a21f4444882f1116183448c89250185118e1c3838d104102c60f8896907660edc1dc83e1126624c44b7919b0ec2256c36b86b512c2118c4a58467016223b428d80b30875118e23180d5071a2462058c3b70766119c23288ed12ca02c42ff843c8d6b25bc1f0853791a224341dc83b703e224c48cd895b031e140436b89690ec224cc45e83b3076a14dc47c952b043e1ad44a587851232030c1b6833b1bc24d7c6f94785871a23da35ac21f2a560ed41db846308ba246405b838d11bd14de2678900875308ac51a42358ed614da0f8c1f111a20ea448641f1875224344b081f12a8e1e144b4895b09fa08d46d4892283e313ec4b487850ec21b641c488bd0a1e08d40f8893312c2248c28f86b501aa030c4a0894b1232183444788850a7608acaa68dd08d6b0d841988cf483e308d448a89690f0a1d8436c8389117a24cc4b0895b12ae248c06a8197129607c4416888f0c1a246406183610d6908d64b487850ec21b641c488bd076a0ee49f98915126625844ad8957032e03544a581f1103e223c306891901860d841a48279272107c6442886d104614ec29b92db03e2111c25340d5917a118c11a80d5123223b44b28fe50c0e48423c2c78512dd23461d983b70a2a02d421d46b5866221d21d4c78512de06b41db83b9075213ecab0850112b64ea427881ff0e7e15221d4c36712d21d8436c8785067a22f42b480191266241c47c92af05de1c2c1d488d1124622fc35a83370ace2502483c93306ce25a43b086d9031a0e2410f952b120e2464292894b11be08d405c88ec91bf22f41da83b70772237c4b086f926fe116c48a860323c9149629288f6920f54ac10f8969117a118c061894b067633d4487852512c220b40fe81ef120d24de4a5823511d91e168ab8784926b0cec1148a22926725a41da83b912691e163c288ff87660edc289860108711e1697a896512b625843c288ff11da08d44998605129524ce3c28969076a0ee449989358d061a14a844933871222f466f890d125f1464a9948ff8dc214841c48969117a3f9443e892f0d0623fa497c8bd1fca21f42908969076a0ee44ab93f312461a1447fc88b0c0a181c47f894a925b4624a4c492b823a124a040c08105bd24a61158d1a924f0d8c27f94c090971dac425492586d60cdc43a4921826a21e248fc22f25292456291852112e1243e19d8e1c8fab0d9c3ea48f78c1a37da383c70710fd23163bd94f290df181494644bf897e125c082865110de11fa45ec8bd096a23dc4878957118a54a447c490f896e25a240ac06f102922f64b0890f096a0ed41dc88bc922702dca8249118ee20b1c31c490f896a2404487896911ef12d447b490f897623e2483c0bb11d924061d983b5120124161b693cb26c24faa481c7812509240603783fa91ff118c48c48fd99ba381a24cc387093220b461a48f787660ed42dc83f891eb063c9e548f38446063c0e348f18dae1d9c38548c5876a0ee4aa948bd92ae4f842568741040217c2446c6950641208606189188fbb223413a83b3076a0fe23c3d1cf237d1b462ba85eb236622ca309c7490e7e) (q (ReplayFast.packedGroup 6 0x1cf40bf86cf2a191cf6006824d108a248c6b3873d05220a6c6808d2f04b235e2491c06909c21d4c10a83250eae1d3410786590cf60bac38f83570512006413b83ed0fb9211603484e1243619e432c8d668e7b359c14c8c628ad316241f1452d892e097c42294488a3b086410380b301d90b0e1958b3084bf125c8ea419581be526a0bed369001e35d2034c1950fb201a4037925a81532a6459e84ff167d01a6054851d032a33c41268753042a0c9403489230656525400440a9832a05f400680bd0152149c2958d890ae2097c26a86a11b49097e0a98195001a02a46c485710a3a539c6c980090ad206fc0de8d850532319a0bec51d032a02a412f852d05861474054819504be14b410a8219040e083c6cb817d00de248a0bec25f067205f2296c219042a149c2958207041e060c22a8dcf1b2e1cf462142c38a4e14ac037845484bf06543a287530d9d0656054825f058618040ca42c38a52149c0348745040e479c57685b9058511362d8856a85870b0c33c851c8587147412f8219042a149c2958207041e19cc0be83371b2e512c22a417d80d2149c22640a9842a02a410382c30a5a05f44918219041e305c6218cb502b6365a60bcc7f1942058c60b4c7f82ba057c615492380d25442433c11d157d20767238bac8a5b1d5c1fa825f0eee0b0c0548219042a1d14293852b040e083c3a9852d02fe1b3c22a8d971c22547c036833913ed0b0e16183f50fb10b0e16180a9042a081c0c145c5957612dc56142c380d204b2054c3f10fb2097c27d874d0e8a544c10c851d07e6081c1f283f119e2093470e8215041e539c40e925727aa045c00d80a90eae097c3bb800d09f61c7414c843f2a720b0c2c98ba31ab633f46a485c51a7d207628e83f307ca0fc4678824d1c3a1d5c3a9859729ce097c03484fb0e9a1d1433984d3003204b42fb8729103a0a6421f481d8ea60854192820f083e006c08b837705d5065628e84fb0d8a19e42b2819508851cf60068cf10dc34d3c607451d8e8a1d3427d825f0a3a1c8a12fc06904be54ba28ec06904be1804a97425f80d2149c294825f29ae2afa12fc5270a52097a225c46717010c6610a82070d8a495c1fb817a83e3019400d406990ce0d6c27d85270a56081c294806917a62f249df837b07022da45c48bd9046250ec59e85270a522f4c2968bab042a1d4c192824d04c22c0c060860d12460b1416392f52abe2802034c86706b613ec10c82150e8a149c2958207041e1d4c225851d0e7a2f4405a93bf06f607945b88b910dc208c43b98319168a207419a8337064629e45f295350d96336403481f1096a2e8c8a088e6903b2e442958bd10ee61b841188319168a08543a98875104a20649cc91da8fef12dc5f2473d8702219a28ec38117bd112e433835b09f6149c2958207041e14b427e86d7175a2f2c05a93bf06f607945b58b8b023253ac3b387f719862cfc40e824d1b220e2410a851d0ea6364c191873d05ae112c24d93fd23b5207610a85270ea60c9c16b91db103a2064406882518fe4fac5ee8ad714e51fde2968527175a086410a8753066a0ca45398b3f06460c9466c806905ae093458289ff23b61fdc468486789f6081c1078866a28314b48a084fd1766119c50251418a5214b44fe846717550c66346832905b20c641ce49c3858e270a494c13512512a1e1638a869edb0d8467a4e758972536a723c46708d22f6a720c22b023a140c9e64e3d947212f45844e23a7aa04348a68ad7025124b6496945288ff03fc23f4ded9bda05242564e21830e1b4c1ac4df18dce37c2457c7a919c122a63b891c690b31dfc92e47fd882a10fa072c22f01c91ede3b786388a3f08bc05c82c90ede147c303885910a61ff43db88af242e0ac407380e5278e18e4017801d0b8615b42f788a3115246148b4879d0f5e5174a56805b19c206348bd4e1d842a086402648d58dd612245db445588aa2352508c0491421384e3b792ca835706ac3799415091e0d52706c23324c2078a39cc739277137de066801a9be711ac11792969bdb12ac5df869705d90b3e1678c0c9bc3527c1e94dd78dae13f4445887d06e503be3a887430d9102a605480ee9ba30e040f54847908e021a2d3c63301c601743d388a10b4b169c2a685a49b8b007c6f6458d8b1a390200cc0191b89372e00c946e9b7b00649d54d1d803234726dac019279d342e00c8d0a8ddf006437741a9803206a2635c01918d516ae00c85aa9b3f00649a94d258032462a68dc019228116a600c85a899d700649534cdf8032388a66ec019261d32ae00c9326948700645214669803219a2654c01926b1004e00c80128eb700643ad4a138032284a649c019195531de00c9328982b006491a403d803200f2307c0190c1d236600c88d89817006490441ed803207b258dc01923d52b8e00c9194946b00648ad4a2380324562505c01922b9018600c80608037006400d456b803215aa504c23f1b9526161b293b8863720a4412881310320c6a4c1c63129a5260637f85ec91f31df447c497f86ea04924bec57511ad24de49b843c92f713d465348ff8ece23fa478c36d11e12446303891092f30db471e4977820e537a4bac23123c125ce0658e2085bf1dcc16f4971899e2b8a4b7c6e7273d25a62bb8c6c8c2308c43084965845a288a02fc1a500bd179e34785e692c31dcc605495b8032) (ReplayFast.packedGroup 6 0x13c20a8c11102a1156664692b7254512062ac85bb0902135c2114c43941612b24c0c631130130be3aa87470d951f7e1d683b120951e56a3f94c70f51149e29382ec8bb3176421147218b861c822aec5c1075e15cc32491cb238105f62b985c1075e136432487df0aba213c3ca817c9857111c8d3441d8352107404b4c27834e308e0d1801a982f1b2c34782ec9817518c6734beb803a33b2571c5450a860804a144a1184064c524e3c3930286083a4dfc69509a616e49c245d3a4ca174c21e49bd851a069c9994047808e010c107499588ca265a23fc64908fd065601081948b93172402e49238ade458a46bd48b0cae519a44ec4af244a05240944879865221d2422c6950d91210e36c836729251f6e111833502c91d5e1078d9f0ead1f6634984c70d9d001e0038a108b1b001c2c64797800e21e23aec00725651d5e0038d088923001c2484753800e52da3a6c00725151876003861c8d17001c3454745800e227239ec00719bd196e003865a8cbb001c95445b5800e450a295c007261914a60038bea82e3001c0b84527800e1972288c00727b9138600393e8807b001c01e448d800e44fa208c00724a50c660038c0a8557001c8d2421b800e2b8a10cc00723250856003875c841f001c10d41a1870206842889364840f063436c939c83c3088c1af93c524e100160078005014104862a8841081db18ac8de406986da473201bc5850fb500ae3dd844703c2210a006c649006d00262b08678800f001c01587570e9a086410a87450a56081c10787530a52358ca718d93076201a46d38649001a36141828ca1001209d41388c2b064a33441608d33276a091c1ab9539052a0a4c6c78da30e4a319c07685730b821c0406e91c913aa09444e3400d852200ac00682751856001c6b189bd1942007c294852b29c6364c07f829918ce0ec4682829b1b4634cc3cb80bd80ee092401782aa801b00ac00682911a0a02f414d8da2817b00ac0348da7017a14a429580071ac6538c6c98649076200dc2e188a318fa3642034c02b000e358c32c8753042a0484678824d064a453465082eb001a01a4270874506321c7c2da86cf0aa50c663ab874d041e1d4c1ab873d2a720a54149856b04ee165c1f4843c824300ac10c82150a4e14ac103820f02420c640bf8d97091a115239ec74d041e4dba246c02b000e358c0908ca1041e086410a82070632365c0bf865900d213843a6867b0e3e361413a8c7f14ba0d74528936f1a15048601580070e7a358a003c02b04320854293852b040e083c00382f9001209d40908d97030616e422a4121800e0be401582fb1b4e002413a8c2b04e233440178d3300d2138436283f124ae51546c481531b4636442ba80e311ad001e0158d8502420bf408c802b04320854103820f1b4e001c00683191b2e12343cbc27119a1123601582751856539c6c9802f091a14b46c6448d805609d4615829918ce0f9c6c48d910536037ca858da2800f00ac17e8da729ce364c10c8215040e083c003848d1b1a16d42968d968b6b001c015829918ce008c03484e10e3e149c294851b035a4dd41f9829b1b120a446d1806b1a09123605e802b00d213842da921b07da1a8461583e5091a36222dac59900d213843a287530d9e486a23bc997132a12dc4cd412180560484650824b005653ac3ec8d930762041413a829b04e230ac14c82911b4633446338d051a6600bc00e807705574df46b741219b0a00ae03484e10242539c015827508ee308c6a583b1055634bc32c873d192e0bfc00f80ff0b6a34dc62f871f0aa61b146a78271042a1d4c1928cc905d6091c0178cd706961e7ca628cfc8e7b09c471142ab88ee048403484e105ea0bcc64b82ab1a6d19064c58329131d11de0158271040e00ac13a8477042a05ec3a291e70ea60c9439e45b5824200ac3a68215041e1d4c14c8293194a0d5c13882f5064a331c6b344778e8a081c8f38121005609d410c82711c4611dc1798399184e16d40768c6301ba27922dac27504e201a42708e23184e149c2948433053a07741498d6b1af2146c68080210b86147637a953c88ef09c403484e11c4608643ab82c10ea6085419282ab0e8a081c8f3827519aa359c1888477053a14743208ab088ef30bc3a2820723ce08640768c69156203742da8e08824300ac13a8219042a1d14103875302420934192884523ce11dc17b83010f2e0a6407689bd18c634bc4918c26937b01a49e084e0924703742dc8e088f2f1d1410391e70ea6085419282750e9a08641078c2f1a6e359c08693b506ae0a1c149801b01da1e5c63444778e8a081c015884523ce53ac3a982150242093419282750e9a08641078c4f1c52357c23b8dc105e635fc08693b506ae0a1c149801b01da322c3cbce1d01ba0fac3658e0888ef0ec4627802f1abe093410c87570582091c29582070a520a64148829b01da322c6958e49003a037403b8d6f054a1fc44df89bd08ee1e5a422c207042a00ac13a817b0ea6048412683250e8a479c39ec5b914890486015806909c2048418182f706021cf41388ccd2782335239ec271191d0486015827119f100ae006800906060bfc39e8cf1024200ac6e082990536322c6af8e490b8e09bc627473d801a0024181873d05fe370414c82910536322c6958d5f04b2392239ec753042a0934192800905ea0bfc3ec8745040e))) (q (ReplayFast.packedGroup 6 0x131c5df5311970e2e3c25d8a5c9a97131c7954a659a9610f252fca5f096e2992901c3d92405468e10491a2a61f117c93f52b7a56e4082986c4330a914c160d484f894db26542358a6ca6031b343499471270a094a979c1a31ad54bc63159070a59718ac79f4def8ea237ba960c2f91ffd4af63a083a49a7334e426a474585de51cc3a24bc7943e2ffc2338bc689b7282c25783ed0965044608884daa56f18ac81152b58efe1de433e52b390060b32364c7550e8e1b22957d53705414aae10c8128a5533cc481282fd1ffd4a960358fc898830a4467e44ed988213b400b92a4a54f51cc32e52a3958226a42358abea53f176459c852aa14f429c01380251d754a3e2e18c68921b1174486845a82d705ac115928e932b26644ca89908b0f117422d93df040608442c3529d8f021a54ab74ba1974211ac232958f13c5368e1c98da2915302e44545297a0ea0d3e1818f3c85e30d3ca5382f08ba7157c2e9529589aa46d46f493f29f2f1c140e08f96a51b408c80c862b20414a2e93a82a0a50b105c3055275a4ea51da93ec46124ef1d443a586650eb549d6a0395369a9f10f46a78442a27f44fc2214d3d957e2aec25c8a2895f733ec69e85cb1a81270657d89c120421a9c8124ab9957226bc2338acaa4e31d6c2305265982a0b02853ced500463cd23e1d09b214e427c7d18fe10c661f0a92dc69d19b9495e2ca8938a2eb03dc8ba8ccea34708040f140ed8ada03b2494c4b912511ad611186b48e7b08cc39e451f88d6147a1e6c025079901ae012806a869b19841a6504b8ed2412a4dec225234525ce06389bc8dd711a495a4141828225ca02fc6eb00bd4956033801a8823093420852538a464e8247ec22111f912662808498a2e345c4795486588d22192922c021293514961c685248d6b148435a46d18b861b4291ac19f294548be12493ae8e1f1d8438747f3875e1fca71ac2331c69484600d82e783460b9a8e7c659239d0ace10f82b2a2bb06349e54ba197420dac8ae4ba78a2e1d945d35209946a0c8a8aec36f15552e86567836917412d6e5c8836f155129fe7148ba094a70ce45c7431b85b2063418d4a498522540a203ca7d14a6457453f4333880e0cca161c2c3066a0ca452442e785ce0d5a26dc113041d069e00b81a709b51df63be86c895432a841b4836316b52a86555835d15412c6615282ce95d32f7c5b5836117152b7658c8add162e36a457442e785120b9c1aa51ff941612ba8fcc293243e19ea8fbc091051d47ae34993848f870a943e14d899b120852384c36b0e11478621684f4a3a72ce42169194a39f195c08b434d869a0baa8e5c74b0e5147068fa929ea377518c8de45eb8aea2c4c2f54411820e10428d9cfcb205a3e4c81485cb2055315610480971469149e1ab81a30a4e0d4a46ac0c118a9174621588d50ba1469692284f8a32b122432251939f9240647c890170b9640528c8c0190e490126024814507c5462e9558c6c8127024c0d4842290bb217490645cb8b96020c22394b50f75213622394af109a11ba8c4d1b5148945ee977829d25e5458e0268d9e8fc31f84043515d9b52292260ccc1900b9456e2b8856d2089456611389aca2af1a7419151438d3a4c0a8a0c211040628441fb817ea27f141c9785105887a110c87ec5072a6d174e2b285d295c30cac5a64a3394660ce45704a3394662902602cc05090e2d1a51eca3d161a2c5a825c76b0ec22ffa378c3590dda1bc27c3ce3d16093ad68f881ca952f2abc1968a968d971d443a186ca9ccf1bb41ac4def8e9237ba724cf532182432c85691af253a11fa2c5c58b0d921a541364a33865a28ca6f7c5df0d391bce3798dee9c8f1e043ec42b3823a0aca717c4190fd138a63368b9e9c3b08ac4764e11a60a29d26f6d1b509a9373e71791ac9b8309dc67783fc908b1e044224b7789aa10025a5cbfd16ee2d2a6d3c01701a1368e34e82149b2f1cfc1ac4d938eea14aa6c8d1d71bd9363e08b801a85870b0c5304d8d93ca264c19789cc8b9f173c376856a9b134d1c34d856a98c7318c5cf4d8594ba2e1c25c8b8a966326a44f289ff24aa2812199cb3106662e7a6bfca05140627346d489d89af327f427e8a049aeb08ac4c74d6ba5fe0d64378c6f10ad5359e096823d0a5116361ca858d23f1358e4f8846513fd357e89986a9225d356e06e805c999b3334733815f1d69338e9fb8ce29a9f13b4a9b4d4baa6e14342214d49a4ca10e2503cbdd17ca140c561469d8d3a1a642b54477940e11da69fc6ef035213da69bc65d0cf134ce3ae81169a5f045c4ad4951944228644a889b086670ccc5304cc982c63322695c08d01a133b66768d2b220a1aac87c4d2b8d521abc87e4d098466078a682cceb0d9134060b98177041d1f1e3e38eec99fb0e8c1d28cf984064d0a678c0e32a1533b685590a70d4e428a66accd51ded335e2bf8cd699bf274419789ea996f15fc65b4cd78c66328266ac0e101ba3a52668c4c7127133360b1815b1f0d33260ad8f6a99871dcc0e641e78416080c0f34cb98e921cfc3644cb7804e3282173c2e70ad532d66758318996315f46504ca5854a32e2650c5711961325e2b88cb6991f33aca664c8d9b3e083a645c10d003531fe0c786d7273931f64c9811d135131a6917947e98cf2c6c3914c63865a2cc262fc423189f06a427a40f3840a085c07944f18dde) (q (ReplayFast.packedGroup 6 0x39824c3c22b130d1d4e03d8b3502861d4aa4fc6a91245275e16489d6a93b2e8c875549b8466383493493ed03e14f3e9488a4492d31d049e648e3a0da0c0481846ab9f923b448129013279e25a2335c66b11c61aac3579130a76708bc9d95267922e53a4ab350eba4ce43aaa15ca9915860cc45544f459e8a54fa9feca3d0b9a42aa5acc2ed05ce0baa4f7c9ef031e06341988b58a6df404481282fb1ffd4b667a5811d27f946e686a91b92145499e9338f4105fe40e2933c30106063cca91fcaf906722622875d011204a0c147984e45a1de439c87584d91c8926ce22d845d0e8626ca908c21d143d186e574846b04390f761ec861b08b50c9e2b583dd064d3bf60ce80969b6336c477e4dd58a6a4a8c6ea4a8985962a226eacdd520592cc61d98a55166137566ea8ac49db71d6c3f44dd5a0c61c0c82e44a788b6117402194f8881b12ec3418135081a129a1dbcdd5076d39de73b80df1db53b4e1318a129ccf1a5c44e4847908e4162717ca1304d936960878c4299f3150c67c85449a2b236415d820b1ccd1a6e34d8dca99ab15fc2b88da4962337dc2304957823a255c96c48ed95f248fc4c447cf8f9e2c3c57c8989053e173447641a983524f2a586c2831e8d29ee00d8df71c5d27a64f489ea947728ec23b82c91bb91a2e34581e29483080c2f84a3d95f219b414fc29f1a29286646c92ff1e8d276e15e8f4712721d4424349b38406152230ac951131a18544d989a11b52268a4eac9d513b6286251dca3d14f628ec5204a7b947a2c345884a5599aa3b4a193d26724661cc4108814d08390136477894700990b8e17183268cc739c48138ed32072198c52a4587a8ee161a4f4ca7b13d1392e5878af9097a26226eac1bf03823b02506d477012a48424f0d36f0035276e4d88a211c2e27824eac98b131a37544d081f713a914e6115853906e60d9436b89da933b396c0708e4a8c2b50ac50686151339420e46c8b471e8d3df67be948b18f93d1e4ad82ba92a325444cd4bf79e8e3d9c87a82fd2105286e5fb8c0093bb098c00d49cf9432263650d89cf1b5227724c5c98b133626346d4899ca917417478580dd1d5128ee25b84bd1475369e8be85291b4e04aaa44ca7513260b2c52e547d94062e3c1658be0a8df133433e523f89762e522e6c5cd03f547de0f4923f23ed4c3e98783fca8cf002c9225465965e27341658b40a8c70d74573545996ae0d8c5544a87950e541a668ccd107f95056254927e9e8f50547a38305211d505617c82fb1f0521467698850864f5204193485190a240d47388fcb204e01dc2b892449a5f0aec10582111a5d3e1e105820303c539165d589fd171221bc5ea4bf5945e37741638f868fa30af446c82bb0ea21d2c4ad810d0fa12ee644e87551c8929661c783911281293e527835d06d629625ccc93b282929ee232846b13c5283e281850117ea2e645dc886f141d29ae2348b82932b2654535846914f5514e303888ea7d315dc9f4544b93f219b44fb5429a85208526fbc0c91bed50e63a18596934f11944d3542fa79a12baa16c1d903a6083aa14c4110c415056969801aa8274ed459a866127cd4ff65608aa9135221bc5594327946a0c9a9f4c07703294f86a4e919e9c37386c5c8835d16e14f7611993dca6a32e2c9f4835d26a22daa722c145095e2f0e3a093e08cbf0d7c5b3435397862e2a08ad4d5022a0d4c1a8865f1c894fa65c58369157d4f863a487511b114f4e9e98114a7bb07ac91f807aa7a753548ce53c3a9aa4f0a9e7c0252911463e8c78086956f2ae44d68469156d4f363a487510eaa36223fbcbd10fee2f7a9afc46b17c52e864fc8ba106de2ae269ccd39236938369af8e0ca7971bbc27c53afa75e0cdc1948b42a78f023c63b53c599822f2a9d7cb2f065a2e3a9d5c12303a6256c68050d9a1b207a29d4cb2516c215aa9d0c0dd201d4e7e8088e8101ba3ba29cec9e9066e28627a2d39d06060bdc7a2539d9ee60bd48425399811a34029bfcf95010e40ea9bec0270042397a9bacb1b0e49318e6318329066e2d3266accd501c2038c7284ed39da640b406f8e70a6df288c02653658d3a4ba29b0d4f70bd94d7e055924f9446493a99cc443267210f2261c69309854d6653b833714b946c68d88eeea2c719b45c750d991de458a7c0d47705411c1e7c090e10e0643621b9c7650e0e0dca9a9c2c511cd4d2e1178372a68f3aec06f8f36934b1a7c26a41fbab1e07ec4d25343804a3f862e194d098ab084462a4d799af227fa530d3431fc229829a1c339066a2e7a99ec4670101427617d83051e853f8619b8a7c932f08844cb4987845e08944c34bf78a022fda32dc209041601322e5cfe1213a3e8c84f85cb2135122e32d848aa673105428d531f9d0605747a9522ba63e0aaa062d22b264e031294dc2050426060a916c2032535031680e80c51e710916916824520314cce34e8324a6531a74190532782c6057c72d46c18ae215d486e45db8042009c72e45d78bae176c15546bd8d821af418c865d0cf54c7e32a87110cf526ae30389aa9873044c1ab4bc78eb6116a5adc35306aa0a3461143b387662d6a5e1c36b17bd211e24b8846954f43ec87c862b21d925064a08aa716ad20464fd89930976280a053c811187211ac053444b93ca112c5c549f9978e27e450d8469178527e6232846b13f104ce0998b3aa62b) (ReplayFast.packedGroup 6 0x21441f6826f23660af45d148519c020354428930f1745262e9dd82bf2939254636684d3098e03bc65c85f919d604b4218850f29ca4a640948109021a1f3c3328dcb131625423bec2b51a5517d62fa85b319d61df2588c56907f52b563bf84cd0d9d2b2621593cb0a350196119894703d201940c14ab98b721b324bbca6914ea11a44c9469b9762280c2348be088cb093408383f10cfa095433d84270d8619644bb92a7019a1a6ca7c437386e611942338ab799be26621b9cb6528620dca53dd2551b3e045a39aca4f06ca0dac1958b20894f0ce470e42f18e5a129a048c09105e10336066936a834b06948ca44c38efe130a13dc73504f5286e1b78e4093a714846eb498d875a37823c3c5850f0d207614c91f88f13140463f40bd803a02f230dc38b24a5126611184988ba3131c8b845598eea46421e4c0170ba10b8e1c78d6682970084650405f818e133c300941d00de132421584310296146c171929112a2372c02f82951e8e09c406442e3818e133c300814b0a3610c4215941d0f1201bc2fc84c9052a0324a6a83eb089a09c44a082e314aa46cc0e9ce0927f9052e21880c7099e1804a0e878900de17e4264949b029605cc0e98123052a03242d883eb089a09c42e782e317324ed448b89f713f232f433689e90c3636c20a5c3952756526a063c3c9084e10d42ac80c70296274c9028601025a375414a83a3120220740ff82010406025c4c687cf8bf24ccc4a982691b950f260a589d3240a156430085f9052a04b41d183a5120208043a090eb0f9e10748dc8455236e0f223e7c7cf266516062c0827693a715642f08601052a04b41d990eb28fa52245d1833925424b622acc14b1bca031c14e8559071e08dc4d34559818e0a740f586010f120a542fc8947029604a4a23819b021a50bc1a8915708aa291470d90a287870f0c2ac8d62934f23bc95581ea91c7187c1edc3db14f50bb61768acd15aa13f4564432784de100a063c437086210ac0a586010bf20a540638d9b074a0e8c3a0820111c6240440e9205064e263620e83c891c726343e7d55b04e2100a1e4d2670cc227e4a2583c8864f0e8c101838f1ace43aa063c14b018e3794096860108561784875949d08be4f3c1d992d92911031e3008789052a17e421b842b09f6052c47189a70f9e11545fa93cd064e30140638efc8f9f18043e7845f279e499c5d0944b2155269e8759517122e1a6c199936e91c71804215814b11c6269c22f93cf2186512c86a49a7a47e28f486a47cfa47e1f3a471c8e32039263662a93328b9f173c9f3498b87da09bc2cb49518b6209dc1328dc087b70f6c5884901874a4e041d1481d874a0e8c3a194248e8b10ec1f2845a8d574044768901f03821aaa34dc69d1cc1198655c8ab708d62ae44d38ab68ab311ac40e43338666274c23585588a17436c77a8e8d01ba35e20f4cd9f03d10bb650d850309fe2fea11cc2ed18720baa0a5c14b07e610d4218850b24321984094812d021608e40f446618c02344433093cf293919861228c7d03f63d2a285c14b07ca13542858129288e04245a3869b0965185607180e11cad142e285814b0862344426a842707ca0fcc21a8601096a0e941d1829521d61cfc3a181ff040613dc15f8d39083a091463e8951290a3d7a285c14b07e610c468884350c0212d4a4e93cf16610ea608484b28297052c1d484c1025a4a6405a823912021454285925d194e10ec9df94e50e821cfc3a1846124060f6c8a586648a73546405243a982960ea491d812c8753052c30084b50bc21d1414e829507524a4495087d104de09c4132826319e60914064812d0252504c6cf93a91ad6245c6bc898b28fa27e4a25853913190ea60a587450c0218540a58745052a180408c84b50cc2504c9b78b0f131228f457c8ab112c20ea23a2c14b148a1986a8b8dec8c2b53a49fe936e829718040a592190cc20fdc14e829504e218545228245293a0aec50c93bb128231f47a54661829648642608601053a0a54064806707da09bc30a8a45079a0ecc3e190108c2b052c90c92912939032630085e104ee0ff4025859507c624e46e580c912a609b21e6c23918d5052e300829d052a18541d283a324761d043a1820104060afc0a583f707d609c4230832521d610741229567289631f47af414b8c2a0e943a182950746080c15f829d0c02052c6e083ed08c243ac20e956713f2512c85590df1dea42d41b783cc883b28cc6fd82c91bfd052e1d282950746080c10081ff0e8248ec14e8601064a052caad82691b96254c9698097083a10ac6f583b713f227dc951944b06720f221dbcf7d076e11d230ac295053a180425a87890cc216c41fb83eb04e2372c3a28a45048a33cc5d182bb210628649dd861499e7404c7688fc91cde40949f490188e8b17e494882e28cc318043c48295053a19841f6826f0e8a2914a4e935714324eec4a090eb0f87427c77480e10f851d1694887448cc318043c48295053a09dc1fe85950cc2291467792a11272505424a8e49289627e4225836b2155198613b83fd0b2a372c0258cf30bf218042f0869d2522254c064942924fe19848da40c9802e106496980c914f652a40ce8041128221423a2c5f90726496c34e82e3064a0c8400b8be91b9631543a285970e96525a171c39324b61a74171801717d21d141904e6198aa0c8a59ac15f02c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e324800f000613bc8df400d87620032359c66d0e1e0cdc31586b289cb2b24520434398ee115218ec31d033309349d3416d85b23592081c889105e249203fc22909761a0c19d8dde80a70cec3b486830976181c05c8227071a04d42918935189a20a441688250f8a21ac0fe888b02da500403f84e502060d0c02880530331290626083d7240e29042304ac987ae1d0c3a884c11c492ade58884029223389c0964321864219642b548c38b8609fa163c2c71186244245bc2c7122222dc95f4a9d948a34c2407c585101d29ee3a191ca94d710143754a4f847e290a1dbd1ad095e0edc6774a2d80c6487235bc27104ea1ada515c1230036367c9cc40d18a3207aa01dc03b01a125864b08fb5223917e610585f88f4b01643d29498941f1d049ff49e98cda2f724edd4a5054a4acc3f24997900e0b524c5c63325e105462d0815092f718cc89d478f875a00c43c7480f854a00e440749618afa16147e049518ae615b483a48c18afe0972428cb331a1d1fce08794568f9f1ba43bc87248f9744d436647c38cf61c4415547878aea49120d5d537035651da3c2c02f1d0119a62e186688e8b1b9c900473592d212ca355c74726e519a62b98c888cc70ca419b8b508c4b3314881461d8c4a395230ac7c510d64b9c9aa919e8bf3084408b8df68beb087c4cb45d18b6650822e7d299288e310a2d0cbbf1b21163613093a689e318442788b8a8b1727a46f3846b14d513c61178d74824b074409244898b1a0b02232c10715f6351a218c7cb144d10ae07791e90f02080c15f858a879329dc1958a9d169a2cac70b8b54876f1d4415f405f8536017a1b9ceaf1e220374831405f8c02017a193c01919d618720b5c16b20610bc6208826c82d73ce417c900680bf017c0b5806f05e219f426993d1245a0a5415f42f180de122433e84d30b720354914921d052a0d5ca9a927b043733bc200416b80be05ac12985ff084e16842dc8e0104364a4414a829d0862095433d8dc303da196490f84f110420c9c09688ef26ae386c52a8d7905e22adc8524327a54234bc0f5826f07860eda0b5c5a10b72380410d9291054617fc02f86670bc20a5414e92a10bf233ac41082530cf6370c3238659243e0c9c08c812d0252042408583c90ba24f2c49c846501aa0af415d804f222623bc25a842b09f605ac3e185cf13f20dcc16145cfa1c643c48738fed182215c43f9416b95d22584527816b07321cd41958b3688cb16e4137930e864f017c10d85a1052a19ec32c8dc304a64a842dc92911a5e09bc1318327222616048a38e2e864f168414a805f043619ec2dc82530cb234bc1378dc319a1086e2ff805f043611942138327086a10c433e9517025a4f6470085b9246a23bc5d191130fd2386c1e1902c8b4319f402f446580be086c2ff82950cfa19ec6e1929902521a8470085b9243e254c00a8ba304da386c2324535a02e3f249d888c0885719f406a825503da208433d921f0b72380435083ed0856119681a902719aa3e4a215cae908ca10ac5254465a02a40848098ed11f2240640128786885710ac2358d8c88570bcc8024239a03e407429890188437017c2ff821b064e094c2138295053a10c433e867b1b864f64700921f09e22e8c11c432787e619f421a829508ca035210dc21b00be19ec32c867d0b7217fc14a829d08560c9c446442b8cf6487c33e85b90cb23804129842a8437017c33e86c304aa07b433d86590b7238046e182530bfe0a5414e921f08560e4c8ab895304360824969442b974614d48d18f8703d610ac6e08efd00ce29ea29ac94120223ccc17a90008a17005c173828e891354040c0443ba0224b0479843a98e8250e2178d03321de18cc87f42399a2214d44a084752065017e30085ff00bd07a61a894811845074e5168a2b146103262bc85a0818f037476040a7a916185473b40658252511c1d4405f847217e4063941d00de0a5414e805f084e10c450480a7030248b490e8065012e45f40958c8b021e0d445dc84f3128229548a88d7921ed029e11c80c700be10c4504829d052a109c334941d00de0fc41f28277014e2844930845d012e0f0c3e793af2acd029e334941d0bc205dc064856103a645f409591611a7e005c97f87cf12820bc452a8e451c12512c28580a683a719a447785cf1dfa048c22e87cf05d22542064c24d020e372c5e3826504d607a46d3405f853a0a5411c80c7283a01bc2fc805f030248b490e929b08060fec22682710b624d944ed80c917464ebc35540c9885619a4941942d0a362b24244812a80bf0a7414a8239018e507403785f90992017c064844d04e20fac9b281d322820aeca4e41d382a605dc0b987d121b204ac97f894114aa074c33142398c0208e2053c9f90cc2029c507903284731d143c285f51c0216e455c8aef197203bc26685f91a22341414a829d0876109c1f983e508b6035442882390ac20f0c9e984f1076d08e66e58269047121465fb8ba11e8910ee68885f9076610ec8758ba325224a84526842327863d123a2c7850bea16e455c80ef09a613344288435084e04a43a2810d12a30f0c48b48519572134c94c812d0b7203bc65c87850bf202d4675894711de0a5409494470f9e0afc085810d1b8225ec33283ed24e11e162dc89510d9a131c07785f50bf233ac3c28431085610dc70085e1052a262c28d94d51282) (ReplayFast.packedGroup 6 0x1d3c393843718a212bc1c88395071e0a742bd829f05f625043644437840a05b43a381dd0a910bee04c829918a2119417d416d853205b2199d55f161e2e5425b8af882db05b43f981dd08ca1d3c3a3820d085a10dc3928e0a82db026407e8c51095e11943a783910e8e0e4c1ca838f05321c9caaf857b15622c3c14f829d05f6140c19980b514b205b44d142fb9c7e35c417d8db286670e441ca838f0a060ccc10e86c99b7e1bfc6dd433386662a222bdcd5d1a5a0bec69a40fd88ca03f461783f10d9103f607e8747040a4c3207ec57b00de0fcc109875501fa11541f484b08af7041c126827704261d1c102875507e203f42f8818323c61152257c7590e8e4c22232c7590e8e0a7423286b70c791196059857b04ea084c102875508ca03f40c19447095e16e41c98395071e23b454e44658af60a7414982990e8e0e541c786c50cfa29041f5842d174611922bdc30d053a0a4c14c806d00de0e4c8a6810707220e5434587071ac236746d08d030af634c2383c393072a0e3c8f9870585e634b2345c393072a0e3c6c091f31a690c36186810688f30e441ca838f15d626dc57243db912e227c8c2879d04fe000c02d43bf88f2390a173c7072156429437f90a8851b461ca56419f872207fc105819f0a5109ce134936483e354d4a8b855500764f52019c3f71cde0fc480980210d8a00cc80f90130cfa515437a90232a7a1704216901680670fdc1f890131cde00841df8837114e0a64149829d20223f240199022834f15b4921417f846634249f681f1244105c605a8936811b0dd4173403b846600ec269817f04660dd49348a22810b27fc95c89e480770e440cf808d02e200ec11984d3024600f4042837511dd023604682330722067c2698123007a24742dc86cd2452488c0d3408d84660e440cf84d302460a1c01ec03d148500ee09184d3033e077c13987050f0a0d548a686cb011a0f6c01d408d83ba077c091819f072208cc4ad828d0d16290a01dc1df0e0a08cc01d84e1050e288a01dd55f245a023401d478587221d2c91486130dda1f0a382c19f28260d42139c12309a6067c1c882332abe2b5c48e89c7008e256c6fb8d2b04e648a49f346ada29a305a2f5c3031e7d049608581248b4f1e147d1459f984e0d52255c10d12fe4ed2252cc2724810cc69ad88ba86471dc41c383310d0a50d44b24315978612aa189ce3915f10aa60b186af0b4d0a9e43681fd296612920e0c33d288101960328b76836f03c402f41b183620a6c14c8291212e3b9c8078fdf0b8606dc73f801d01ba51fc3d487b1230a22ac6b78ce71f4209c484a41b783620a6c84b82911fbe0a64773900f210209d484a825904de3e820d8d08503623b9c14981b7212a09c4840900f1fbe3e8415282a703820e6414e90970d6e2bdc318908e854f3804a0e890111ee28ca0e0d0810fa20bfc7a441b7838206dc84441c183623b9c807829d212e18b42cc863f210206c477381c1210a403c1cc829d212e10cc848872b0e0a2e920e0cddb074638041d2941d04021d041918dfa836f06c4773900f053a425c31682931fbe170c2f541b18362403c070908e8363070473f8275212a42148408d7d1af6200413786ad201e3e843ff8805100e0e642bf91690f5e2284455825b04ba276c15382a906260c547ef8295212e15b43168ce70146167c2df81b1036d20060e08e7f210a002c00080a10f562004356c275212a4204137900f1f420e6462382d51fbe18b414a9096836f06dc35691e490130e640178c47054a276c40487fe838300745ac8295212e403c0e090890296425459b8b59052a425c80781c121120374aa841c1a01e037400e908516ca42541388fa116ce1e8c3d680a3297207044f34b67805e523a5b2d0810732037400e862d1f2e0b5484888050f5e52e4212908a96b300748428fdf274251fc3d588012102403c1cc8c4705aa3e8413890950c66423a59bc2711f412ccea7a80549663037c90594f526c5294eaaf805e93cf422c2129090829718b42b6814b0aa2344a4d3c56d186524c62e185c11fe5235e10a879726751e8605a860101a2383a372d3670cf207b432b91fe8d574274aa18f5e881b12d4a198454866702d47c08440846f1b9498941a1a6b2466452940d18c0202d40688daf0a3202d421f838111de05a40d088d707ca306c20641a18a3202d421f838102d208dc0d0812307b64aba11bcdaf0a3202d421f838111de2cc44a386ab269a05a4a2389a7183612bc11b833307d2103615084612a6d0cce94c94870a3202d421f838112620b040b48777128e1aac9a681190cce4b940d68401078e460422292030bce197422a875f16662f14191833321a63bbc599840d003a1e82206cb33081a1e867588e991d6618ac46e8f96881b037c64189ed0f561e8442d805900ba11bc016840d1b7202c44f34b33a2463c2489390ed20b6233c6dc8f96966319643a9951695931dd42d79374858336bc05a83810a32251c4778dd10c0229ec9a682a10b7209c41608325229a2c749b38ac88d4b29d44c98a390d4a29ca308c61107412cae3398d0a84831d041204b11967624845b340d18702034257dc69116b12b268fb828f04664a622d4c5a91a752906395872900122c6a49ac7231a4a1c3a245c48b1a6521ae8118ed1254a404a387ccb90e4513be67093491bc5035e0fa80d70391)) (q (ReplayFast.packedGroup 6 0x2b7c3ed43199cf2037c82f42d380be23e211bd3a70b2a4f7a001c46514a63e3c7a082371f1a000c18c423785a6000c7bb8a531f1e15d48df883d0f4e09d473482371f120b4c1388f2118f63d7a169c0031eee00842324237846e0b4c1f58f8c85a7294c7c780031eee08dc1f6846d1cd108de5298f8f00063ddc7c185751ef20b4c7348021116600c441e87a7046d11b60a58f40881f15c4207421b80165282001c00307e23e2413a8e691ebe058c7c18f4101c601743d18803043603c421a8f8f0c620b5414c83991ee5086e0018f8304ea39a47a080e307e23e247af816303024bd44cc821b0c623e3a173c62b088e315c17388a48007000c232c2d31cd106de036805e82af01e400e80df02423722001cf410006038c7c140039f1a06dc76284351f1e1194316856d1936055c001889711420a4c14c9185100e3cb47b982d506ba230a0dbcf8d013211b47c7804f036d11b62e384659ef23e0c1f28f8905523d7a207d4672941101e45380a306de17b21e7c57523750c660a58f7685cf15f4420879110b60f3c2ce84b708d90b4e7a082e71f1e0a5414d829d1f063cb47b98ec501c209d47c6863304de3d7c7908399054a311c169880500021ebc8b742e79e820c6476282e705223dcc13a8f8d0c5a15b41378f5f1e420e6465788a1100e0b540708f8285cf3b147a082751f1a18b42b68f2d237a228c8c28d6f05cd0c667a082751f1a18b42b682931e5a46f4451918522d209f4173c26f1e4108e670091f2846f01640718f4084370a7414a827105363d047628f2d1e423dcc06e80771011083e06f8c8483ab1d1c3ac8642824320fc3c68031088e04841e941c594161cd20b6c40701970ce457040aba83a48eca6c94e9257a4822003c299000e50742cd403397362f6a003c0b5025a02d4055800701960a4c14e8299038a1bd42aa812b22fa005c087806f041e07540b684d3001209b413b93af006507560ea80d504e233bc17341d5a06e3f2c2e18e71001209b413b81d507e235b4813420f92a649ec33c41d583aa40420b6c06f016a04ac00b8a43047e0a64149855508ca001c065829d154205b4219842904720c640eac21b275d05b603780b50256005c521823f05320a4c2aa846515424bd4a83922d0156043c0b6917d01960a74201859904e216e40a38ab703aa10b49d7823883ab111421c87e90a6a13ec30194ef1c11071605a80ab000e19f42aa917d1b8649ec136806f01a903de2ba823481570a6406580ab086e07a2055c4370532032c198400785264a8415180cb0532001c3e88d1d11b2388c15e8f471a3e195c0f68561002a042c0e28423015640448008fcb20563e4c07b83110fda1f8c40b8257205200bcaab84db1ce102ae0038d1f1a3a0a4c9508f47021623642b087d10cae07142118a1901964bd414e82990156083c25740ab9e8e042c46c85610fa2195c0e282bb0406005415e86030c8e347c50c8e2327224a8433e86f514f613ec0ee812d2a0e144c0558aa10fbe464c70494ef08d6158c6088fdd081d001e14980cb25ea0a7414c827104de166c13292a1000e04ac2aa810f25e607543508e2b24fe1f7c1078941200240dc7e59035205e40a412585c30ada19442be93932931083e07e8b1b05f615642168619046d0756003812b0216099408781c50aaa4bcc131820f09c648b415f8c9314f6399c0ea44e38aaa083c37a812b021e005c950817701560b9ca8384e321264012271c7df0496138c2b4857b09f2103a2bdc2f3204115a61799022881f15b420744f98afa0bcc80a44e38c8e192c328867920cd103e8e492470b7617042118fce85cf1f7c80090371f9640d481790290496170c2b684e2841f250433e81e9a022400417b903881974bd4149829d053203f45d193910b36001c06586f5041e005c086810f03d214a420782bd04e209bc91684d30dea19f4a7681d5275e0b9a207c7510e960ae460a86650cfa103c13a86c52459103e13b81792225083e97a8ba30b36001c09540cb815e4bd45d1829303d2032c105810b13ba0aea0f4d2f51746166c149829d0532080c0ba817705760afc649827104c61d443a586192226006c645810f1772199433e81d514f5032e97a8ba30b36001c511829327224a8414c80fd041e256c086810f03d2032c137826503064a0ca7684d3038a4ebca32947d081e2e2c5ab8b891552249c5c3440f9622248409d8a9f16c627644328b6c83ab10cc216930e838b1bbc8f084f881970a4c97a8ba30b36288c07e820f019602ac14c895b021a07a4003939125420a743e888d9057a01bc51180990232060c13b84b509a60fc4a80928314f6474c27d850d038a172c0ea858b1d0642b48648021152654f20eacaa12a0e25d447241c59c12318c0e281d513e6198a0eacc63152e162c51f840f13de2d7a0e2d50707321dbc2358a972aba27bc0e240aba54201bca76927f0ad209da003c0fd039e07540558c77000e05020a5c021029512be05a894088cb067c1a84331a6de0bcc18081b083d307a40658330886f02d42aa43199bde4c0a17dd34d14f60c6210dc06f0b72086c06a42178e821d243a888d682db38ac37240fd8132119425780fd1862314414c816d042e10b41498395071e0a745d18d351aba34b467d8d591a8215dc19f87010e41085e10b820527b505b60b68747255a1d1c04c829908ca) (q (ReplayFast.packedGroup 6 0x22e44b88e088183140436b8330806b50446ec955f020226a45028a0111d626ec18b860701824c8c5048ba313ca07ec27d8507186a27f441688250d6a25e43e991f511e60abc158802301f600d43ca410199d250446ec83e12646282427d850702022b0c5608aa915162b1455e86070dae0c8c4b88a98820304f4aaf8ba307c204045c88be316162f64234838f07230ecc964438f976613945e8818f0172088441681fd027625c45a24101a5021d7caaf8ba319d204045ea8b8917ae11a461a8bab1052209c27288bf112a0cfe5e486830d65040609e955f174633a436b810117c22e341b68c35066351ac413413d870e0e34578410188d21b5c11092810ebe33a41f0810116122bf457884e506da30d49968b01104a189c48c4101876602e40c7822102022ec44b38b8f09ca4b244bc932d11fa1ad45e7882d013a03ec09c882303c64b6a080c6d7031e08840a993830c0e02e436b91f510e21e6c44592170b064b6c27486830d0a2a3401a8101109e04f218bd4112abe27c450286f913fa1b5c18b84e513f50c5eaaf8a011376181c1c69411140a33a450187611bb226a41f08683111620949918ba3186a2792143c289050e496a186c3770f9d0b6e9da810d0256545c11993bc855b0e34a29428d8afe0a320d1c28112e60d5c0d1801b048f098c7a341e9866207a210fd01920c60c0c79b4213a0be15f4824420d859202e407242058d52000a0f1c3af00f214120bdc4970f49041e1d691c881fb087c48d8430816702cc1ca838f01e7557c97a8ba2816734c40798d5501fa02cc083824d07ea035207ec0f31aaa02cc1c9838f07ea0fc494d8a4481e7041c2cc80b3049a1d1c3aa80f3288a09da079c599020e09341c9838f199609da059c0f31a6202cc6288c5d1a5a03f40bd40b38166041c0798d311862078c3708c2083c703cc61880250166041c698857f07260e3c0378a4503ab1a84656417b85ea3252079d55f02f6026407e8c51052602cc2cc87590e8e0e4c1ca838f05320a7431e8ab101e6041c6c083111ac905ee0bd806d072a0e440ea9477052a1d643a380b30b3218f41c9838f052211040f191f30d1636843169507043a146414f41e380de05ea0eac17b00da07541c7817b0166041c2bf8393072a01bc02f91f31b42340c31689a683ab02cc2cc81d482f702cc2cc830c81e71b4464882f919fd02ce618824702f608140598d230526320401282951c860efc28e824702f6081405983911b6e0e3c4a08c31048e05ec10280b31a460a547218575072a0e44a3b8e030526320403c81ad09b902ce0598293072a0e44a3b8295087902ce68380b301e60a842b18c5903c502ce04c8c510166158a102c2471a6a0c5c6988c590e0905ee0bd82db055a091c0f18cbb05fe36820f1c391040a08341c7829d03c618044a0417b85b60ab41238213040a36dc6dd829d01e617fc13a817b0d150b6e07e82ad048e316435b833f1b6e359407982db1b010cfe0838247055a1adc1528c5901fa09e41c88395071e0a842178d73067e2b941cc8d9c885f03f41c88395071e03cc2db84790c020a7c1b0842e8d6f03f46ac80f300bd0ab613c82470bc20ab407e82a0855b178413c82470d6e0ab404c8c510da2328c6c082f51ac91b4608382a50da2327c17c8d608da3041c1c98395071e0e6417f8ad90622326235bc247062f325469a82ff1a610ab6150824798621bf412382ad053203cc14d82910d6e0c5a2b1ccff05b6340a18bc213040a0e4c1ca838f04ea05ec4c491f318ca327c6818da1023a01aa16dc10707260e541c783110d6e2ac2156c247192a0ab46378d5d060634c2156cd2d192a0bd46984247820e03f437e82ad18ba0a6c6ac8c591a5a34c4188829119f609d4610802f04ae30c42ba83ab0b860c5c03b8195004a30241ad875905ee0b6c6ae80db0ac61b441238d5084af095c60642db98d20b743ca42ad81fa03cc62c8c310756041c1c98395071e0a6c13a82910d6e2ac43ed82ad05b60c441948cff184a0a9406e89b885b7041c6b08d0305b630a23edc10728f2318216dc2db01790c4eaaf83128dfb30c437e80251aaa041c1c8838f05360a447218d230aea35bc3f891850f5e228c67094431bc51bf614c8c80870b557c70442ad820e38646bb4247820e0ab41238391070a0e4c1c782c716420d0416e918d0f161bf48bc47c38cae51323d2d46d28a11046388871508211e161b780a28efb356ca7a8bea8e9f1bb4374867a8e6b37dc22e472782ae415a0cfc19f06a91c9605980068e0f1c1c76f80df20c11c8613c82a08e0f03740718f0e8dcb12dc58a437386e6037c0718ee0826704d409942e78ada0b9a364c0310f49015e06f801d0f4e1ec402b800b23a119965898de28cc718c4a68464381c2287201bc3ad006d0c1e19482d9060d055e0188156835f1d2c21694fd167100b603b8575032a0eac2e181b5035e0074a9e94d1116649143b1883301a6461460686070c7222d40fe80fb005a531a12bd16b04ad18662b28c048beb16dc647400f8aee003a2e5c02118f5158e70a85628b3b08942fa411380861df2048c1130121166e118955f276515ee9a883528a4f0e4429345698eca274a2b1d22b243515668bd82d28a6b26d420b896889f3463c30444e3803244a2257c95501ba253a10fc21f0442088c4c7446d96363622232c22906d2) (ReplayFast.packedGroup 6 0x557c4dd8965105222fc584876929e21ae457e84e51601078651c8b070a1216ac584876915e2557c4dd8965105a1f4c54581e1061a2c2c9a2836d160a31245048507023213ec4798b02861b01bcaaf805f06ee176458284cf12e23124186921d229a49222ecd55f137625944168857110a11ac4ba920f1c3e12d427d8b03243a4b3460e85fc83c301bc578955f137625944168857110a2a2c57385d916160784582846b12ea483c70f84b509f62c0c90e8c1d256217f65358afc83c331240f092628bb3557c4dd9345160a312450481e1823213ec0f045ab8a122bc42cbc337161114262848b068af3159c6a68d9b0aa91426aaf89bb0a1228e49918593283a2c145858d9b06e22a2c5338ae68a132c249498b051ba6366c58581f71515122e4338a72890b006c2428c4e89030cd41948a46869b13ec283932d16050a163c98be084d70d8c8ae4269a96200c497e41498d26187c8db83d70e5a0524240947083df4b145ee410793522acc2338abe80271de428982852a92144c30081070ef2150c33c847514f6152410081ff24be4b9409691cf04064b541f985fd07ca0a6414881ef008214745f4801b0052004c5228fc91da239bc598901882af3d3c7a981571ea1041e2898a090c024c6428992d50ef21bd43958df10e4649ac3178c670dd21b8c134834d0a12552497185ab0a8606840ff820104060f941f884c10916165c2bc8c9304d62e8c00d80af087e51dc0834509a5ca04b2134c2690a261de4142c3f10a8509a6289877918ce18bc935854307ca09a42cb4107a04a408c7e490151ffe15cc32582490b86041a11bd1db068e063455e41ef8a264b543bc81ef0c02034411b92812a924b8c2a1812d04060f941f883f305760984522824518fa3cc47ad8e5d1eba3af42e38f4e846f1de41428283046e1c4c193945b0a120a0c11b8601050a1de438981ed042a187c2898b39087d08de28987790c0224bc3948b1b046e176421f45098a1207fc971446d823a0012059c0b308d9085e05982168c7b02cc955403d816600f217dc0b305f5122e059848a862b02cc18a4627816628aa2ebc0b3285116d6059942c8ac702cc6d3455d816634da2a5c0b30d7914a605985d6822302cc088451d81664a9a288c0b31a0114160598cb4808f02cc02344e981661d5a257c0b30f2d1246059875c890302cc248447981661d3223ac0b30cb911be05985b4889302cc294443181661442217c0b324610aae05982aa843302cc10c4215816608521dfc2cb08d6239a03ec47518a601f45ec43af8d4618721d6c2f50361069600b93670cf20694211439d966a3dea1cac15b00090e4e73d815b1e7d0e4600b8330871f02cc1198c8c867f005c58643319da636f2034c50300d10c8e08e850306de12bc4de80e11d690c5ea6388ae85c304d43b984b928050b5617092088553280c9d68be0851f480c76d427d9b522b42080d03f04fa0a4408090e284fb42b47f8827d0202438c14c829b1dfe443c1478ea123fa037458c82cf1f5e0a8c138910d1936441c67782a90cb201ec19e928e855302cc201821724124c0c94c428f84ea09bc88682591f5d09f67f890ad0202438c14c829b1dfe443c6c3827104ea3ebc750802f054a095c1878311229a421a080c1f1210e0bcc85640ff8aaa4f74a8b4005800a3d84aaf8a531ee23ccc07f8f6f07ea397c7a58f670c62038c1f88181199216dc4cc40ff9ece3d2c79980ff1e36294c2cc863f1ee218b42b68caf112e228444d918522d2201c453827d18ae3c9c7b280950bba496caaf82931d7e0384a5d82d481ff294c7998f710c5a15b40028f6104de397c0718f4b05523dac1f28f630afa27d460c88a1066a265a002c0051cbe09bc7998a531ee204047b7862d1e3615d407f8f27195e225c0fdd18522d209f207fc1011ede3ccc78d857f14a63dc43168c9701fd078e2b5828f0dda142a080c00504ea397a002cf6714a63dc479980210cc6170c793800501ff0a4c75f400594a63dc40108f330cc617047b285c31e4e038c2ba88b3106a216c318846f088a025441e87b11066218c1dd8099000a353c2408f6881f74bbc02f40c18502286201ac54b2646030401a8ce92822376407d8ac315822aa4562876108d208b41658ab314124a047fe86f909f61d0455d8abd0d0603fc1d08cd9285503fe56286d715520e1c1f088251116189c1d9932e81f7030401a94111bb203ec5c88be3059611a45d98a090df2117c067861f09f62f6420280ff105a208c97592fb16e103fe1c88b9081f703041108ce901f603fc5f08b8d0ec20db41ce89711c0903fe07d80c108d204e45c080c101f604e494080ff19d22e3c28086d7006a50446ec845f080a4b7443888cb247a0d6c99a894081ff03ec06080ff08d2040437c8b8902730b2c61a40fb818200d46748829104e22fc44a80fb01fe1d8c23481010df22e245eb8a091ffa13ec19f410182022eaa07fc10117a903ee4138895105a208c3e9882519d2557c1f0818f0dae140496d880b080a117c34d876101f6258c5c68baf070e0db447884492792222c340855c81f711cc280822108d225245c084cf25020b2c1b688f30e8225e499680d7004603fc91286b503c604e45d440c199d250446ec955f1352280c502810113fa4c8c0fd80c12abe28144d481fb01f504062838a0881f7557c4f2822319d2)))) (q (q (ReplayFast.packedGroup 6 0x118c50041579eb63d4c0718633086a109c75e8f5102ae01e45f5877d0f561e4442d85a508e212f41f28f5680b309d472e82711e3200bc79880591eba176c7ab83f10d8e3d3202cc02f053a3af400e80dd00b21e7c8c291690da20a5479246d1a94a0a9471d45db84ea39741388f19005e3cc43688f4d0bb6483441e87a700b2038c7a946d184ea39741388f19005e3cc42dc83e728b63d4c7a78f5501c618c412f87f510923c943d3829326c63af2363ccf11ea5198e8f383a50406198a35ec26f19ba291235cd0770d5241ca35bca5b06562cb235ac7110e2a0852359c583049a4a72345c48f0d3e475a0bdc57d02f51a0631986311e2510462088dc2891b158432a848d04d919c633d87a10255191627a86451b861bba28cc6590aaa146433d466385220aea32ed4710cae48ca325cd1d24b518be8d88eef21a6433c7cb90a28c3b063c0fe461587ea0602063d34701c6031a2fec2630e7917ee3398c151b25074e6ee83e110a20da45528aa1097a074a2fac11d06d200122d9c6790d2a16cc3e545ab8fc230da177c71d05321c7c32c837705de0baca6580170cf216ac21f45f3882e2f1a2ecd12521863ee47fa91271e12096482d45d194620cdc513458b93ee0cdc2c545b38b7219e22d5c7170e2614ac655929e8b2f457c7f24559890236121f0ca1514be12e425e8b96855b0f84156402d87c200b2153c3e1054d14d61f091e48a470f847c5452187c250f2284c3e10f7107f61f081fc88cf0f843cd444187c21efa1dfc3e111210ebe1f0888e87430f84445437f8e2e1c4c10a40f9a0323cdc1098e73209203e4a284379855615721a6cc8b24110796037924e80c708cc0f28b750416018c93043238eea24d2185c143071d0c1e09692e506fe462426a42e19e1a18b478742d3854a45d207fd5350cb2155407f951706f200ec33e41e1862a51c4a46419d888e09a20bfcd09033a05fa031c063071d05a64ec89cd140a27fc2819562829f05a4079814e82d305a40a7955f13760e8451c822703c21e048fd86bb1c022a2c6e98b0506e20474585850306462b9cab184b514c62b6a0b4c5b903c1053e0a783a114720b4c6e981e10f02053c8fd816915162c2c0f082e10d762c12170c3a1147207842818c1f10fe38048f7837104d62b9a0b4c3a1147205a4169c33515e105a6aaf89bb03c21aec582846b08ce2c1c2ac8afc829f557c4dd81e102d22c140a7846b08ce2c1c1698afc829f05a458281e1029e2bc41d08a39060e12d42638b01026a0c2c54782e1266d0c2e0f0830b024e2a2a185c4fb0a0613fc5858b030dce1eca183c169160a07840a78af10f020e8451c830706162a2c08e85b912521f64580430b829e2bc41bd81e1029e240c578430783c21dbc3b28b07161617ec1a642e1824e07820b4c14f15e21aec0f0414f83c2053caaf89bb074228e411383af073620b40b484fb1e3d05a61d08a3902d22a2c0f084cd0fa64f6428388f5160505a642c81e0829f0e8451c955f13762c1411383af073620b442b87d3105220340f0805f06162b9c17083bf16021a4c0a78b0b0eea346c0b48214829f0e8451c955f137607841df8b01098e1a4c02f8227075e0e6c41688571052203436c80b5029e27cc6c18b070cce20520a7c4fb09fa2c0c220814f16ea2b6c08c8306877f557c1d08a391376017c1d781e109720efc6908b0688832c940f0955f1376131c5b08f2b25ae2bfc1e38afd0882101447d42e195ce0e5c1d08a3903c2557c4dd8a8b025a0b8408e892b04d62c040028b0309f61a4c1c186e70eea44a410a86670ce632ac3de860f15fa2b6c5838453078e4c52185cb052abe26ec1d08a39044e0ebc1cd882d0fa620a43e2830b151604b408e800506ee2c2c03485031436037c661430baabe0e8451c89bb160a017c11383af073620b442b8885105220343e281e106ea1e8458580b50616199c28484fb13e64d2c58384b50ba114261d08a3903c2557c4dd81eb128e046445e8b010d8e131c79592d7160e0f1c2298afc86174cac58194070a1e0b5c0f5811906150ebe1b4836b15161e8458543a1875e2c1c0f0855715e21dc4aaf8ba309a601bc57780d50a1209346778adb0652244c580955f137607842ab8af1045a0e8480a901d1052125c409901b280a123c93d8ada8a132474280c55524f513962dc8400875f07842d9863f03c2134c2f985f4869b16cc2f388de83c34bd40f0430d80de10020f0c50915e2165c1d78afd03c202d4aaf89bb160e0d34582846b061a28e402f850917462bc458489750ce212dc27d8b010a6a10fa1d7d55f13762c1c1a68b0508d607841868a39046614245d18af1161201bc19b896512ea19c4a788829096a13ec353880d016a24749df8e3515b62b9c08c94630f790d361868a391bb20782186c1e12abe26ec583850915e2054c584833b069a2c149728b0b174637942608b0126f601fa0f0c50915e22c1caaf89bb0b5607840a9830d160a0d3671e8974861b2a2c2d581e1069a2c2c583850915e2557c4dd8965105208b418685991612004c9fd84b509821854580434d960e1424578955f137625944138895104a08b45d1813d16121da49a2836d160a0c341a6931b15fa139437c8b011606148c341807f0a021874996434daabe26ec9a28b0506da08b43b48507069a2c0c29083af11e10c36583850915e2) (q (ReplayFast.packedGroup 6 0x34830843501f500360b08f3707e20f9410980d320c641640ea800d1dae10cc003842920ba4db482984f302fa13644ac400d83aa39cc1f2904900620fc410980d320c6417c2b790590c920ec400e8307205a0a447e88249001a269c2e1807711c21e7c3d4862928ea1f5c4c691c90142524405286a300221bdc113818902621492183c0d320c60c0480c4161875e034e82c840b1e6e0754739830707ca412401883f10426417c80c83b11a8a07c45298725042e401435490611dae092c0828651002e15b400e87a52412127424d86e10d42134c56a9243293251d4364812d0902058444b85bf0b7a034c3d08d9b171652cc29a876517211b86382867c860f0c1c37046539ba619f2183c6c5203245fc32986590cfa0c1c98187059ba64eba370c1d509d2417a205c40b0d8a19e432c900505ea4062205c1d520be13a482f81d51ce6007c1f2955f00be4124830856d2032056c36892430cb2102a10fc6e11ce5075680c81d51e6e1b440ea821f1e6d1b8e3718f3683ab01b40bc83f3207e0fdc1f6905f04261c148319019000e3b5c09692991b36085c01281d50d791c161fb905f07e61be2381c83d0f4e172a37ed41b1f3118be17b901889d340642748f370da20c0c17f9063205a144632c82ef0cf513a62cc83fd203239cc81f8c0f269e3e642ca804b106a1e4441c88931066218c201862f20c61f0c82c81f1042e4014a24849524fe1aa40858109085e033c49c851109d20a54149812d03b2110a354c12b02521e84a80462f8d52236c17b83010c5e401481693c120b91be680c903f0ae21b8c79b806d000e3b5c01291bf106a1e44a4f86ed84de3e62371c30320311b86a4890488da30bd4802421f82321b449ea821e8da31a841378f9904ea417c2bf86d107e640fc0138cac8da30ebc365c65904ea543c2d986c7a45219641778afb270918be38186ff205a0a6c830439d9ef60e7498f458598264de45b74111825a1f2400540e98b360ed4555406180c203a4088452386020bfc001447ba832380467e841c837711ec86890c303763a1480e863300da017c869856d0b0a3ea42918caf0526225c0fd8fe88b0b06ec1378e848a4711ec8688fa90afe407486186331dde148c64b90ae8a47407477790c301c211ec868863303763a1452983e921a642e461b884d113e226c85f87af10be229c21280a308e217b428190ce88f706ec13a8e84837706ec23d829d21a511ee23d90af0aea407437090d104e23ea464280e3218511ee0dd86cb0dc243441f390b904e23ea42c28031203a06ec86180e30c6211ec1498fe8837706ec07d90d283771b84868804f236206ec857955104e23ea20ddc6e121a21b4402791b10bc23bbc3768fe90522428c37c862f0376430c42691c4837700c402791b10bc23bbc00e8d95215e1b8c2ba897d11665344038807500e6054c419883d0aa216ec363878d0f620f4c1ea80a3088a04d489f859d0376148a37cd01d0c62430a376d01d1dde1b8486885c300ee09c44078fa88dc73bbc3c390ae8dc31664aaf8a5321a6430c31586e11dde037c31f8a008dc3013c2cc93771f521004025859514a6434c861862b2abe0a64003901d0c7e428c005818101c6266417c811d237241f44d786591b3e1e8491d856b26e24842368c3e721711b2e21a90d28d8f01b48bb45db94da26522c3d55f2911156e51d929311d9153e10882010cfa1e84224447798fa1f241658e1088c71054a074427948a002a1e8c2c51c0d0f3e4c5906e875f4064181906285cf3a942238ea28047008c00f8e50854f01bc90e415788d22eca090c3e11bba0b2c23b40eda7be161a005c00b1ea50166a5a94b08017002c7a680591d7a03b42148f5081db002c7a680ed00b23af420281211eb210d41fa83f11eba39740c08f5707ce14c47a7844702ae16e45d693fb17661bfc00185530cea3d0c7aa810509b20f420abc0cd17d2116c4d9845d00361d6c1058211168e473c36584548243002c7a6805908663af2076cf3100160b9c7a6405980163d3402c82e71e61016602c8e5d00160fd47a6405980163d34090842701da3d6c7ae815700b2000a0abcf310c62037c090800b1e9a10947ac8f971e9600742b986ff1036176a090cf3101da3d6c7a8807917d61ea40058f4d07ce04847a740ed80163d342cc81571e61002e00580ed1eb618cc79840ed81da3d7414e80ed1eba06dc72e8ebd01be09c478c8059190a15dc00140ed801618c4798400b81da39740058f5d077609d413784631eb503b60058f5d1e62038c0a59551054e3d6a005c00b053a3af2005c00b1cba037c0768f5b1e620ebc79282951eba554415343af8a9e0a94153c2711e31002e0768f5b004a02641dd8c9d036e3d742ba8f3101c20f3c7928c6d29a2462c42e9387106620f441b85510ab616f42df8445001601cc3c687b1114e0fbc6a780a30bda3d3c7aa82250eca0f5424d83af093a125c15340ed97f220dc45386c7036e3d740768f4b0bda1b440708f308da32fe441e87b10f091b1e72e80df081d03b65fc8837114e03b42edc2911e49118e7a6862b1e3215fc2318c971d79118e7a68f190c560a4c7988ca51e4909ce2af827285cf055c72e8f531eb60fa41f9806d1e9e3d5c173805f1eb90b9e3198c3705ce227c7a8885f084a10a47ac8ebd0a6238ca0abc1570c7e3d6c7a980e30c66) (ReplayFast.packedGroup 6 0x2d425a829f00b2011403787a10cfa00f4119815301ea020438086ff19e9020685e8e8d21be3bd4018801d0b8e016c04087a7114230da07ad55f13ca2e3c117866d29da3a3477a8b8701be03d214fc7a117221e846ec8bdf00de1e846ec8233053e12d48f687f6853f01642f085b3008a06ec0b9814105ce0a7c05a955f008634ac63b808f0542077c21f429f846601140b981410b6617843d0867d007a557c23c838f09c24e340f4863f053d0b9e02281bb02e605042d987a1024608ccaaf8df7071e13841338c4b053e02049af8d7e80e31e845f240598f4201645f2833717210166aaf85b3275e099c18581231bee01bc48e84b504c21e846ec8059093601c45c7836b029e280c962935280e3048c133830b1bee0cdc5c084b52abe0984126814f13ca51ec97a887d1746470202ccdd909de557c9ce87a100de01142d9824d275e247413080b504ce189c63b807102460c2c6fb808f00b202dc33e823329da0b9c5e08b9f162e23441b5876723ea20941e842e78a2e0cdc4a2894315ea2e0c5c9868305ce179497a8b9c85cf24c425a856f05ce3aba2b7c60d01ba037c2c188d50ff21fec36b86d5117e215c3cc86b089df38a419b8bdc80b319f401e8dd909de27a402c44ef807a3764aaf849b09de2a4450144ef896a19f4117814f00b21c0437f853b111220bc1e8916280b324c47828f151cb23c1c326805884e70074277404580de08cca76806f0b5e05cc2fb82730b0a15bc93792e907c61a6402287528b0b048c025858524fd17de2d781730b6617f467745b380de00f413b45af80de00f448e8277024649fc4718cee8b0b37dc1c7454b97b62eb4a788b8a807b366c0378585024608ccaaf854b243a00f42c7800700be10622c7c3e717d1106620c843c8a9701bc2c281230466163c90e854b0079163e2db8dd92abe163a2c2c06f0b6e3764aaf817307d605046cd85850b1f2e8c1e1800c8b0b05cc138856f824637dc49d838e8283050439e454b84e20cfa29cd3f719c606ea24dc773174d0d8e037849a83ab0d8c0ea420d88d6083229ac5230d5514a634b86188a4b0bbc2a942d5802e0b52256c397150d02ce2fb80b2876f0edc2564465866a119206bc22101ad14663ba870e89e7159432c914284831fa43a592e0809308f4024818281d71d241bc824080c303ac03044e98ae21612254cc6308d6381224dc4d309351276937869900f5126e2dc8402886b28c419a8aae88172f6c1658b8a864f1dd4389832687ab1e8409643cf976e4e8c62743af8c260b6c9144365825a1e8412a43078ac21a443e542db8b5e152a124c97b079d087e34a8cdc84271b6416c8365068d07861ad836f24322b2a0eac18d276d06ae20083fd0cf219f432b80130b1d058622d8735021a49da098c2032585034e036805f01a503fe28c80fe81a70fd442883f50c7e04c406983e907e601bc096944702c203446f281e1158d058667686cd17c1034e1f483f307ea40c487c90fb21da43942b689f51136229c62b90e9113e217c3d78aa7084a10a487b8ef901a617b44c080e10b7e028ca49847082630fd40b084350c7e214400280b502610586036805f07d20fcc1fa816121da439487d8ef903561094874802b03a906ae87c90fb154e439421f81ab03ab09bc7d641ab8ada15f401c8caf134e225c7f7878d22d20f544438817092a111415181aa831337bc7304161800a0fa41f983f500de4bd442881611bca468c6ee8d4b158d05f65e3845d0cae19642fc416190a218fc098c06f1c21045688987dc81a743b487290f91a2e43ea052d2b527f600de23a867a80231c0c5c2400d8022029483180371e6e003480c86d10cb216cc33d86c70cf1004600880d307ea39ca07dd45b04a6467429482ef0229034e01b8f3720321b44008800d20b609c47cc80d30f3e1e34345905904be45b2069c2711f3200dc79b9019003e003463d905a8023034c13a801081a7004401b8f37207e009c006905b20be15c480c85850dd900460068403001a416c01b8f371ce60574008903e814b1b8c01bc0a520c600dc006901905ee0c04802902d053204342aa9517180e247416d40a5806e39cc5299061001a416c069905f04e240647cc8163005e029407b903e814b034c82f82711f324064006905b03e240141f380a481a7034c80c40f9803a55543c581530f5214e2069c7251dae028400680370b3210040f88a5320c215b413b80d3088a03e4829845f22e633bc37a85b312a619f493d929881f3003401b85990802028413b80d303e24014901841912a633bc950829105e640b2069c04b24fe399c44e85910cf100de006905b04ea417c80c803704de3e64069903f18e2225c8b480f9000223041878311229a401207cc00d20b640641378f9904ea417c069903f18e2227c41d8a53241a4182069c03704de3e6480c800d20b607c41f49005014b02848248311108d00de80c827520be418c17b90050df209bc7cc8a5320c20c0481682911fa2170c124800d20b61a9c2b683e900de248c824954f112e191c01b400d814a003479b81d520321b4424784a920921254739815b003e087c3cf80f90f1a09c48ea8f98814b00340509063014a123c3179004814b003426494468143043c32b8670802309c437e400d81a6418c0ea8e7302c23cdc006903f09d2417c31790052a2e09c40a986fc801b))) (q (ReplayFast.packedGroup 6 0x13f406b41f380be02d477083a901c639620e6cbe12abe280401a85931b362f6c1e1904b17c60a14560822f06de140c0e68789040e2f545b683df082a0dc49ca41cdaabe28042c980df01c201bc33e82851cf905969fd867c81af50245ea40cd97c6140c0d687652abe280429783c3045e059453a8463179a035c28d841507ba03340d4859d15dd05969f58905039a0cd441481f301be1f140b240d786da1d94aaf8a010a5e0f0c2398b4124f60b5c1e8882d104a035c40c8bd5187e4b3c5b643d1aabe28041e8858d029d035e1b688850fa649e406b84a101c21262239c36d070e557c500852f078608bc43c943b027620b45b687d3259e035c30e8bd488c7051496b444f910a208c93c86e5096a2f341eb940f2aa6101423984e687bf557c23183c28663557c5008463175e02ec0a284050836113c1e38969096102ce939814527521bbc56093a5090a140c19883df17c6106c05942df97b6557c16f83c309062f5420a80cd07ba34fa241d55f1402148442585e517c50c7619b8be083f3557c50081f90176178c5d78b41275e0c720f2c76b2abe14bc1e18e1f0bc902ce28694bf090649cc4b782090dce12c43a08751016619e439141879102557c500822f25a210540a7838d017214240c38c1d17c626f49a58ac109f60904a04930b09462f32056c0ad03c918360968e11001517f62dc8e468bf32ae43d08be309fa2f545b0867a8bef12d429781531bba2b1c55c87a10bee4cc41e145f78d26094ca0b45e98f422f8a2f2c7a11581178e05c80bb029e16345d745b38e5e1cdc31c45afa21219fc7d7459da88e00f48b045859282034a236c36f08d915be2ce898722b115a63ba8ac90bd114ee0968c7d001514e667483c28a6b0ddc924413d8f0204f223ec03d0301097e23e825e83570a3c0d5452189fa4d2a114c22927c233da111c22309fe51a228bceb701ba0b82277c9ed0c4625dc234869b093b0cec5c0432f93c6264419789ca858b452457582c513bd126e58d877b23bd05fe01e817e892300f4577446f939e2b7416490f287530ea414c806f04de0e8c1d282010e82556c24883a905320e8c10083a50e82556c700826f00de4864036800700060a4c13a838f0a6a11bc812914f07e613ba248d0cb08f60032237c5351f56409486f90b5229e32da1d4c06d04ea0e3c24e83f307da019c037826f0a420ea414883710936145c29a8663092203bc020846f1bf5124624881b105ea110ca9380028a6b1d0c3c082bd1bf6107423743a999fa0e94150873f0752283421e4521893a09d4949826f00de21144d24517a26200347df80f51ff5127624e827500da0e3c033806f04de2ae46cd92931ba6148428b94d929d236d40d885390a6a28ec67e82910fa114e6125852120ea40944e089511f3e419c6fd8c130afe0c441d88651112e178c5aa4517871e09d424e806f157214846e992931b3609bc03680030a2e14d481289c11bfe37ec0af8a3114fa2a148758a6706e2295a29ac49504ea14d46fd8fab1dea437c2bf8c79112e227c3c6883b23aa0f0485e83e9216914d613a862d110514860dd906d226e18b46fd451784ea0e3c277845520da18b489b44ef9bf613866ee81ba893b09d4531806f04de2264949869f09c20804aad8741093a0e92270c06f04de1a7c949889904ea298c1d1849d852211540a78fc320d9126e86f90b51dea3fac865862b268511be315907485074e44141864a871f01b41c780071e2e11bc88a83f307ea14e4366913325ea41dc66d864288df09d4899838f20ee44f403680071e2e009466d8e3704de3f1a1c7c00304de3f1c1c783f307ee445489e9133004e335c83b438f84de3f1c0019139071e4454013827521c213a489e438fa27201bc00183f50a721b34870913302be4bd45408cdb20ed0cc62948afe861711540dd42e78c0e270a14fc9ff135213fc4fe428f89e614ca135c32b065a0ca44cc8a1d0aae27aa121c10d025200f4095422b845614ec8f8826a83bb0a3c93841d19cca037476141cf8a6a3d120a0c71f2436095409ecceb0d9d04de28e8136827304e412192dc824700f470640f58b86339c0fd88a2811f076c0ee81cf283e001a040c0171b49016625b93ef24da1b9201ecd9b0079011624e8324807b011401e805909a6048c889833080b308cc01e804501020c1c01d86cd2a6a49ec02c866e8103134c022405988de28b413640458f42023c5c8955f1bb21e8404084b503a2016402281730282023c5ef867d066e0b9c07a948517661cec99e40f5866e557c02f90e0811f023c0378081096a0e3a047c1d1046601bc02c8081096a53b414f8dd90f42074428b8045010205cc0a085b3016a12d4037867d024608ccaaf80f5027a053c5c389e5275e1a0c11782670616367c63b86271bee023c2258b811bfa183443e83a10ad214843698b8916ae469447486f2853f08c438441d1aabe017c2d98081016a08cc24d81df03a211e414f843e893701140408173028201643d0867d007a557c31f8af9204640dc1809076853f011c9e34081808a01bc01e840080b316cc126806f1bb208ccaaf8059053e020448e818323da06ec097915109c208bc24d8bcf170e2cec49286851265126e25b8b8f09362d0a270cb8b167e2f2c116849b9a8650fa040c29f00de12d4040838f9bb208ccaaf8bdd171627fca7693c48103) (q (ReplayFast.packedGroup 6 0x18c0198b8b0ee227fc20581530c2220b442b86a10786152c5d6886f120e114c2b6892c8077006459f806300662e2c3b889ff0816054c19a86111052204c412868d138a00ec056cabf025a027608e800a80770b5c5c58771070e2c745ef803b17762f4a01dc6d7074218149c48bac803327fc0198b8b0816018c539803b09a62afc04e853908c62f2c056814f27be117c96883d9080a105c5e9813917be006455c40ad845a00ec55f8369258e20948fa8829102620b43b883870c0e02e42c19217049a09e456b8b3f065204ec34689c503fa0e8416b8e20813b29cc4ff803300c6102c056814f013a02ec5d6846317962e2c116803b157e0da496388291026033459f83290332501204ec40b171608b40318a7300762afc1b492c7105a215c3da87710d42321c073809d019a2cfc19493890a962eb443781a708a503368e18a72815b29cc01d8abf067a2e2c4ff822d0d42181c1b48c73258e0b1c41688250ada1ed48fa80ad10f60a342c140ad845a0b1c2b680b90c0e1dc41948c4d238e23242e18251049e0f6c2d14033815a1aec1cb855714ba049c2b780630bfa00cc0668abb1a7a3f9443e91f51102204c235876f072e297406b8a990656484ca02804f01b103362ab86bb024e0e5c52e856f015a17f4019812d023a033206cc24d01a9035e44c929d029e093430382c90b050336031800b08d60e5c52e80d7029e380444c8133028a12e47f2888110fe1f148f78167001a0d6c06e81c3031a4d7406640d7801611ac3b7839714ba1a841c68607059202e408187fb116a160c90b80d70c6e1edc2e1856d0afe051406c818b031a09fc2d187910fd905161958b3a820702e4164846b110a1ed47f2816301cd035e06b82c90c0e1e042c1824d077222341008511074d035e2dc8844806704b41cb8a5d00c62afc08e800b06562cfc44c814f0066181c359812d157e0e5c52e811d00160cac59f8899029e02e41c68695179604d43c087fb03fa06340c78b6b17a60b548ec85b9108a52ac8cd85370baa370c20a8620819b2c8c08e832b001502b635d83970aae2974093856f00c627fc4d4876f1ba62814281812d18fa02b400280cd13f60dc44ec8169045612d46e740cd8a061dbc1cb8a5d097208ac1b889d88167047456240ad86de26a2034c12d08d9018e0348b8d00c6374c5f1406381661bd406b8069171a07340318ac1264602b4a0e40b380d207845c640ad97b60dc470b8b6c80d302b4034833514e902b6034831d09a62ae41948b41137e13cc33d4069872e557c50080b3179a01a45f08683015a20a44168813110a040c06680b903f2053a081d55f1402018c560822117b612dc37284fb05bd03360348be1015a20a4409882d01662f3406683872abe28040318ac1044225c45a0813b138a07f416b818d031e2db45ea86f30522501a034c0cd01662f341cb955f1402018c560822106d201a43ba806f15de4f4426989bf15720a9c916914d08ea2d0464985350276562c5b6831b073501a6066806300d22f6c11f84d100de2bbc916844881af018c142867d025a384400140b381660336031860c816702cc34980d700d220845ed406997c6018c56080cd00d1035e26585b923d502ceaaf8a0100c62b041108be10eda02b4416888510ae02cc0ff823f17b6132406b8bd507be01a429e8be309f61b9c19884f681af2f6c442955f1402018c5608221044613fc0c7844f078502ce5f080ad105a1f4c0318ac101ae04640818bdb01662f8c0348d9907be2f52059cbe10eda22145ed84c910ae557c5008063158208840a28bd507be14f427d860101660cc421c4145910a557c50080631582088427f818f089e0792081c4c501c701bc8f640d7828a1324a9240ad8eda018ca418ac080c717a40318d9b1719018e06b8a75007a018c5778be080c7557c50080d714ea37645ed822f00c613ec0568765020614f206bd55f1402035c5ed92e517c6038c1138b8c81c7035c9908bda81af366c5c683350a5e054c05687a117c60dac8e68d0d1aae2f8425a85f9158d02b6aaf8a010f422f8c0e68b8d06c22f6c1e180ad14ea081c0718bcd0bee3ff4ac5815909f6035a056d55f06c22f6c05683c3039a2e343d08be3046600f403180b50a1e4a1c0bf8bd516da134c0cb40e3aabe28041b08bdb015a0f0c0e68b8d0f422f8c09a84b9030e081c9f888bd01c604640ac84fb09fa079c5ea84150481061eaaf8a010f821f144348881030e14845ea43618f422f8c0e68b8d2abe28046ec8a75044f21645f08227179a12ec660422789823792056c5e92abe14bc1e181cd171a02b453a80630a1e2f541ba8b6d0922065a056c1cd171a557c29783c30bee0dd40568b6d09f60cd47b640adaabe02d41bd838100be0dd45c68be3087e2db4202841512962f52031c03d015a018a0cbc4fd17c2557c500822f06c2065c227882d063a22e2103cb8d066e0cd41948be114ea2d0457784910a0107360e681e18aae049c0f0860c839b07345f041e18aae29d470085b906562d0442285112985073635081cd14ea0ce4aaf8a010d42078407081cd0c1a1a843d0828503ef19f481241e1839a29d45f081e10f42384409681f38672002a0f0cbe117c61d84aaf8a01039a29d411382850cfa07cc29787ef264207842838ac10f122f520f9c1cd14ea2f84aaf8a0117b607dc0f98ac081af) (ReplayFast.packedGroup 6 0xfcc3668a5300da0fa40a0826f061a057c00394470fa204b4a8b812925320a8462180d11bca0dd40a3819082bf059c1f483f307ea0c3497a8a53030e018c6dc8dad02be161a0c3c16707ea4bd404d8a53001a4a5c0c381978c56018a0c3c5eb071d059e1f483f307ea0c3497a809b0d9a294c0b3817f9bea4a320b3c1bb0c1a37946ee414181360fd414a82910c7e034c037814102ce148c6fa806282cf0fa41fa809b07e61b34037826f052204b4a8b814d025237940a38081148a0c2a0a0d0eb022b545c0f440c1928203042e6409b80de294c03683e907e60fd4137818702824bd40b385110532026c33e825522264c04446813d057a05fc5638135001a156495b409b82ce0a6428892f50282061c1378a5300da0fa41f983f5009e03446e9871f0e26026c8898115260222342f384e3057a17cc0cb817f837617648f9817e832f2b1c6c28135001a19842ed84651cea2ad209ad1f31be9026e6e9813508aa026a0b3c06725ea05040c38a5307d20fcc1fa82a1016a02bc2198167271e12949a693850e62074c04d4167816a19f440e8e0102cd05060c3801307e6379490283f5256a059c33d85430282487a0c3c3f30522034c0338187240a379400989412a1e1d3c2cf418780ce0a4406983f507d20fcc0cb8e0124520664a878187246a386a0c3c941184e061a0ccc3e907ea0fcc0cb930104de045491482911c02444c0698a530c7e01b42f385051b260bec068951d1a3a0a242f986c71542541c0cc8d85034e12b400641a79cea176a0cccdb902d5065e14881350cfa11549c7809a8327154c5318cc6832318fc0c88455015a06ea0c8c63f001a28ec2ec418782ce29241aa417fa0d241ac7e989610c56269a098c543026215120b6c0b9059237ca0b4d2a906060bdc797409ba6ce4f54137809b0375059e1c1858482b30b1457289d7058a2d720a8ce050a2e38220a6cd9b283a04b20a4c525271e154a0a2c90f057904e62e88339086904d633c93670cae0c5208fc0211a31046e2a9948d0135040e2a1854501f31d04ab640d98c2e1fa206bc3e71d210226362867d0d8a557c529918307e20fdc04483eb27be2fa404e827101ae15940e2865926521e846e9812d084e13545228c7d256a144c12282991481035e32c86550aca288c49d801b01ae1c9408584432436548206bd261239d03362548e08815b37fc6fd846b02d902762f9844c8113027405a80ad025a02bc04483f723060fc42db83eb14a61b14138917f0aca195432c80cd1a5e1474a3084390846196c27a40cd8aca195432c8d2f0a3a518462f8438815b027405783f707d6557c2998271000e288c8a09261239e278204ec08907e2294c362844324360a82049c9f70cc2176c08e81f2811f19844fc846d0bb5022652983f101120a4c21e408981121b14a05953681130fdc8c183f107d6294c04784430872159432a865901120a5c93a842309ea082410593f90125026e9948a44811f16c46a4407994a63a2c74185b700c618c4737406987ce2b8a02fc12d02ee086201dca5d14a20d7c514401980321e8401d40198076124401d8a7300be023c539805f00662e2c4ff840b00322dac5ef88ff104e2254412881915d200ec031877100d213ec28781df0e1a2f4c2f0872125d901a6539805f2532521c0198b8b00322ba45ef803b035a2dac4ff840b00c623fc412881900d206e4529843f00f2105c5e98ceb130a0d3459f406991fe209440c895d12be01a40fa80b90176084c0a78bad0b1a2cfa034c8ff104a206441687b50db208b4a1b80e7003a014403482dd01f20c5c03a834880d350341a28191062d017e0198b8b13fe102c00c8b6b17be23fc4128819105a1ed4574803b035a08b44af8063016a017c08f811b00d2533c17e8bd3281a0d1428781f514a601e4a1b80e700a20c5a03cc7fd037101a619a88ff104e2254414880d0db21dc438584fb16ea0c2416b82d918ea2cfa02fc335001500ee00c8b6b006627fc2058b8b00c62afc3f588251032017c5ef8383007601a4539405f80c627fc0198b8b00322dac55f8aa108161fac414880d104a206403c8b3f00be0b5c93d8a73025a0cd404e405f957e27fc0318033081600645b58aa100be18043ba8b8b0fd620a4406882d104a206441588ad00f22cfc04d8857031a25744af834723b61b4c39b86db0dbe2f4c2958df1195617ec1e18bad09be4be42d9856d0f3101e60c6832904260b649dc8bdf17a61dd43008dab1be1017e5c587eb104a206441687d31052204c0c689ff045a371c0e481c3175a13ec08e8a7300762f7c03c8b3f14a6017a03cc7eb104a206441687d3031a08b40e1811d14e600ec4df8bde80bf1dd419481d529fe1b4c5e587290e461a4c655837e8077063461f821305ae49ec59f401980662e2c00c8153066a02b402f806313fe00cc5c58771081600640a983350c2220948fa803b029e485c13c8375267d00ee0198b8b00760da41a98c3b157d00ee01d806300662e2c3b889ff081600640a983350c2220b442b8825045a0e1c4ae895f0d42033409a80d70786152c5d6860510de371c05d890708a611441e5856d00f200742339499112e20fc3c5819326d1035e01d80cf0c3e0a049f140cd80322f2c06684c715e500ee140803b1796131c00c803317160cd40a9857b019a4b5c0a483d7041205340a88d96819b))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc0b84007800e04a494c8c8b021204b42218147024e077c2da81350542033c048c5d3126d023e863826f02e63dfc0949299191604b40a381271495022e137806d0d4218b42d28897113e20ec1e080610116001c92c812c811718b404581fb1fce05cc794408b84de3e9c0b98f1c80c30a4c148843d1dda380404a821f149500e6350911b225e01848648fbd0afa225c01c9169294a096c4608ff905460c3c148823880c3446ca27912e8057057c07c86a10322410c81d857d25ea06641fe826f1f2a00e40308ed50116456c82285a30c5616ac4d3802b112e0c3c1888fcd207a1e348b49003012a17741e9825b088a0a8ca9b8d4f28ee0244882932502e20d2c036812d011d022e0db83fc80c3064482180f900c218ac14e904480c3064481d83fd04de3e540cc904301f21a842d288970f1a45a43dd937f207a0c44045900300c2001c0ba41998322404a0bac1751e69064697a8a531b0e018a0bac3fd00da0fe4269817525ea05cc0db8d8682eb40ec82183fd07f2134c0ba80f925ea064431581b7208906467088a53024e4114525830f0b5505d61fe817504de3e520bac3f907fa134c1378174830f38440938a4b04c22e8a0bac06d01f23ec47d2863325ea05ce7088127149605445d1415f89a60fe202bc15f02e608cc095801702ce07fcaaf859d0c8a38ac8be855502ea05dc11e82032682054c0038a53087e16e49e8830d075e46040ee867300fa29240cf894121de43dc74d910121fe3bec852856d00ae18ac450939682e7057c0bb8ab882bf134c0af8173092211220b9c4d3013648b20b3c5b909a61b348898167007a1094037830d245a1fa4050830722fa38ac1f1416789a6057e04d818082a309841414133831a07f2068c3831282001205ec12d0916002a05bc3c11166393a058cf851e7102060ee859080cb0a6c02a80bd014e09c403283e507e6020405b80b1099e0a64068803d0256005c12192090216159c148874906b20e0c935842503110346058803d02ee11e4aaf82430b3a0344006863f02be0ae415a8151001a479c39f877b141e09942b585df083604ca0afc63f001a45f413683130ac60f7420a8dd30267109403e8ea9225a445c78585c7225503460af800c8163090c2ce8081023204b409492992a4e076c0eb810901a213543f7878325ca15243a09209148a432486590c502be1bfc0318a79172204cc05840d1a7e612cc3a0800d23ce29140af40b7848601941f283f309a613340968129021210c405b8c7503ae076c077863b2a4e10fc202800d02be47a41618a4b0ede03420afd0c91d06431c85b85c71dd903461618a4b2abe13c429f887d10a64b7c006851723e64f7c19740658a22085c03286c309a604b409481252532521c0eb87a102124824246867a80cb085c1f283f30cfa06ac33c87170026019401e817702e604ac8be810b0919029e02a809b0536015405e80811d4e09c4892912705220a647fa800d119e3c242e1801d181500fe01f804b080102060b380a70d4212d4040921b0cfa19e40969487288e4a649eb8e670685020605384b50cd60f9c1fa84b5025204b40c384b50102139422a40a78536026c25a815f02ce029c22a81870259029e09684b50b9e0f5c2ca81db03be075c6f293a9087e1034a9b8cef242a04a408692f301a22f745eb8d7f17ca13f4053418783be2ed20b3c09b007a12d4916955f0b3a04ac1718109052209c497a83b70802003492b8ba282bf12d40af85110b3a09c4200922902ce38ac93d927f05224a8467741678b3a04b4a93836502520f3c94c81db087e10c422c842282bf12d455c41018dde313a05ec055017a026c13b40bd817a00f42ce83f10b720fd42aa83e7245a49bc17193af1f4e06ec860907b0a5a42da05ec0bd053216dca93859d07e2003497783f50522040403480d507ce420c6218e4b1b365362080d2ef001a16dc1f880d50ab6051467c8120817b003414c83f11e120fd42ce83f122420ec47dc8ea705360a4401791271fea0a9405e8257020a0c3c255908c80ab42b4006818701f20fbc7508a53221e09c47d7802f0332040488590e302c60a641488eff23fa3fc406e8d6f1b16015207cc23b001a059c0c88eff01f24434151800d215a057c14d8291221e3fc4167825901ba3ebc1378ea082bf06bc85640f9801a294c6c381a7001a42b40dc80f91d4203740af8efe835f040487140f9a15a557c006826f035e507470083a5074603e420e41b9a526366c6e990ad2abe287c4d78a170202385c871837113bd069e0068a531b0e557c0d390e305323bfc85681af1d4203744f58335066e26241b18af8834f42b4080c30105fe44440808f74830f4bd40d3800d030e04fa0d3d0ad034e06bc0dc81a7030e557c0068e01074a0e8c20e87410402556a0dcc06f034d06be006826f053609d414c82911f5e443c8868eff04b23fc20d3c3fd14a642b41fd8199aabe0224888830306020bdc7ba90e3210e001c0868c0708850646856815faabe0a64003815f21c5061e85693df0546441c006818704e209d47d7833f1d4200bc40b87e70fca1e748b3880303220a4c7a382bb11b20af42d7820b035d06460068eff23fa037402a83350599061e88382a3221a15f400683fd04de3ebc40b9169112e31e4529910e82cf294c6c3415f85fe3dd20a0c6eb10aa483a04dc3f50136) (q (ReplayFast.packedGroup 6 0x476c59f82d724f604b42fa8a7285c32c6c3a4877509a616b436742df8eee018a16dcb1b0e960b1416d813f04ca19ba118c4b9092a0b7c1708a53257213ec3ba872904621dcc1cf882d10ae19cc3d08a2909fe29c49008405082a106c53483272846053a170ca5305be4ae427d87750e520bbc24a82310ee60e7c41488130f4249ec17d84ff05c22da41718b3c85c319cc170920085f72a7c54c82e3865253fa170c775083633ac9e8821485bf1e8416ec35d06d22a7a16ac35d06d20cd451240598ed60162075c75101d50b4e4b4848684530cec11442cf94a6126a071c4c901c50b363619460858b17fc2d44247802a091a15cca532671011e023848c856b01bc35e41a5834a19f2075c74101d5043608686ac83c7005c0f142a9809e0dca153c69d064107262b285f281d305449d7806f09a6060402b836281cb11ac2cb80e481af07242cd80d701d10a7e10f8004852f06e4120428d867205d210cc3390431095e235891f1fc9069e0d3833b017d047e12b83350656047a142c655197109ae6d6826b1e790a0e3498d4b1a36131c104912909ee1972019ce2d006509fe1408d14840b0814005427d866650740f3426d867e14a446c40e3847a038a135d2cb0019035e11680d684c31f24a2c800482b30564aa281af1b52071212ed2a1027d096e54d8ad304fa2a8a12cccdb1b99061eaaf818684af557c3204093aabe024a0acd55f02b10946aaf855a8243557c09040c1aabe0302066d55f019902b6aaf80ac849f557c2774019aabe0062120d55f0a7500ceaaf80328473557c14f4233aabe28f2117d55f08dd08aeaaf858a844f557c4e740e9aabe03a2111d55f12ed087eaaf847683df557c0f74107aabe041a10cd55f055103f6aaf80fc810b557c042420baabe1a92103d55f23e507eeaaf84f083f3557c34d4113aabe044a0fad55f083907ceaaf923e83d7557c4ea41e7aabe28ea0f2d55f28950786aaf856283bb557c40841dbaabe112a0ebd55f25450756aaf83c283a7557c6bf41cdaabe31f20e4d55f07690716aaf8ab08387557c8d041b9aabe27b20dbd55f131106d6aaf9484835f557c57c41abaabe37fa0d3d55f13ed0666aaf91968323557c4c94175aabe26620b9d55f13bd05c6aaf89a882bf557c502414baabe273209bd55f13c904d6aaf91508267557c4cd4127aabe288208fd55f139103feaaf89a281f7557c4d040f1aabe26c206bd55f1359034eaaf8a1c816f557c4e840abaabe287a051c4d5061501ee2ba80b680eb2ec424e8a6880e70e24099406181a600147c99035202240c4813802709d1008e2e08833106e20fc453841318b6135ca8d400f80da008c0078e8104e216dc2dc806124de24546fc40619c0a50746fd400f801e008e74a8e710c62294c74e400f801e01b47408a53086e16dc13882a101e2295413589d1050e02ac03d89eb0aca0cd49b28998801f01b45298e951d3a008c747937d001e022432c8e710c6253441fd85bb0b1215aa007c0231d1e4df407d80d7085a008c747937d1d3e001474e8e95235e035c202883d0f6203ec27d8c2d1ca239c452a863124a2028ca68807500e606d42df80ff088221dc458800f00c23a5a07fce9d1d3e001474a80231d1e46bc41b88a701f64df441980d71ce218c42f686fb29a216fc2de8e5114aa494403a840510c613ec61680611d2e11fc8d4849f09d621cc1df40d79d3a3a5474780ff1d25008e07d8e9d000a3a542198e51004629542128e93234e111c06b40fb9d3a3a5474d811f1d1e39c407d86311d2e049c2148e9309b209c4735829305a639b2093ce6303d603c452a85b7135d03ee0028e8101f60c0c74f40fba8b6094c07d8b2a823f3a7474a83bb26fa110c73886311fc20a4c73640ff930639c2067c0cf001903e62408a5d06562cba067c62b1c6d023e599920a80db294c01c40619bd210f201cd2f510a2018a000c0011ca601b47868039001a294c0a58f0e800301b4786826f1d9615fc776800d00720eec037808f07da3c243579239112e4bd452980011e1e0b840fd80611d9d023e006803900da0eec003800180de3bb4137800d00da000497a8a5305c237e46fd8a811ba623dc2a987c680db09c401c82751ca600840008ecb005e32fc7768275007201b478480891e2215dc4598e5280db09d4729803904e23b2c52985cb023e3c3a000c00106723bb2000c0011e12023c0448f0d00da00e4776826f1d9615fc91c889722d20fb4780832b010d023e03680011e120fdc78680391e2201b40008f091dda09bc765949f05ee227c772883b235e3b040868be680db054c0368e531dda056c7608f11019e549c04740cf80720eec221829b011f0c0477b406d8072000478480891e1a15c4729802114a646fc41a8791001a3c3417085a480033bb40b18e53007209bc76582751e1a15fc63884e9112e00048b4832b04b900e60068eff0136394c0368ec100723c240c0815d01174bd42c3406d8116019407f8ee500da3bda045c0651dee3c441808eec80db0bcc77640399dfe0fc452992f5001a0b84031400787f20ff4266806d25ea09bc0038a5300722e8c9d383c28073366c3c083a51ba6198c14c843d0886146c20a841b026e3412003c3fd036e057c1fe826f00da019c97a802b0072022c04780071efe033c63e847705921e04331814e819f049c5d193a71a3a) (ReplayFast.packedGroup 6 0x92c082806902c60f94354800d0e0e413c085819d0f1e09a482b8077088a10947ec86452a6d058e02e802120d6058c33e93670a9e374c8ab93ae82c7167405d911300ae095433d80a5253207b409e8e6724121562034c2f720ed0086034859902c60fac010904e82c701a40b184430e4a01720b1c05d02f601a402783fb0b1241ac02e8163031e1c9421e418fa5ea017401e800d085a00d40ea83d7082e115c15c85050269058e0c88163204501a61f3904f001a01a421984250e4e3b7a034d2f5001a0f9c827805d07e241ac2cc9071031e4bdc6f2864f00d24f6409894dd26220774832849700c6093ca788ba8831f4bd400683e700ba0fc40c781d5021e0f9c1f88735082a105c2c780fd29c9063e835800d0a62413c832849725ea2f2c9fa81d480bb063c8358f3f042a39ec811815b045a07ec41e87a700ba1c1c14c82ff206d08b611683f120e508b679f82151cf6056c00f83e5209e52443cf87a30f1a1eb4006868720ae10a42128edf0e0e2334838418f842a08c413b82151cf63cfc811801f04623e7463d87a7107a063c11683e7209d08c61188271042a12d42014231845a413c1f3902320e61abc10a8e7b096a060479f815b14ee1b3405d950f046108b61169073042a39ec0188f3f1b8a1e7c3c6823523aa09c47ce4235892a125c83290231e7e123c118c2f5201908b61e384b5042a1664200421581363cfc10a906b208a408c013827520e613a41378f9c842b0fcc8228f3f07ee41cc8ad826f20463e741f6904f042a1f9c41d81fa842b15fc0138087237e20d43c8832d247107ee8228f3f004e46bc83b808920e6456c8df418f90624112010d07300624114027802120ee15dc11a94a120460e4c0bdc7250e0d008601880210112408c8358163196608d43cf87a70a9a1e3441e94511062125c79f80a120c9059e23a855d010219ea0a5ca45037504de136814e821b4bd41dd8a531bea100c0378111021a379430641118f421832086c40300de294c6fa83f90376043456386cd22260f5c2fe869309da136c1c8813e821b01bc5298df509c103d606b847d03f502f605e807901ea294c85940f5a02604347f1826f04ea3e9407a90b0821b0154149826f052a404c85986311dd603847d28291213209d4858857f18f2227c44d87af080d03f64b48730817b026c03cc07914a63a2a03cc0bd00f209da05ece6f017a18b41388e88817b018c03c823a8177006436640a982ee0782042c0190645020600c8a530ad100663d08775006603f404280190e3e0204116828928b1020600c871f09f6552407e8775010a085401984af14a60aac29586730f4202040548c45022202f412089f305bd02a6349808103761a84096810d249645f40a99079214212fc84d85912356018c8a2909e810303e40b3945e8033552407e8775010a08540198a530d261a44155852b0ce61e84394835b003203e45778119249645f4080808115da0ca4054408181020ca40a58b3f13e638c4031408181ae04dc5548b2f170e2e2c5c482e3071604ec0c787cd23de119c43f80bb241e2e048d58062803300cc07e808514a61dd4394835b0f42085434986910a5619cc33382af0232492c8be810100322e24597873906ee2d5a00cc0fd010a12bc3ba82150d221e84019852b0d265524529872905de06ec13982af0ce6492c8be81010556006486b907f219a0414328806f245a3a1c0bd8081217500663d080fd0eea021410a86932a9212bc5298729037608e41418cd300c60064165846b06ee08c2157c7a1006603f43ba80850a5608543499549095e294c39481bb188a09ca141cbcb179213fc55d427386b604b408880bd1a7a002c43a811d05fa20a4537881329fe0ddc17d422d85120b72073c0f902210216aa486730eb6294c07e8775010a13ec394835b00663054307813f00c6053c30187510f421bd406b81d500321dbc1168283073e0b9c1638171105a20942b680b9286e1ed48fa80e704e60aba141c35b11ce12d451b85990f9508b6339860f00c6006404284fb006630540a7875b14a61e8437a813715da2e0428f86eb08a610141e382830e8902160198673182a183c09f8063029e1d6c30187a10d421bd4116954901ae075400c92b9010a147ca778a9517021bac229856d0b82526498e85ee845b19cc3078063182a053c3ad80330f420d6c16281711212242c5548ab3045a0b743b8846905b630f455f42db8d1214f2162c35b006619cc60a860f00c6053c3ad87a106d224f4a2c893f026e2e042348c3d058a0062144c52b042a149c1448cea858b1a2470940fd8dd200cc3d080fd046f0b74a2c40fd80661e8407e80d7046e2064412881f0fa61b9c3748713058a0014096953505b649ec17192bf07360ca459f42e397162e242498aa8858b00cc3d080fd01ae08dc40c8825103e221437386e90e260b8c16d82c500c60064963813715da483a171c48b04c24afc170d2f5043d03f611b8819104a1ba4389871100661e849a09317025a03f4130806305ba1dc4002821f073d08de37386e90e261c4436980330f420b841719341025a098416e800505f608dc17a9317268204b4002821f20210b8637386e90e261b4c3d082e1025a098416e8005039a0bec11b82f5213e11ac162806284c304b413042fda92a291a17dca51023a2a7a171cb8b17a62dac5508abf2772))) (q (ReplayFast.packedGroup 6 0x1c6c0b3808906f209d411683fa82cf088c216850d0e2a1c7c38d8167045b115c957422380320024216850d0e221c7c38d82230cf20a8403386592a6e03b45ad8a0c845706ac120420b82e2082a111c42507f9044697a8110843f4bd412d421da5ea09f210cd2f50519056697a8158834f4bd40d34187a5ea061a049d2f50125085697a825082434bd409040c1a5ea0302066d2f5019902b697a80ac84174bd43064207a5ea08ca0ffd2f5045d07ee97a83a883f34bd411541f5a5ea2d2a0f9d2f51c0907b697a8e1083cf4bd411141e5a5ea11ea0f1d2f50625075e97a820683ab4bd45fa41cda5ea07e20e2d2f503e9070e97a81f2837f4bd40f340bfa5ea02fa0ded2f50bad06de97a81e483634bd40ea41afa5ea292a0ced2f5056d066697a8ac6832f4bd410e418fa5ea07120bed2f5038505ee97a833282f34bd40db4175a5ea51ca0b9d2f5035d05c697a8dfa82d34bd40ba4165a5ea05ca0b1d2f516f9058697a8b7282b74bd45a440d3a5ea034a05bd2f5016d02ae97a80aa82af4bd4594413fa5ea2fc2099d2f517f9045e97a8b50816b4bd45684099a5ea2e92048d2f517e5023e97a8bfe81074bd45a94081a5ea2dfa03fd2f5180500d697a800d006a3b7203bc15702bd018e39a81c927be0f740f140418c560082016d2f5001a00b401aca53032e0082016c00d013639e4016902107ca413401880051dba2cc47eb929704860a440f4402da04241d40168725069d00b604d8e79204241a436690751dba0c640cc818104860bdc80540298b3209d400f82d721d60a641488035214e000c2f08029071200b4181803b9e6a396c75d80231e4500b603c800b20263b447e4802d10d500a691b83031e6a3aec1e28f2280470f0441b88a7107a1ec441991850ae61b7404f945d19c2378c06d939a803f05a4001d0eb0046010416b829106b6007c823802920ea15c400182991fb6170c82380271dc200ec03b953d29a2137436c81bd187e454c91340418362000c17a90248077411c1e28ee0806b008414d90ea805309d473e801f208e000c13890251f3e056c0178a5301ee0082011ca530041007e001802307ea39f400f8271000a43ac8128f9f1dc20a440ad802f1fb60034154808e804741d4001809b1cfa001400f8023001a0aa4529802112a218ac8b283e520a1008e001809b1cfa001483689c102ba060436682a90265006e51a831e800b02d400d803505260a6439280af0046001401d80810cf2195c32c92f5271e00a201dd2f5006a543c14c872500460014057801b052619ec33e86571c0200a609f821f048e288c03792611b1d008e01a8299004619f440e8e011281008e97a8299006a020400d8023008204fc3bd855c80474bd414e8299006a020433c86590cae0a4c014801b0e4a2404697950704e236b46fa80e9043d006e00d80350076008c03180b5085a4bd4a878725001a075420a807d1e760be48044063a5ea008c03f803b00360a7401082930e4a1bd43d0842d001a075c03181bf20823f540138d2880c73cd479185750cc9008e97a807f00c6006c14e8021006a0a4c3928099001a075431592a102fa02d421c84fb012209ac7eb90552086020c01380232419024697a808907de0604062820a80ff4bd401d8063003600d414e8725085202d4219800d03ae07540be83e704d606fc124403ba5ea018c00d803505320a74392803b0852003442881d507ce05f201dd2f5053a008414c82931f96170c39280050036409c2ba8027241a02d44198837107e229c2f786f5007640cc03e84d7199e40ac20a81d5001900ee28d842d09ae333c815401ba5ea0a7401a829900c6006c044885105320a4c01a801b099a024426084cf2432199c05a8261249a00ec03f865f157500a6040809080370a6401a8161010202d412981611e3e00d414c81610102543c3bf9219053a00841498725086602bc21685f103fe08041a881171282006c00290271f9640048158029075615d41de8027150505860b2803481534bd46fc4035853200d439290ea806b0a4c14c8725016a00d4054808125ea02a40b08901043e06840054161a5ea374c09f40a9a5ea161c03180d51202053c164817108da057a01ad2f500de0a64a0e872524c2284409f80b5006a0a4c14c8725057e1d2c31a835701a2250487a8303213d00d697a80630c6618c41498299053a1c940b0813f015218940a880b5006a16e410f842682c34bd40318e01283a37ac90c821903aa4a840a782c91b360734005410f8596057a06ad2f507660a7a054d2f504ba0752048d21f0cf101a652983f101121c94048800d021e09c414880d50fa233cc2d8806908864bd460395270486051c26780cc80d31c94221843d00d202a2087c243011202440f441058e6a043c0b0409187e21c945298443087a090c082808904e216e4054815104fe1f4419f809114ca0a4467e894114aa074a054c2430e4a02a4a93928a815300f40544105a5ea0fac04493df0b6204fc034cd9b059e4a4c15c405da5ea018a010c0211cf609bc0108e7b013601743928edf208a00948118f9d00d241ac0bc83f720e6339435086b9042e244494c82b480d33e740108e7b013601743928edf208a009481184e904ea41ca010c02120e601a4822805d0e4a3b7c383840e80d3408c02e824300ba1674832802120e61c9476f801d201a) (q (ReplayFast.packedGroup 6 0x2600a8017042e0224322843f0192019c0d2800900c1032621f821704aa370c2118061828210ba018c06100621bd4392804f028e01a4529802d03e2003413b80e10cfa19ec10b86a903621b0c1428017002a050490482f080631c940278031028e01a40308a53005a07c4010800d04ee038410b856d00821aa40d885ed002a04240a088a5085e1e4406440618e4a051c0304031800e01a473c814714a6003481087251dba088c1f28243209a402c0188b3105e63f5c148806c828f00340a4814700b905265298725001a013c03480211cf23b7400e83190292410c1f28425209a30ac82a41498e4a3b740278e790aea06520a3ca53008101de0028007028e01dc26784cd02d9051e03b814914a6133415180130a5e051c33e802d02d211c4168880710c1051e5298005099a133c0b8858d028e08aa0b8c00700ee0ff4529800523ba347419f913e80ef13340028a53029205c41f883eb27be01dc2678443028e15041388663052d01de009805d00ee07342348443028e141c55982b3175505c60a484cf02e20fac9ef81e682e3133c0c88005099a001c0b6d29302e209120a4ca53000a1334267800702924a4c0b6843d088605c41f593df21fa4e445224171a7ca29120b6c149252600345298005099a133c00383f102da145c0544149800a001c0a4824502db0fc40068a53099a004c33e805d02d3267c0da82588293294c00284cf000e051c0a2c245048100960008055004a037428b8eab043605120a3c5150885051689380071d5905069ef83e50885006e4b894e929b2006a09ec3030759043665c85df1a090386009946e819f0b2430387fb116a160c31c824d0b32030e0278276817b0a0404340b186e25072057c04f00f1026e0578418812f0064a2d4087800a0a82033c0190a31004e00985130c020014221406194a6110a027c00714a6018413a8067009e02f4002809b0886043421e406784ea09bc5298061009e02f400280211da23e448108025019d018605880610d420014043826f00de019c04b8a452526374c0888677038a195406183710b3d030e35080ad0019025e18f932900360824108855f0aca0a2c09e80968163018435093d5010d01860028087000e294c058826f00de019c13a80c30282154c0708a450a4a1e8415094e9027232a403082d52ab9050600386cb010d02fe05f833503b5030e6e981490186064a09ec41f0ad502c6058826f00de021c09e8019148a4d9c994413d810e046c44680f8819729246138382816302c413a826f00ce01bc0438007009e4a4c6e98d9b11ee044406582550279032e33a928902e206ac51980b9019637cc27d810105d9032e0658a7c822331040a240b184de01bc05880e111ee07940e28291028903860b98151148902c613a826f00de026c00391132452223405880e10d761dfc261848903ad03865298005088613ec21e840501c2044409e85fd0abe1084305411183ae06bc08f82c3274e0b2c0a086b681c303840eb8d1d274e0cfc21140e1827a17f42af92848163001c13a809b07f1021e037808701c209d404d800714a6013c1378ab901624a8446c826d0ac2182a058c0f3138201740d0814f171e267c95b88a8810f00140038a5301c20a8413a8087009e07ec1be837b06e201bc137814515724a4c088869f08aa028c02e83030161044610581111382074c0a78a0702da2f72088c20b03fe071412081bb059238f2070c06f01c20a44043800704de33f455c8d9b07460e940a790eb00ba08043a082c92ab608aa070c291010e0014003806f00ce2ae487580f305020544213814b05c21e841e6805d03a60b2c517408780de021c13780050136001c5298ab9025a1f440d68d9b034203cc435408784de090c0038a5305224a6413a8ab9029a006c522802b82fe0172013c215038a06ea003c00514a601bc1f683f307ee013c1148007017a09bc0158027015205c46cd9293025a024c5f481c924b5009e6c380412085001e1148a5307e610f4221806f07da0fdc1378087000e01043408edc800f09bc0138ef11dba3c0c7668007015208b40b8402781c2086c01388c71d923b1c75c800717ce090c0a3817081c300847798007015205c49499294810f294c012808701c238dc658821b1f6d03860128a53087a038401090211fc253447eb85bb0522025492d81af1c0205c2070ca53088613ec00380e101a605a410c86c1022243748c5867d0156437c38084a6810f294c0208087229e001c31880e1037206ac88f8fc5045b366c949830f025a13e42228092810f294c020802500424adc8268f9b0aea4834419878d22d218240438469061e047c04f81ab1fae0a4470040418c660102114ca5307e610f4221806f07da0fdc02a8001004a0034003826f045a37d41188c110c5a32b41148d5e846344bc88c8fbb078220cc8b48087102e0c3c117c2a3038908b6116912f218e3f84a6881711fee16ec04a925a845b3044650421b84365342114c1670cf9088e392844280d30fdc03441a7805a100a008ced51dc23b647688e4d00223b1a087c1a703b5014e42c9321021e1e840d68de50982003403b822300ba2e444b6896b02be2f945e8822900a60f1c9ef814e844737643d08a7880ef01dc02e410fa642088c3d0810f00b9088e3d08b90843715446504195843606520b3c42d084a143438887150e3e) (ReplayFast.packedGroup 6 0x402081c005005a43ac080c29110d6070491b40ff94a600aa07ec0b9010502f605e814e80b30a8c02c407780ee053a07dc111029d03d6151820681e70a8c0ac40ef82a2053a076c2a3042903ae0d1814e81d3091c0a740e5867e053a071c2a303a90386697814e81bf0a8c0e140d9a106053a06ac2a3037d034e15181bc819f4e2c0a740cd8fa2053a064cd1d029d031e9d3814e81830a8c0c740b9854603ca05bc2a302f102c61518174815b0a8c0b940ab9132053a053d3e5029d028649c814e8123284c0a7408fa542053a041c2bb029d020615e814e80ff098c0a7407d857e053a007c395001d016e1c281f3019a318c05c8d690c0e3f944d5825701ca21f42b6801d23ea160c017857f00b61e7c3d39169114252b419685a280bf017c0054079a9920e0a03ace17026501ce33d80190cf101a60be8bbc80cf516c00c825280cb4d740a7405186ce02e4303838d0ec6014403287fb103e234c15682b122aa09ea032c7d303fa05543ea406381de0432030c0c7133900f60a9823d283a4c1c02c82910e86293415f803d14850166030814f1bd608f46cd85570162038c03788c50af201640ff82270172018c3038065159e2fbc5a78c0116f608840344065847a23142ab80b100de15e411393070ebe038c6cd806516f22d345668bed0db20634110861a80cb155c058823d118a01bc2bc866d00ca2c9c19681f680cb36a459f406383ea023a02cc06f0af208f446280e30162155c6cd8063044a019403380b900b201fc0408091010601a60c682d9065a253202cc22500b2058c09f8117031a084c09d8073103d016628182250cda01a40b08157065a0162034c66d1b52210c25b815a80cf034c05b80ab1b520592032cd9b0aae02c411e88c500c601bc983875f00ca08f4462855700de15e405881d280cb08941c680b908d6033c44287b5241e3f9410684b50366060c09781fc80c701bc2bc821f00c6057c07880fb1b5203fa031d3070ebe038c23580cf110a17147f24061a64637aa02fc1bb02ba02ba026c3d7039203f2024c1bb0012002a014c0270051010e2dc922d08fa0604021823f0891010e01383fb00920f5c021858914a611f40c0805f24360a6421e82b908ae0df458d87191b460334138829103761f440bd8cf28093009c1fd858914a6060408c847d06b6054c0244043804e0fec2c48a5303020464916847d06b6054c0218049809207e40ed81ef020e03d403c9559105a1f4c02684fb00bf0a64221404d838e072c0c580df003a1722021c41701b1009e2dc802707e20f9c1fa83bb008648146cd805f00c20034053839d0322018c22a8bbf000a09c408881c50099018e14c88ce80c30fd41f383f1004e16e40218dd31b360dc402f920514a60184486842904e2018c02380ad0d3e1154467819106720314666863101a5018e9028d9b00c2374c2ce94e9257623dc22a80ad03750186096809280bf48b4622823d0891010e2dc802707e20f9c1fa8043188a1674aa5805f00c206ec09a8299048901861fa83f10086311402f80270776019491685b907ce07e406684610ea205ba02fc47d0812293a021c5b907e20f9c0308043015206e40e1800d08d211ac03a805f14c1010e013829907e206ec03085b90b62009c1f383f5008e0a442ce952704e2010c5df810308a9010e09281bb09561bc4021815900260752030c3f10b720fd40a88a45004e0f9c14c804d8376011c12285cf03b9009e2dc804d07e200141fa80270026374c0308615052e233c1228a55145e0da409c4061804e00141f88a53009a16c458d83f504e2374c009808707ce1674121812d0256067c0a980ed00c2159428581b101d2000485b8fa7037601e4860801d04bd01861fa83f114a609c40268027025a48b40758409048648241f3859d00c2374c009867924ca07a410e81e30375009e02683f104e20f9c1fa867d004e05342ce8243025a102448b81e9149e48b493780c124fa03340db90aa804f0fc4138867d009a0f9c30a81cf21d6168406a83a5074633f43a08201064a009a026c3f114a60014138808707ce0fd43d0847d1b3637942d8867d009a10940318067039e43ac2d0812101e605440a540678486173c48b810f014501364778d11009a10fc2ce8243020249f4a9b4061aa96173a02fc131084a117422d8203284d011e0dd8079001605741228190808729140a590151ffe3e44296901a807b0024508403180fe049c54282c906562c7c0a88b5480130024949803100ee03ca004c00900d2030a004c27114a600ac02f859d008e09c4529824300121c940188043087e01840a08417082a49f4108915700ce00f46cd81d680cf0eec529812d00ae078c0a6859300ca01f44bd805c80c30eec52980610226021c0d8806480c30184094812d0862366c05f89168087017c0238009084a04140218061025a076431e4061807a05dc22440438b3a0eec52982430e4a080c02181130312021c0ef952700ca078402b8265019a06a46e9851a80bf013c13883fd008f09c45298725009e0f940258595088610f4023803d03be076431e84590226021a023c3e5025a04aca7d845900bd0026044804f04ee090c05087250d52294c08581090012090c10b86a9002e4824084810b002a02240278277059a104421780610cf6540402381d902590186529871f02ce1ad4043845f0339)))) (q (q (ReplayFast.packedGroup 5 0x82c23588b6800f000c2dc802714a6046c0804003800e366c0278003000e005601e812c8007001c6cd804f0186001c01980030ca6001a001c007007a000c70090eb002a0164012805c802b0054291806c802b001c055806521d63804002803d1ba64a4c529800b002a453c0f5939f060a1cca001c0070066001c00c8059007a374c02e80250006005c059800a804b0b241208339133d007e16480b500ea058a00cc291000e0dc4002803d1ba64a4c1cb8a53015601fc047842b012607ac00c801f096a00ac01280168057002c4ab8a5c803f4a4c04983ff0b0200ac00f82e905d61594169402b80be37aa00bca53002d007e0f5801f027a0f2410281d08033024c0f5802d0a2e017200bc03b004100566f5811d043d001e00380150012035a00ac015009e294c02b80b9014e017407c8df4802b015c003805b14a6005400c800504aa543c33d8ceb050a005c361802b01f2030c0038a5301de482420c80d28057040421d4017800e035a00aca530042001c027803b0205001e02b805b000e00242ce80c301761b34914812d025219ec6e1808d002e00548a382e51f66013c20080a1052201ba003ca53000e00e401582ff0209001e02d803514a6015c01f83e5000e0a4401b8775010a00642128062806f0014061802b00821b0c039950f006e011c13581af01de099c1728be90161011e17a81870172424c0538517023d0106082830304b2061a01fc3e5099a00b400680190d7e543c01580bf17d2482407c403580ae030c02d8a5301761b349148067006a00fca87867b0d1e013c002882100821094200804b008e00e498282ff0732146c1358099246a065a020c0b91a2203ac17080d0807f00d402d86cd0176015c529950f087605ac0278005264e0644006803905fe018201ac05b0d9a444c91480bb018600d4a87867b01720a4403f809100fa032c0cd8211239d00d602d86cd2226015c0618a53014a013c0028291018a064407f8047007e00346cf80bf25a60134020803481ff015c529804f018a064400280fe820b09ac02e4041801a237418c8041033103fe0068061006a07b4020831880df386c036405780b6134c037805701af013c201406f95de016e07f810500de037c07f806f00b600240278a45080600b42a781f106ca455a037c105017203fc037805b0012090c9d7914326ce069a02dc0ff0342041405c80ff00de311425a8c4902a6041452980210076540414787a101ae016a01dc005005a000c87590a706060bdc148803a820b03fc07793ae8117017c04540cf852202e40674103a026002c010902521d60a440818fc90dea19a2059d53b0cda02cca984101800a) (q (ReplayFast.packedGroup 4 0x10f40c8844d012a254c01180ad00d20302011c0c700ee06c200dc007000616e4529800504e2021c00d8023275e050c1438044804b294c07780bd2769008e2dc8027030202242918a550ba64d941c2401b8006001c52982710246054c01380af0026005c05c8a53017a08da00bd0a90b4e03dc84c40138042404c7c885751a4d001e00185b9002e001c00d80130033291406f80ee80270494001829104e204642dc80490046038c07680130d3e03cc1ba80188047002400185b901060204066813704061d0c90d85470241006e00b800304e20a440038009245a03f200cc07901ea3fac1528faa800f005c0018271003600641ea80068037005c00180090522294c0108271000a04641ad85b9004e166406680110032008c52280a903721a7c303801b14c2354c23588b707c1006e0048de50035008e0579013204a01ec7c88fc9003a0eac2ba8833005e321436e85c3078a008c0358fe11a4e48bc06d953d0682014200cc01700060024021800c802f005c14880030b7209c400c802507d6033c05c8a4500ee03640514025802e0a4400185b904e2009c0128137018e03a455b4025816e037c02f4019802e0a440018271142203f200bc35b000616e42cc8271052200a40448525030203140c885b10cfa4d9c00987a1012e0a9c53980e101ce) (ReplayFast.packedGroup 3 0x16e4003801b0022291405481b901de0b2408a4011801604640248011001302e400580030b7209c4002800914a6001c043801b004e032407280c7089a14a488281208023002c08c8049015e000c2dc8271000a00245298007010e09e400d8027004200448098f912022004c81281e9003a15d4642870129d20094029807126c20b0425e8c4d14fd002e00d80030b7209c400c85b1001629149b382a68017294c00180070036001400c808904e2009c057800b00be004c0c88017016e037417c80ef017a331c7714019800616e4138800514a6001c043801b005200640e782d7005216e40138599011612d4ab382450ba6))) (q (ReplayFast.packedGroup 2 0x366c0138a5306e20a4400583eb0002024c04d89530139000602a8001030a007c04f80f1023a3ca2005d53b155900260038d9b000a00f40a24007809e000c2dc801b001609c42d88007001229141b282a68013002c0018271000a04645298049001202bc013802120263b447c88575041e0032003c00b0006) (q (ReplayFast.packedGroup 1 0x600080071b360052000c007000616e46e980290012148c138803d01f6016411783390062003c0039293000616e413880fb00521a7c06a8059000a) (ReplayFast.packedGroup 0 0x4f0002000c2dc8653000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37644 : (runProg 6 (evenMask 217) (s37644,get4 s37644 0) p37644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h82 h84 h86 h88 h90 h92 h100 h102 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7490 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4886 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5871,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6616,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3760,(R Z7577 u92 92),(R u1 Z212 1)⟩,⟨(R u86 Z1051 86),Z5054,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2108 u42 42),Z6090,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6818 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4120,Z7728,(R u1 Z421 1)⟩,⟨(R u26 Z1301 26),(R (R Z5488 u42 42) u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2358,Z6300,Z2358,Z2358⟩,⟨Z3195,(R Z7002 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z615 u92 92),Z4720,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u86 Z1546 86),(R (R Z5725 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2606 49),(R Z6450 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3297 127),(R Z7156 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z7509 u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4903,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5974 u88 88),Z1911,Z1911⟩,⟨Z2855,Z6656,Z2855,Z2855⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3800,(R Z7637 u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5134,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2210,(R Z6124 u92 92),Z2210,Z2210⟩,⟨Z3071,(R Z6841 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z481 u42 42),Z4440,(R Z7818 u104 104),(R Z481 u42 42)⟩,⟨(R Z1389 u92 92),Z5587,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,Z7067,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),Z4755,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1631,Z5749,Z1631,Z1631⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6486 u92 92),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3352,Z7331,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7527 u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z792 79),Z4964,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1975 102),Z6010,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6700,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R (R Z7667 u92 92) u104 104),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R (R Z5175 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2273 100),Z6168,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3108,(R Z6894 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4528 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1465,(R (R Z5635 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2492,(R Z6370 u88 88),Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R Z7094 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z5833,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6532,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,Z7389,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3696,(R (R Z7550 u88 88) u104 104),(R u84 Z173 84)⟩,⟨(R u84 Z948 84),Z5008,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2028 u104 104),Z6050,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6741 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z369,Z3886,(R Z7687 u92 92),Z369⟩,⟨Z1273,Z5441,Z1273,Z1273⟩,⟨Z2312,(R Z6266 u104 104),Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R Z6958 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z582,(R (R Z4660 u42 42) u106 106),Z582,Z582⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6402 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7118,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,Z4847,Z717,Z717⟩,⟨Z1808,(R (R Z5850 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2753,Z6572,Z2753,Z2753⟩,⟨Z3498,(R Z7423 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z7497 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4891,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R Z5899 u88 88),Z1886,Z1886⟩,⟨(R u63 Z2820 63),Z6624,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,Z7596,(R u65 Z226 65)⟩,⟨(R u86 Z1058 86),Z5091,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2128,Z6098,Z2128,Z2128⟩,⟨(R u63 Z3031 63),(R Z6826 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4161 u42 42) u106 106),(R Z7741 u104 104),(R u65 Z434 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z5492 u42 42) u106 106),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2377,Z6308,Z2377,Z2377⟩,⟨Z3199,(R Z7017 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z619 15),Z4736,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5733 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6456 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3316,Z7166,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7513 u88 88),Z88⟩,⟨(R u15 Z764 15),(R (R Z4914 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),(R Z5982 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2870,Z6672,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z277 102),Z3816,(R Z7641 u92 92),(R u102 Z277 102)⟩,⟨Z1136,(R (R Z5141 u42 42) u106 106),Z1136,Z1136⟩,⟨Z2217,Z6132,Z2217,Z2217⟩,⟨Z3086,(R Z6865 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z4460,(R Z7826 u104 104),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R u26 Z1395 26),Z5595,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6344,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,(R Z7075 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4761 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5817 u42 42) u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2678,Z6494,Z2678,Z2678⟩,⟨Z3372,(R Z7338 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R Z7532 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4987,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1980,Z6020,Z1980,Z1980⟩,⟨(R u49 Z2920 49),Z6712,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R (R Z7671 u92 92) u104 104),(R u79 Z341 79)⟩,⟨Z1192,Z5185,Z1192,Z1192⟩,⟨(R u100 Z2277 100),(R Z6240 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3119 u92 92),(R Z6920 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4621 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5640,Z1471,Z1471⟩,⟨(R Z2504 u104 104),(R (R Z6376 u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨Z1782,(R (R Z5838 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3439,(R (R Z7399 u88 88) u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3716,(R Z7558 u88 88),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),(R (R Z5029 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2040,Z6060,Z2040,Z2040⟩,⟨Z2966,Z6747,Z2966,Z2966⟩⟩,⟨⟨Z380,Z4008,Z7707,Z380⟩,⟨(R (R Z1282 u81 81) u90 90),Z5450,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2318,Z6276,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6971 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,(R (R Z4668 u42 42) u106 106),Z588,Z588⟩,⟨(R u26 Z1512 26),(R (R Z5688 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,Z4855,Z721,Z721⟩,⟨(R u100 Z1848 100),Z5855,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2775 u22 22),Z6584,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3506,(R Z7429 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7501 u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4895,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z5942,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6636 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7629,(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5099,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2134 u106 106),Z6110,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6830,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R Z7753 u104 104),(R u65 Z446 65)⟩,⟨Z1343,Z5497,Z1343,Z1343⟩,⟨Z2384,Z6316,Z2384,Z2384⟩,⟨Z3209,(R Z7021 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),Z4743,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5737 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R Z7308 u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7517 u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),Z4919,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),Z5990,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2875,Z6680,Z2875,Z2875⟩⟩,⟨⟨(R u102 Z288 102),Z3829,(R Z7649 u92 92),(R u102 Z288 102)⟩,⟨Z1154,Z5147,Z1154,Z1154⟩,⟨Z2240,Z6148,Z2240,Z2240⟩,⟨Z3092,Z6874,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4488 u42 42) u106 106),(R Z7831 u104 104),(R u15 Z513 15)⟩,⟨Z1401,Z5604,Z1401,Z1401⟩,⟨Z2465,(R (R Z6354 u88 88) u92 92),Z2465,Z2465⟩,⟨(R u63 Z3233 63),(R (R Z7083 u88 88) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z679,Z4766,Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5821 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6514,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R Z7538 u88 88),Z146⟩,⟨Z935,(R (R Z4995 u42 42) u106 106),Z935,Z935⟩,⟨Z2001,Z6030,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6720,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3876,(R Z7679 u92 92),Z349⟩,⟨(R (R Z1205 u20 20) u22 22),Z5190,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2287,(R Z6248 u92 92),Z2287,Z2287⟩,⟨(R Z3123 u92 92),(R (R Z6947 u88 88) u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z562,Z4640,Z562,Z562⟩,⟨Z1494,Z5650,Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z6386 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7110 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,Z4835,Z703,Z703⟩,⟨(R Z1787 u36 36),(R (R Z5842 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z6556,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,(R (R Z7404 u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3733,(R Z7562 u88 88),Z194⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z5037 u42 42) u106 106),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6068,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2986 u42 42),(R Z6795 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4052,(R Z7715 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1287 u81 81),(R (R Z5457 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6979 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R u86 Z1528 86),(R (R Z5692 u42 42) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2544 49),Z6434,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7126,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4876 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1858 100),Z5860,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6594,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,(R Z7446 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z4899,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),Z5966,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),(R Z6646 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3794,(R Z7633 u92 92),Z247⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5120 u42 42) u106 106),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2193,Z6118,Z2193,Z2193⟩,⟨(R u127 Z3057 127),Z6834,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R Z4344 u42 42) u106 106),(R Z7779 u104 104),Z459⟩,⟨Z1362,Z5505,Z1362,Z1362⟩,⟨(R u102 Z2394 102),(R Z6324 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3219,(R Z7056 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z643,Z4748,Z643,Z643⟩,⟨Z1617,Z5743,Z1617,Z1617⟩,⟨Z2647,(R Z6476 u92 92),Z2647,Z2647⟩,⟨Z3326,(R (R Z7313 u88 88) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R Z7521 u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),(R (R Z4959 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6000,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2884,Z6688,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R Z7655 u92 92),(R u15 Z308 15)⟩,⟨Z1174,Z5169,Z1174,Z1174⟩,⟨Z2249,Z6160,Z2249,Z2249⟩,⟨Z3096,Z6885,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z530 15),Z4508,Z7848,(R u15 Z530 15)⟩,⟨(R u26 Z1410 26),(R (R Z5625 u42 42) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2476,(R Z6362 u88 88),Z2476,Z2476⟩,⟨(R u63 Z3239 63),(R Z7090 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z686,Z4802,Z686,Z686⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6524,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3408,(R Z7378 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3688,(R (R Z7546 u88 88) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z939 u20 20),Z5001,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2016,Z6042,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6730,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z359,Z3881,(R Z7683 u92 92),Z359⟩,⟨(R u26 Z1236 26),Z5432,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6954 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z578,(R (R Z4653 u42 42) u106 106),Z578,Z578⟩,⟨Z1499,Z5658,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6394 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z7114 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R (R Z4842 u42 42) u106 106),Z710,Z710⟩,⟨(R u100 Z1797 100),(R (R Z5846 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),Z6564,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,(R Z7409 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R Z7567 u92 92),(R u1 Z201 1)⟩,⟨Z1023,(R (R Z5041 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2099,Z6080,Z2099,Z2099⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z6803 u88 88),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z406,(R (R Z4096 u42 42) u106 106),Z7724,Z406⟩,⟨(R u26 Z1294 26),Z5462,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3185,Z6987,Z3185,Z3185⟩⟩,⟨⟨Z606,Z4696,Z606,Z606⟩,⟨Z1536,Z5703,Z1536,Z1536⟩,⟨Z2594,Z6444,Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z7144,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4882,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5867,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6604 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3539,(R Z7472 u104 104),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7491 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4887 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5872,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R Z7581 u104 104),(R u1 Z213 1)⟩,⟨(R u86 Z1052 86),Z5055,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2121,Z6092,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4140,Z7730,(R u1 Z424 1)⟩,⟨(R u26 Z1304 26),(R (R Z5489 u42 42) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2364,(R Z6302 u92 92),Z2364,Z2364⟩,⟨Z3196,Z7006,Z3196,Z3196⟩⟩,⟨⟨(R Z616 u92 92),Z4724,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1549 u90 90),Z5728,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2609 49),(R Z6451 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),(R Z7157 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7510 u88 88) u92 92),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4906,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5976 u88 88),Z1923,Z1923⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3810,(R Z7638 u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨Z2211,Z6126,Z2211,Z2211⟩,⟨Z3073,Z6855,Z3073,Z3073⟩⟩,⟨⟨Z486,(R (R Z4444 u42 42) u106 106),(R Z7823 u104 104),Z486⟩,⟨(R Z1390 u92 92),(R (R Z5591 u42 42) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z7068 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),Z4756,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5750,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6488 u92 92),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3353,(R Z7332 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R Z7528 u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z793 79),Z4965,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6012,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6702,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R (R Z7668 u92 92) u104 104),(R u79 Z334 79)⟩,⟨Z1181,(R (R Z5176 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2274,Z6234,Z2274,Z2274⟩,⟨Z3109,Z6898,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z544 79),Z4537,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1467,(R (R Z5636 u42 42) u106 106),Z1467,Z1467⟩,⟨(R Z2501 u104 104),(R Z6372 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3250 127),(R Z7095 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4810,Z692,Z692⟩,⟨(R (R Z1736 u36 36) u42 42),Z5834,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6534,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,Z7391,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3697,(R (R Z7551 u88 88) u104 104),(R u84 Z175 84)⟩,⟨(R u84 Z949 84),Z5009,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,Z6052,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z372,Z3992,(R Z7690 u104 104),Z372⟩,⟨Z1274,Z5442,Z1274,Z1274⟩,⟨Z2313,(R Z6268 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R Z6959 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z585,(R (R Z4661 u42 42) u106 106),Z585,Z585⟩,⟨(R u26 Z1506 26),(R (R Z5680 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2532 113),(R Z6404 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7119,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z4851,Z718,Z718⟩,⟨Z1817,(R (R Z5851 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2755,(R Z6574 u104 104),Z2755,Z2755⟩,⟨Z3500,(R Z7424 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7498 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4892,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1891,Z5918,Z1891,Z1891⟩,⟨(R u63 Z2821 63),Z6628,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7611,(R u65 Z227 65)⟩,⟨(R u86 Z1059 86),(R (R Z5095 u42 42) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2130 u106 106),Z6100,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3035 63),(R Z6827 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4163 u42 42) u106 106),(R Z7749 u104 104),(R u65 Z437 65)⟩,⟨(R u26 Z1311 26),(R (R Z5493 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2378,Z6310,Z2378,Z2378⟩,⟨Z3200,(R Z7018 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),Z4738,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5734 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6458 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z7170,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R Z7514 u88 88),(R u1 Z89 1)⟩,⟨(R u15 Z765 15),Z4915,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),(R Z5984 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2871,Z6674,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z281 86),Z3817,(R Z7642 u92 92),(R u86 Z281 86)⟩,⟨Z1141,Z5144,Z1141,Z1141⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3087,(R Z6866 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z4464,(R Z7827 u104 104),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u26 Z1397 26),Z5596,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6348,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,Z7077,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),Z4763,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5818 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2680 84),Z6496,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3373,(R Z7342 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7533 u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4988,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1983,Z6022,Z1983,Z1983⟩,⟨(R u49 Z2921 49),Z6713,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R (R Z7672 u92 92) u104 104),(R u79 Z343 79)⟩,⟨Z1202,Z5187,Z1202,Z1202⟩,⟨Z2278,Z6242,Z2278,Z2278⟩,⟨(R Z3120 u92 92),(R Z6925 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4624 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5647,Z1478,Z1478⟩,⟨(R Z2505 u104 104),(R Z6380 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3254 127),(R Z7107 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4830,Z696,Z696⟩,⟨Z1783,(R (R Z5839 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6544 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3445,(R Z7400 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3719,(R Z7559 u88 88),(R u100 Z185 100)⟩,⟨(R u84 Z953 84),Z5032,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2050,Z6062,Z2050,Z2050⟩,⟨(R u26 Z2969 26),Z6768,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z390,(R (R Z4023 u42 42) u106 106),(R Z7712 u104 104),Z390⟩,⟨(R (R Z1283 u81 81) u90 90),Z5451,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2319,Z6278,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6972 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z589,(R (R Z4669 u42 42) u106 106),Z589,Z589⟩,⟨(R u26 Z1513 26),(R (R Z5689 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6412,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3270 63),Z7123,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,Z4856,Z722,Z722⟩,⟨(R u100 Z1852 100),Z5857,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6588,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3517,(R Z7433 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R Z7502 u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),Z4896,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),Z5954,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6640 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7630,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5100,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2135,Z6112,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6831,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,Z7766,(R u65 Z449 65)⟩,⟨Z1349,Z5499,Z1349,Z1349⟩,⟨(R u102 Z2388 102),Z6318,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3210,Z7034,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4744 u42 42) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5739,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6472 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3321,(R Z7309 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R Z7518 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z785 79),Z4953,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),Z5994,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2878,Z6682,Z2878,Z2878⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3830,(R Z7650 u92 92),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1155,(R (R Z5165 u42 42) u106 106),Z1155,Z1155⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z3093,Z6875,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),Z4492,(R Z7832 u104 104),(R u15 Z518 15)⟩,⟨Z1404,Z5605,Z1404,Z1404⟩,⟨Z2468,(R (R Z6356 u88 88) u92 92),Z2468,Z2468⟩,⟨(R u63 Z3235 63),(R Z7084 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z680,Z4767,Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5822 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2690 100),Z6518,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3395,(R Z7363 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R Z7539 u88 88) u104 104),Z152⟩,⟨Z936,Z4998,Z936,Z936⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6724 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3878,(R Z7680 u92 92),Z354⟩,⟨(R Z1207 u20 20),Z5191,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2288 100),Z6250,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3124,(R Z6948 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z565,Z4644,Z565,Z565⟩,⟨Z1495,Z5651,Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6388 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z4836,Z704,Z704⟩,⟨(R Z1788 u36 36),(R (R Z5843 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z6558,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R Z7406 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R Z7564 u88 88),(R u1 Z195 1)⟩,⟨(R u84 Z1006 84),(R (R Z5038 u42 42) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z2992,(R (R Z6799 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4072,(R Z7716 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1289 26),Z5458,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6980 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z595,Z4680,Z595,Z595⟩,⟨Z1530,Z5695,Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6438,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7127,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1859 100),Z5861,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2782 102),Z6596,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3525,Z7467,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3591,(R (R Z7506 u88 88) u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z757 79),Z4900,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),Z5968,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),(R Z6648 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3795,(R Z7634 u92 92),Z249⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5124,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6835,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4356,(R Z7780 u104 104),(R u26 Z462 26)⟩,⟨Z1364,Z5506,Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z6328,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3220,Z7057,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),Z4749,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1627,Z5744,Z1627,Z1627⟩,⟨Z2652,(R Z6480 u92 92),Z2652,Z2652⟩,⟨Z3327,(R Z7317 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z7522 u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z4960,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6002 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2906 u104 104),Z6692,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R Z7656 u92 92),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R Z5172 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2252,Z6162,Z2252,Z2252⟩,⟨Z3097,(R Z6887 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z531 15),Z4512,Z7849,(R u15 Z531 15)⟩,⟨Z1413,(R (R Z5632 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2477,(R Z6364 u88 88),Z2477,Z2477⟩,⟨(R u63 Z3242 63),(R Z7091 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z688,(R (R Z4806 u42 42) u106 106),Z688,Z688⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,⟨Z2700,Z6526,Z2700,Z2700⟩,⟨Z3417,(R Z7380 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3690,(R (R Z7547 u88 88) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z5004,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),Z6044,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6734 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z3882,(R Z7684 u92 92),Z364⟩,⟨(R u26 Z1238 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2301,Z6260,Z2301,Z2301⟩,⟨(R u63 Z3137 63),(R Z6955 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R (R Z4656 u42 42) u106 106),Z579,Z579⟩,⟨Z1500,Z5659,Z1500,Z1500⟩,⟨(R u49 Z2520 49),(R Z6396 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3262 127),(R Z7115 u92 92),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z714,Z4844,Z714,Z714⟩,⟨(R u100 Z1798 100),(R (R Z5847 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R Z7410 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3756,(R (R Z7571 u92 92) u104 104),(R u1 Z206 1)⟩,⟨Z1038,Z5051,Z1038,Z1038⟩,⟨Z2102,Z6082,Z2102,Z2102⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z6804 u88 88),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,Z7725,(R u1 Z408 1)⟩,⟨(R u26 Z1295 26),Z5463,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2348,(R Z6294 u88 88),Z2348,Z2348⟩,⟨Z3188,Z6988,Z3188,Z3188⟩⟩,⟨⟨(R Z612 u92 92),Z4708,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u86 Z1540 86),Z5704,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2596 49),Z6445,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),(R Z7153 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4883 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5868,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2793 102),Z6608,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3542,(R Z7473 u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R (R Z7494 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R (R Z4888 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z5882,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6620,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7587,(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),Z5056,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2122,Z6094,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z6824 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4144,Z7731,(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),(R (R Z5490 u42 42) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6304 u92 92),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3197,Z7008,Z3197,Z3197⟩⟩,⟨⟨(R Z617 u92 92),Z4732,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1553,Z5729,Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6452 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z7164,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z7511 u88 88) u92 92),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4909,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),Z5978,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2860,Z6664,Z2860,Z2860⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3811,(R Z7639 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨Z1130,Z5136,Z1130,Z1130⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨Z3082,Z6862,Z3082,Z3082⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z4448,(R Z7824 u104 104),(R (R Z506 u66 66) u90 90)⟩,⟨(R Z1392 u92 92),Z5593,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R Z7070 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5751,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6490 u92 92),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3357,(R Z7333 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R Z7529 u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z794 79),Z4980,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u104 104),Z6704,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R (R Z7669 u92 92) u104 104),(R u79 Z335 79)⟩,⟨Z1190,(R (R Z5177 u42 42) u106 106),Z1190,Z1190⟩,⟨Z2275,Z6236,Z2275,Z2275⟩,⟨Z3111,Z6900,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z545 79),Z4539,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1469,(R (R Z5637 u42 42) u106 106),Z1469,Z1469⟩,⟨(R Z2502 u104 104),(R (R Z6373 u88 88) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3251 127),Z7096,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4811,Z693,Z693⟩,⟨(R (R Z1737 u38 38) u42 42),Z5835,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2712 49),Z6536,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3434,Z7395,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3701,(R Z7555 u88 88),(R u100 Z176 100)⟩,⟨(R u84 Z950 84),Z5010,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2038,(R Z6054 u92 92),Z2038,Z2038⟩,⟨Z2961,Z6745,Z2961,Z2961⟩⟩,⟨⟨Z377,Z4005,Z7700,Z377⟩,⟨Z1277,Z5443,Z1277,Z1277⟩,⟨Z2314,Z6272,Z2314,Z2314⟩,⟨(R u127 Z3152 127),(R Z6964 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,(R (R Z4664 u42 42) u106 106),Z586,Z586⟩,⟨(R u26 Z1507 26),Z5682,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),Z6406,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),Z7120,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,(R (R Z4852 u42 42) u106 106),Z719,Z719⟩,⟨(R u100 Z1846 100),(R (R Z5852 u42 42) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2764,(R Z6576 u104 104),Z2764,Z2764⟩,⟨Z3501,(R Z7426 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R Z7499 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4893,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z5922,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6632 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R Z7613 u104 104),(R u65 Z232 65)⟩,⟨Z1063,Z5097,Z1063,Z1063⟩,⟨(R Z2131 u106 106),Z6106,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6828 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u42 42) u106 106),(R Z7751 u104 104),(R u65 Z440 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5495,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u102 Z2382 102),Z6312,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z7019 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4739,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5735 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6460 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,Z7171,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R (R Z7515 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R u15 Z766 15),Z4917,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5985,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2872,Z6676,Z2872,Z2872⟩⟩,⟨⟨(R u102 Z282 102),Z3823,(R (R Z7645 u92 92) u104 104),(R u102 Z282 102)⟩,⟨Z1142,Z5145,Z1142,Z1142⟩,⟨Z2237,Z6140,Z2237,Z2237⟩,⟨Z3089,(R Z6867 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),Z4468,(R Z7828 u104 104),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z5600,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,Z7081,Z3229,Z3229⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5819 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6504,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3375,Z7348,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3663,(R Z7536 u88 88),Z139⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨Z1984,Z6024,Z1984,Z1984⟩,⟨(R u49 Z2927 49),(R Z6717 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7674 u92 92),(R u79 Z344 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5188,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u100 Z2285 100),Z6244,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3121 u92 92),Z6929,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z556 79),Z4628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z5648,Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z6382 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7108 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R (R Z4831 u42 42) u106 106),Z697,Z697⟩,⟨Z1785,(R (R Z5840 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,(R Z7401 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3722,(R Z7560 u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z969 u81 81),Z5033,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6064,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u26 Z2978 26),Z6782,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4024 u42 42) u106 106),(R Z7713 u104 104),(R Z400 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5452,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,(R (R Z4671 u42 42) u106 106),Z590,Z590⟩,⟨Z1516,(R (R Z5690 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7124,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z723,Z4857,Z723,Z723⟩,⟨(R u100 Z1853 100),Z5858,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6590,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3519,(R Z7437 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R (R Z7503 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),Z4897,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),Z5956,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),(R Z6642 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7631,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5101,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2189,(R Z6114 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6832 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,Z7768,(R u65 Z452 65)⟩,⟨Z1350,Z5503,Z1350,Z1350⟩,⟨(R u102 Z2389 102),Z6320,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3215,Z7035,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),Z4745,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5740,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6473 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R Z7310 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R Z7519 u88 88),(R u1 Z102 1)⟩,⟨(R u79 Z786 79),Z4954,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2880,Z6684,Z2880,Z2880⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3831,(R Z7651 u92 92),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1167,Z5166,Z1167,Z1167⟩,⟨Z2242,Z6152,Z2242,Z2242⟩,⟨Z3094,Z6876,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z519 15),Z4496,Z7846,(R u15 Z519 15)⟩,⟨(R u26 Z1406 26),Z5606,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2469,(R Z6358 u88 88),Z2469,Z2469⟩,⟨(R u63 Z3237 63),(R Z7085 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4800,Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2691 84),Z6520,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3397,Z7365,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3684,(R Z7543 u88 88),(R Z162 u20 20)⟩,⟨Z937,Z4999,Z937,Z937⟩,⟨Z2003,Z6038,Z2003,Z2003⟩,⟨(R u113 Z2943 113),Z6726,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,Z3879,(R Z7681 u92 92),Z356⟩,⟨(R (R Z1208 u20 20) u22 22),Z5192,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2291 u106 106),Z6252,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6949 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,Z4648,Z567,Z567⟩,⟨Z1496,Z5652,Z1496,Z1496⟩,⟨(R u49 Z2516 49),(R Z6390 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),(R Z7112 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4837,Z708,Z708⟩,⟨(R Z1789 u36 36),(R (R Z5844 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6560,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z7407 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3739,(R Z7565 u88 88),(R u1 Z199 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z5039 u42 42) u106 106),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2095,(R Z6074 u104 104),Z2095,Z2095⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6801 u88 88),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4076,(R Z7717 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1291 26),Z5460,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3177,(R Z6981 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z602,Z4688,Z602,Z602⟩,⟨(R u86 Z1534 86),Z5700,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),Z6440,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z7130 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4880,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1860 100),Z5863,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u86 Z2783 86),Z6600,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3536,(R Z7469 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7507 u88 88) u92 92),(R u1 Z36 1)⟩,⟨Z758,Z4901,Z758,Z758⟩,⟨(R u102 Z1906 102),Z5970,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z6652 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z258,Z3797,(R Z7635 u92 92),Z258⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5125,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2204,(R Z6121 u92 92),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6837,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4360,Z7788,(R u26 Z471 26)⟩,⟨Z1366,Z5507,Z1366,Z1366⟩,⟨Z2401,Z6330,Z2401,Z2401⟩,⟨Z3221,(R Z7061 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),Z4750,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R Z2668 u36 36),(R Z6482 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,(R Z7318 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z7523 u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z790 79),Z4962,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6004 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2907 u88 88),Z6696,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,(R Z7659 u92 92),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z5173 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2261,Z6164,Z2261,Z2261⟩,⟨Z3099,(R Z6889 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z536,(R (R Z4525 u42 42) u106 106),Z7852,Z536⟩,⟨Z1447,(R (R Z5633 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2478,(R Z6366 u88 88),Z2478,Z2478⟩,⟨(R u63 Z3247 63),(R Z7092 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4807,Z689,Z689⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5831,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6528,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R Z7381 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3691,(R (R Z7548 u88 88) u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z5005 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),(R Z6046 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6736 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z365,Z3883,(R Z7685 u92 92),Z365⟩,⟨(R u26 Z1241 26),Z5439,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2302,Z6262,Z2302,Z2302⟩,⟨(R u63 Z3138 63),(R Z6956 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z580,(R (R Z4657 u42 42) u106 106),Z580,Z580⟩,⟨(R u26 Z1501 26),Z5660,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2524 49),(R Z6398 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7116 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4845,Z715,Z715⟩,⟨(R u100 Z1799 100),(R (R Z5848 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R Z7416 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3758,(R Z7573 u92 92),(R u1 Z207 1)⟩,⟨(R Z1046 u22 22),Z5052,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u42 42),Z6084,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z6805 u88 88),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u1 Z414 1),Z4108,Z7726,(R u1 Z414 1)⟩,⟨(R u26 Z1298 26),(R (R Z5481 u42 42) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2351,(R Z6296 u88 88),Z2351,Z2351⟩,⟨Z3191,Z6991,Z3191,Z3191⟩⟩,⟨⟨Z613,Z4712,Z613,Z613⟩,⟨(R u86 Z1541 86),Z5705,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2597 49),Z6447,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),(R Z7154 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4884 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5869,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u86 Z2794 86),Z6610,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3543,Z7482,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R Z7496 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),Z4890,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z5890,Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6622,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R Z7590 u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1057 86),Z5090,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2125,Z6096,Z2125,Z2125⟩,⟨(R u63 Z3030 63),(R Z6825 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z429,Z4160,(R Z7734 u104 104),Z429⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R Z5491 u42 42) u106 106),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u102 Z2376 102),Z6306,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3198,Z7015,Z3198,Z3198⟩⟩,⟨⟨Z618,Z4733,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5732 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6454 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),Z7165,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7512 u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),Z4910,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),Z5980,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2862,Z6668,Z2862,Z2862⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3813,(R Z7640 u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨Z2214,Z6130,Z2214,Z2214⟩,⟨Z3085,(R Z6864 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4456,(R Z7825 u104 104),(R (R Z507 u66 66) u106 106)⟩,⟨Z1393,Z5594,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6342,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3226,Z7071,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),Z4760,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),Z5752,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6492 u92 92),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3359,(R (R Z7336 u92 92) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R Z7530 u88 88),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4984 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6018,Z1978,Z1978⟩,⟨Z2912,Z6708,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R (R Z7670 u92 92) u104 104),(R u79 Z340 79)⟩,⟨Z1191,Z5184,Z1191,Z1191⟩,⟨(R u100 Z2276 100),(R Z6238 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3118,(R Z6918 u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z550 79),Z4544,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5639,Z1470,Z1470⟩,⟨Z2503,(R (R Z6374 u88 88) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3252 127),(R Z7100 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4812,Z694,Z694⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R u49 Z2713 49),Z6538,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3437,Z7397,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3703,(R Z7556 u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z951 84),Z5011,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2039,(R Z6056 u92 92),Z2039,Z2039⟩,⟨Z2965,Z6746,Z2965,Z2965⟩⟩,⟨⟨Z378,Z4007,(R Z7705 u104 104),Z378⟩,⟨Z1280,(R (R Z5447 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2317,Z6274,Z2317,Z2317⟩,⟨(R u127 Z3153 127),Z6970,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z587,(R (R Z4665 u42 42) u106 106),Z587,Z587⟩,⟨Z1510,(R (R Z5687 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6408,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z7121 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4853,Z720,Z720⟩,⟨(R u100 Z1847 100),Z5853,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2774 u38 38),Z6580,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3505,(R (R Z7427 u92 92) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7500 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4894,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R Z5926 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6634 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R Z7617 u104 104),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),Z5098,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2133 u106 106),Z6108,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),Z6829,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R Z7752 u104 104),(R u65 Z441 65)⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z6314,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3203,(R Z7020 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),Z4740,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5736 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6464 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,Z7172,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7516 u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),Z4918,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z5988,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2873,Z6678,Z2873,Z2873⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3826,(R Z7647 u92 92),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1153,Z5146,Z1153,Z1153⟩,⟨Z2238,(R Z6144 u104 104),Z2238,Z2238⟩,⟨Z3091,(R Z6868 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z512,Z4484,(R Z7830 u104 104),Z512⟩,⟨Z1400,(R (R Z5601 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2454,(R Z6352 u88 88),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z7082 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,Z4765,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5820 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6508 u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3378,(R Z7355 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z7537 u88 88),Z141⟩,⟨Z934,Z4991,Z934,Z934⟩,⟨Z1999,Z6028,Z1999,Z1999⟩,⟨(R u49 Z2929 49),(R Z6719 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7678 u92 92),(R u79 Z346 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5189,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u100 Z2286 100),(R Z6246 u92 92),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3122 u92 92),(R Z6939 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z5649,Z1490,Z1490⟩,⟨(R u49 Z2510 49),(R Z6384 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z7109 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4834,Z702,Z702⟩,⟨(R Z1786 u36 36),(R (R Z5841 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),Z6552,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R Z7403 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3725,(R Z7561 u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z5036 u42 42) u106 106),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6066,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u26 Z2980 26),(R (R Z6794 u88 88) u92 92),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4040,(R Z7714 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5453,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2338,Z6282,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6977 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z591,(R (R Z4672 u42 42) u106 106),Z591,Z591⟩,⟨(R u26 Z1519 26),(R (R Z5691 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2543 49),Z6430,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7125,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4858,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1854 100),Z5859,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6592,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3521,Z7439,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7504 u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z4898,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),Z5960,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),(R Z6644 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3793,Z7632,Z244⟩,⟨(R u86 Z1110 86),Z5116,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2191,(R Z6116 u88 88),Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z6833,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4328,(R Z7778 u104 104),Z455⟩,⟨Z1356,Z5504,Z1356,Z1356⟩,⟨Z2390,(R Z6322 u104 104),Z2390,Z2390⟩,⟨Z3216,Z7036,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨Z2645,(R Z6474 u92 92),Z2645,Z2645⟩,⟨Z3325,(R Z7311 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R Z7520 u88 88),(R u1 Z103 1)⟩,⟨(R u79 Z787 79),Z4955,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1970 102),Z5998,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2883,Z6686,Z2883,Z2883⟩⟩,⟨⟨Z300,Z3832,(R (R Z7653 u92 92) u104 104),Z300⟩,⟨Z1168,Z5168,Z1168,Z1168⟩,⟨Z2248,Z6156,Z2248,Z2248⟩,⟨Z3095,Z6881,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z524 15),Z4500,Z7847,(R u15 Z524 15)⟩,⟨(R u26 Z1407 26),Z5607,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2475,(R Z6360 u88 88),Z2475,Z2475⟩,⟨(R u63 Z3238 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z685,Z4801,Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5825,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6522,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3399,Z7368,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3686,(R Z7544 u88 88),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),Z5000,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,Z6040,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6727,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,Z3880,(R Z7682 u92 92),Z357⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,(R (R Z4652 u42 42) u106 106),Z573,Z573⟩,⟨Z1497,(R (R Z5656 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2517 49),(R Z6392 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3260 127),(R Z7113 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,Z4838,Z709,Z709⟩,⟨(R u100 Z1796 100),(R (R Z5845 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z7408 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3741,(R Z7566 u88 88),(R u1 Z200 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R Z5040 u42 42) u106 106),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2096,(R Z6076 u104 104),Z2096,Z2096⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6802 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4092,Z7723,(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1292 26),Z5461,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨Z3182,(R Z6985 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z604,Z4692,Z604,Z604⟩,⟨(R u86 Z1535 86),Z5702,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2549 49),Z6442,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z7136,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4881,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1864 100),Z5864,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u102 Z2787 102),(R Z6602 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3538,(R Z7471 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7508 u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4902,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1907 102),Z5972,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),Z6654,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3799,(R (R Z7636 u92 92) u104 104),(R Z269 u38 38)⟩,⟨(R u86 Z1122 86),(R (R Z5131 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2205,(R Z6122 u92 92),Z2205,Z2205⟩,⟨(R u127 Z3063 127),Z6838,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4424,Z7794,(R u26 Z473 26)⟩,⟨(R Z1388 u92 92),Z5508,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6332,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3222,Z7063,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),Z4753,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1630,Z5748,Z1630,Z1630⟩,⟨(R Z2669 u20 20),(R Z6484 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3351,(R Z7319 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7524 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z791 79),Z4963,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6008,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6698,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R Z7662 u92 92),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R Z5174 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6166,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3100,Z6890,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4527 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,(R (R Z5634 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2479,(R Z6368 u88 88),Z2479,Z2479⟩,⟨(R u127 Z3248 127),(R Z7093 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4808,Z690,Z690⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5832,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),Z6530,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3425,(R Z7382 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3694,(R (R Z7549 u88 88) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z943,Z5006,Z943,Z943⟩,⟨(R Z2027 u104 104),(R Z6048 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6737,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,Z3885,(R Z7686 u92 92),Z366⟩,⟨Z1254,Z5440,Z1254,Z1254⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨(R u63 Z3139 63),(R Z6957 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z581,(R (R Z4659 u42 42) u106 106),Z581,Z581⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z6400 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7117 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z716,Z4846,Z716,Z716⟩,⟨(R u100 Z1800 100),(R (R Z5849 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,Z6570,Z2750,Z2750⟩,⟨Z3467,Z7422,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3759,(R Z7574 u92 92),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),Z5053,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u42 42),Z6088,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3019 63),Z6817,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4116,Z7727,(R u1 Z415 1)⟩,⟨(R u26 Z1300 26),Z5484,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2352,Z6298,Z2352,Z2352⟩,⟨Z3194,(R Z6994 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z614 u92 92),Z4716,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1542,Z5706,Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),(R Z7155 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4885 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1868 100),Z5870,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6612,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3545,(R (R Z7489 u88 88) u92 92),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37644 ok37644)
