import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s16984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122609505992784) (lf 57349) (lf 57349)) (lf 101717107957927) (lf 7449960527) (lf 105562780467216)) (node (node (lf 11476787339) (lf 76972793659404) (lf 11476787339) (lf 11476787339)) (lf 6912860231) (lf 16980599019) (lf 14965833791)) (node (node (lf 85771907383428) (lf 936838889426518052) (lf 85771907383428) (lf 85771907383428)) (lf 14027448465) (lf 3424537) (lf 1004413777510744084)) (node (node (lf 15369281669) (lf 1098981670956892220) (lf 15369281669) (lf 15369281669)) (lf 1990891) (lf 3162451) (lf 122609505796144))) (node (node (node (lf 2483101701) (lf 630578719186059272) (lf 2483101701) (lf 2483101701)) (lf 67623924949019) (lf 62129856913489) (lf 95667980976156)) (node (node (lf 3154255887) (lf 9003074034455920082956) (lf 3154255887) (lf 3154255887)) (lf 1486246157188972619) (lf 141304224653501) (lf 122604673695752)) (node (node (lf 12550627467) (lf 1062940778772856870) (lf 12550627467) (lf 12550627467)) (lf 2007251) (lf 3162407) (lf 891817740586237988)) (node (node (lf 101166211170440) (lf 1098992666073170000) (lf 101166211170440) (lf 101166211170440)) (lf 134156258156708) (lf 3490145) (lf 122607895085112))) (node (node (node (lf 4764803079) (lf 8707691939896383438856) (lf 4764803079) (lf 4764803079)) (lf 139101174472891) (lf 8255332435) (lf 1687630)) (node (node (lf 9346855575561) (lf 765702103586127908) (lf 9346855575561) (lf 9346855575561)) (lf 15906513037) (lf 2023663) (lf 1062954524547579912)) (node (node (lf 103914386137229) (lf 97861098684464) (lf 103914386137229) (lf 103914386137229)) (lf 12765696388745191374874) (lf 3326259) (lf 860288695038050342)) (node (lf 26941189349415) (lf 1925227) (lf 3342701) (lf 108864469516356))) (node (node (node (lf 1188959098322862084) (lf 1062924286098735112) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35738222010417) (lf 138554908754148) (lf 102266795671606)) (node (node (lf 1812111379) (lf 7674692301558441803812) (lf 1812111379) (lf 1812111379)) (lf 12322920481182758518798) (lf 3350935) (lf 1004411577950584844)) (node (node (lf 1269903) (lf 8707773031077955321912) (lf 1269903) (lf 1269903)) (lf 1827035) (lf 3227973) (lf 1004411579963850794)) (node (lf 1369129474381430800) (lf 15772246187) (lf 3219847) (lf 1004417079401119814)))) (node (node (node (node (lf 155659) (lf 122609640210514) (lf 155659) (lf 155659)) (lf 9076653869361651925142) (lf 16175194343) (lf 138548129792016)) (node (node (lf 7453250302387237781643) (lf 7674692288364302270476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15503843527) (lf 16846315707) (lf 122610311200831)) (node (node (lf 18790940692) (lf 8707854084876131860516) (lf 18790940692) (lf 18790940692)) (lf 1974481) (lf 3391773) (lf 122605479460884)) (node (node (lf 56628003266567) (lf 111057654333508) (lf 56628003266567) (lf 56628003266567)) (lf 7852597349) (lf 3424599) (lf 129757338239024))) (node (node (node (lf 4630618117) (lf 7674584199774221926408) (lf 4630618117) (lf 4630618117)) (lf 103916399648923) (lf 62129454063665) (lf 131951865233436)) (node (node (lf 5301723143) (lf 846758097833033748) (lf 5301723143) (lf 5301723143)) (lf 14698537163) (lf 9445872513900345131228) (lf 105012487815176)) (node (node (lf 33537051025429) (lf 8707854085975643488294) (lf 33537051025429) (lf 33537051025429)) (lf 2007261) (lf 3309863) (lf 936853736860024868)) (node (lf 12349390984) (lf 7047274535) (lf 3309923) (lf 1004418177973239864))) (node (node (node (lf 9666409167489381498887) (lf 8117414143935113560072) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 138551150198940) (lf 16443662547) (lf 105565330604086)) (node (node (lf 44531361882121) (lf 846766893926055972) (lf 44531361882121) (lf 44531361882121)) (lf 129756332376204) (lf 9445859000902036996286) (lf 1004384090159480844)) (node (node (lf 8117288054694580748428) (lf 936849882931986480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224371956933029609626) (lf 3522871) (lf 1004411579695415334)) (node (lf 91277957943850287122137102) (lf 7449960523) (lf 3482023) (lf 114362027737156))) (node (node (node (lf 1138699) (lf 6936714439023520940044) (lf 1138699) (lf 1138699)) (lf 141300197728441) (lf 7852597305) (lf 131954281152576)) (node (node (lf 5570256915) (lf 936838887815807012) (lf 5570256915) (lf 5570256915)) (lf 131405532717255) (lf 3260681) (lf 122604942589964)) (node (node (lf 1564815) (lf 1098979471933636664) (lf 1564815) (lf 1564815)) (lf 23623073872) (lf 3162439) (lf 105014769811498)) (node (lf 1378164162030886930) (lf 1639378441399517284) (lf 3383707) (lf 122608834904134)))) (node (node (node (node (lf 1204357) (lf 1062972122370768988) (lf 1204357) (lf 1204357)) (lf 4362543159) (lf 16040943791) (lf 138548129792016)) (node (node (lf 1206980094170578948) (lf 1062926485121695756) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 14027382921) (lf 68727329366109) (lf 1004379691844468744)) (node (node (lf 6107144219) (lf 846767993974652966) (lf 6107144219) (lf 6107144219)) (lf 1728595) (lf 3490079) (lf 1004396186398179364)) (node (node (lf 11745419399) (lf 1062963868517138500) (lf 11745419399) (lf 11745419399)) (lf 7315693637) (lf 3440987) (lf 122607492431922))) (node (node (node (lf 10000343173) (lf 6936723444023752441864) (lf 10000343173) (lf 10000343173)) (lf 9224227824150619963546) (lf 1153054011731837136) (lf 9298239962830412316700)) (node (node (lf 11745239183) (lf 846758100785922068) (lf 11745239183) (lf 11745239183)) (lf 14832771275) (lf 210014909087806) (lf 909832137216704520)) (node (node (lf 51129237020685) (lf 8117414162626811232298) (lf 51129237020685) (lf 51129237020685)) (lf 2801746) (lf 3309867) (lf 105014367158308)) (node (lf 1342130966965346314) (lf 16040911015) (lf 3228009) (lf 1062972119954849848))) (node (node (node (lf 13355835527) (lf 74773770567688) (lf 13355835527) (lf 13355835527)) (lf 516155) (lf 16846315699) (lf 131954281152576)) (node (node (lf 10035389090457605750792) (lf 1098968476816900132) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 44535523139655) (lf 141304157569216) (lf 1004396184787566604)) (node (node (lf 8117414157133615890572) (lf 114354578554928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 6241869853) (lf 3350935) (lf 1004423674323501094)) (node (lf 855780147877691534) (lf 7181262891) (lf 3252619) (lf 122610311200836))) (node (node (node (lf 2885804043) (lf 9002749775282748817420) (lf 2885804043) (lf 2885804043)) (lf 1153027620231151776) (lf 8389615731) (lf 138553095848026)) (node (node (lf 12013723795) (lf 8117459195324550135844) (lf 12013723795) (lf 12013723795)) (lf 8781650092566125265038) (lf 3195149) (lf 1004393986301149204)) (node (node (lf 12953329821) (lf 103361072889916) (lf 12953329821) (lf 12953329821)) (lf 942183) (lf 3342663) (lf 122607492284464)) (node (lf 102266796662930) (lf 16980517101) (lf 85771570872336) (lf 1004423676739420234)))) (node (node (node (node (lf 80273610948740) (lf 134153237332072) (lf 80273610948740) (lf 80273610948740)) (lf 12886417590) (lf 8855513644349823500462) (lf 113260167282716)) (node (node (lf 10537279629) (lf 936825695286984716) (lf 10537279629) (lf 10537279629)) (lf 1663051) (lf 14020088513050138345532) (lf 1004393985495842824)) (node (node (lf 12550643867) (lf 846767996390572070) (lf 12550643867) (lf 12550643867)) (lf 16309248211) (lf 3227941) (lf 1004403882979688484)) (node (node (lf 12416508069) (lf 129749620686916) (lf 12416508069) (lf 12416508069)) (lf 6778560549) (lf 3375457) (lf 122607492726834))) (node (node (node (lf 738671712145571973) (lf 8707628889501600137224) (lf 738671712145571973) (lf 738671712145571973)) (lf 68723839311931) (lf 140753663525072) (lf 131953073193006)) (node (node (lf 11745222791) (lf 8117315080136474017828) (lf 11745222791) (lf 11745222791)) (lf 14832722061) (lf 2105567) (lf 1004423672310235144)) (node (node (lf 86322065875085) (lf 93465468239914) (lf 86322065875085) (lf 86322065875085)) (lf 51133398278171) (lf 3211569) (lf 1099000915631702052)) (node (lf 128654538793098) (lf 1108016365720617126) (lf 3178861) (lf 1004423675799896124))) (node (node (node (lf 7305658333200028598407) (lf 8707800026287440527368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564859) (lf 8389566579) (lf 138554572243056)) (node (node (lf 936836693155233932) (lf 8707691955289546227748) (lf 936836693155233932) (lf 936836693155233932)) (lf 61028197556295) (lf 3285391) (lf 1004403881369075724)) (node (node (lf 1319055) (lf 1098992666072973360) (lf 1319055) (lf 1319055)) (lf 14832853149) (lf 3522881) (lf 122606955397162)) (node (lf 35737416622097) (lf 15906726091) (lf 3473785) (lf 129757338239044))) (node (node (node (lf 5033517067) (lf 846753699786522636) (lf 5033517067) (lf 5033517067)) (lf 178127595151364) (lf 8255332443) (lf 122606552866852)) (node (node (lf 1946329107) (lf 8117477209723059650596) (lf 1946329107) (lf 1946329107)) (lf 62127843434513) (lf 3178773) (lf 1004403881905946644)) (node (node (lf 19596607525) (lf 936852083566051388) (lf 19596607525) (lf 19596607525)) (lf 1925349) (lf 3359055) (lf 14965833776)) (node (lf 1499191) (lf 7584211051) (lf 95667175669776) (lf 1099000918181838922))))) (node (node (node (node (node (lf 90117) (lf 1062963868517138495) (lf 90117) (lf 90117)) (lf 135802102669491) (lf 7449731119) (lf 113259361976336)) (node (node (lf 11476885643) (lf 8707691942095406694412) (lf 11476885643) (lf 11476885643)) (lf 5302181895) (lf 16980599003) (lf 122609103093823)) (node (node (lf 12282159251) (lf 8707800041680603316260) (lf 12282159251) (lf 12282159251)) (lf 16174948559) (lf 3473689) (lf 1004417076045676564)) (node (node (lf 15302172804) (lf 9003074060844199149628) (lf 15302172804) (lf 15302172804)) (lf 133056612319460) (lf 3277139) (lf 122609640030256))) (node (node (node (lf 4630585349) (lf 8707493781512778776584) (lf 4630585349) (lf 4630585349)) (lf 94905178124558541550665754) (lf 62129722695761) (lf 7600842270470639566876)) (node (node (lf 5301739535) (lf 738671705970737172) (lf 5301739535) (lf 5301739535)) (lf 1486237360290619402) (lf 139104664527069) (lf 1004400582565707784)) (node (node (lf 14698111115) (lf 8707773021182350671910) (lf 14698111115) (lf 14698111115)) (lf 1728661) (lf 3211559) (lf 1004411579561197604)) (node (node (lf 12349391012) (lf 9003074071839315427408) (lf 12349391012) (lf 12349391012)) (lf 1892455) (lf 3514795) (lf 891817741928415288))) (node (node (node (lf 2617368583) (lf 846751501300236296) (lf 2617368583) (lf 2617368583)) (lf 139101174472861) (lf 8255332403) (lf 1785946)) (node (node (lf 26939175854093) (lf 8707628904894762926116) (lf 26939175854093) (lf 26939175854093)) (lf 15906611341) (lf 2023647) (lf 1062972116733624328)) (node (node (lf 121506572181645) (lf 936846584397054000) (lf 121506572181645) (lf 121506572181645)) (lf 12765696388745191309338) (lf 3359031) (lf 1004403883113906214)) (node (lf 26941189316623) (lf 8255283307) (lf 3211631) (lf 122608834625604))) (node (node (node (lf 1122439) (lf 1098953083654569992) (lf 1122439) (lf 1122439)) (lf 1441187619047702584) (lf 16577880247) (lf 105565330604086)) (node (node (lf 3422724115) (lf 8117414159328276348964) (lf 3422724115) (lf 3422724115)) (lf 131405666967755) (lf 3408135) (lf 1004418175020449804)) (node (node (lf 1826971) (lf 936849884542795832) (lf 1826971) (lf 1826971)) (lf 1827023) (lf 3260741) (lf 1004413778987139114)) (node (lf 1369155862660497424) (lf 1941613) (lf 3391869) (lf 1004418178912763974)))) (node (node (node (node (lf 1161938600137375748) (lf 1062972121699680338) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 9076653869361651826838) (lf 16175194319) (lf 102264245534736)) (node (node (lf 1155085) (lf 846753702739410956) (lf 1155085) (lf 1155085)) (lf 13893165191) (lf 16846119099) (lf 14966128703)) (node (node (lf 18790940680) (lf 1062939679261524004) (lf 18790940680) (lf 18790940680)) (lf 1712273) (lf 3359007) (lf 1062972117538930708)) (node (node (lf 1324114368627269638) (lf 1062960569982206020) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 7047258181) (lf 3490135) (lf 134155384815664))) (node (node (node (lf 2483200005) (lf 8117306057544056471560) (lf 2483200005) (lf 2483200005)) (lf 138001394393259) (lf 13577312605488510992464) (lf 138548935098396)) (node (node (lf 5301985295) (lf 81368424251412) (lf 5301985295) (lf 5301985295)) (lf 13893197963) (lf 9445872513900345131196) (lf 122604673859592)) (node (node (lf 33537051025421) (lf 9003001991155533185062) (lf 33537051025421) (lf 33537051025421)) (lf 1810581) (lf 3326247) (lf 1004417077119418404)) (node (lf 12349374600) (lf 7449927751) (lf 3342691) (lf 1004423675531460664))) (node (node (node (lf 11208302727) (lf 846751503716155400) (lf 11208302727) (lf 11208302727)) (lf 138551351550108) (lf 16443662515) (lf 113261912113206)) (node (node (lf 44533509398541) (lf 90164517273636) (lf 44533509398541) (lf 44533509398541)) (lf 129757137682572) (lf 17249050865) (lf 860277698176778252)) (node (node (lf 8117414157133615939732) (lf 103358656905264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224371956382669815962) (lf 3359035) (lf 1004413778718703654)) (node (lf 131403384971431) (lf 7449960491) (lf 3506545) (lf 122609505796164))) (node (node (node (lf 1812045835) (lf 7674584201973245181964) (lf 1812045835) (lf 1812045835)) (lf 869299194305118368) (lf 25233883240) (lf 138551351017536)) (node (node (lf 5570453523) (lf 990882084149559332) (lf 5570453523) (lf 5570453523)) (lf 113813078204559) (lf 3293449) (lf 1062972117002059788)) (node (node (lf 1826959) (lf 909830483788464188) (lf 1826959) (lf 1826959)) (lf 2883664) (lf 3211591) (lf 122606955855914)) (node (lf 102816619585683) (lf 16175177963) (lf 3473791) (lf 1062972120894373958)))) (node (node (node (node (lf 1138823) (lf 1099000919389798492) (lf 1138823) (lf 1138823)) (lf 466999) (lf 16040911055) (lf 8855364976076177129488)) (node (node (lf 1206980094371930116) (lf 1098955282677530636) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1630345) (lf 68727329366077) (lf 1004384089891045384)) (node (node (lf 6107389979) (lf 7453331373773036159014) (lf 6107389979) (lf 6107389979)) (lf 7718264915) (lf 3522847) (lf 105014366699556)) (node (node (lf 12282290311) (lf 1098992666072973380) (lf 12282290311) (lf 12282290311)) (lf 7315693605) (lf 3490139) (lf 1004411580500721714))) (node (node (node (lf 10000375941) (lf 8707610875103090622472) (lf 10000375941) (lf 10000375941)) (lf 9224227823600260169882) (lf 140753663541484) (lf 1425454)) (node (node (lf 13892722831) (lf 936830091722784788) (lf 13892722831) (lf 13892722831)) (lf 15906513099) (lf 2105595) (lf 1004413776705437704)) (node (node (lf 51131384569877) (lf 846770195413827626) (lf 51131384569877) (lf 51131384569877)) (lf 2801734) (lf 3326251) (lf 122606553202724)) (node (lf 102816082649227) (lf 16577781959) (lf 3309929) (lf 1099000916973879352))) (node (node (node (lf 11208417415) (lf 1062924286098440200) (lf 11208417415) (lf 11208417415)) (lf 516151) (lf 16309182643) (lf 138551351017536)) (node (node (lf 720655664502898824) (lf 801730900605157412) (lf 720655664502898824) (lf 720655664502898824)) (lf 61028331806795) (lf 3162371) (lf 122604942131212)) (node (node (lf 157234323734542) (lf 120952453627952) (lf 157234323734542) (lf 157234323734542)) (lf 68725718605853) (lf 3375425) (lf 122606687420454)) (node (lf 1071961176664260774) (lf 109412288176133265261412394) (lf 3375481) (lf 12818645060))) (node (node (node (lf 5033287691) (lf 6936723446222775697420) (lf 5033287691) (lf 5033287691)) (lf 1153027620231119008) (lf 8389615723) (lf 8855419053356566134862)) (node (node (lf 14161436819) (lf 891802893152731172) (lf 14161436819) (lf 14161436819)) (lf 1712209) (lf 3293453) (lf 1004396185324437524)) (node (node (lf 12953329809) (lf 1062952873400762428) (lf 12953329809) (lf 12953329809)) (lf 942187) (lf 3162443) (lf 105015708942384)) (node (lf 133053390700723) (lf 16980484325) (lf 85771570872336) (lf 111063493050442)))) (node (node (node (node (lf 1089541) (lf 134155384815720) (lf 1089541) (lf 1089541)) (lf 1531963) (lf 1974385) (lf 119857237147676)) (node (node (lf 10537246853) (lf 8707800028486463782924) (lf 10537246853) (lf 10537246853)) (lf 58829979639883) (lf 139105067245805) (lf 860280996443275272)) (node (node (lf 14698127515) (lf 8707709970787567370278) (lf 14698127515) (lf 14698127515)) (lf 16309182611) (lf 3260709) (lf 1004406082002976804)) (node (node (lf 11208532105) (lf 1099008059235991620) (lf 11208532105) (lf 11208532105)) (lf 16443613413) (lf 3408225) (lf 1062972119552196658))) (node (node (node (lf 1105927) (lf 846751500763267080) (lf 1105927) (lf 1105927)) (lf 68723570860061) (lf 1990771) (lf 1490998)) (node (node (lf 13892706439) (lf 747687705076613156) (lf 13892706439) (lf 13892706439)) (lf 15906463885) (lf 2056439) (lf 105012488110088)) (node (node (lf 103914386186381) (lf 1062942977796112426) (lf 103914386186381) (lf 103914386186381)) (lf 67626206978123) (lf 3244337) (lf 1004396186532397094)) (node (lf 128655344099466) (lf 7584161895) (lf 3195245) (lf 105015977771068))) (node (node (node (lf 1122313) (lf 9002947931467330224136) (lf 1122313) (lf 1122313)) (lf 1564855) (lf 1675407238955417700) (lf 105564793733166)) (node (node (lf 936836693155233928) (lf 846766894463025188) (lf 936836693155233928) (lf 936836693155233928)) (lf 43435743043599) (lf 3293443) (lf 1004406080392364044)) (node (node (lf 1564833) (lf 8707709980683172020280) (lf 1564833) (lf 1564833)) (lf 2072797) (lf 3547567) (lf 1004406082405629994)) (node (lf 62126769446959) (lf 15906726059) (lf 3506553) (lf 134153237332036))) (node (node (node (lf 10403029131) (lf 76970377740300) (lf 10403029131) (lf 10403029131)) (lf 178127595151364) (lf 8255266907) (lf 122606687084582)) (node (node (lf 1243008891726479364) (lf 909817291662245924) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 7583965201) (lf 3277077) (lf 1004406080929234964)) (node (node (lf 160535408844804) (lf 8707800054874742849596) (lf 160535408844804) (lf 160535408844804)) (lf 1990885) (lf 3457359) (lf 108864469516336)) (node (lf 31339772796967) (lf 7584211047) (lf 1179664) (lf 1004418179583852624))))) (node (node (node (node (node (lf 155653) (lf 1099000918584492112) (lf 155653) (lf 155653)) (lf 135802102669479) (lf 110620845065368920025317422) (lf 119856431841296)) (node (node (lf 13624369291) (lf 846753700323491852) (lf 13624369291) (lf 13624369291)) (lf 6912794631) (lf 16980598971) (lf 122609505796159)) (node (node (lf 12282159239) (lf 945846088681275428) (lf 12282159239) (lf 12282159239)) (lf 14027448465) (lf 3490073) (lf 1004418175557320724)) (node (node (lf 1368103) (lf 108858631045188) (lf 1368103) (lf 1368103)) (lf 1876069) (lf 3293523) (lf 122610311200816))) (node (node (node (lf 1409392645) (lf 738665108900970504) (lf 1409392645) (lf 1409392645)) (lf 94905178124558541550600218) (lf 62129722695729) (lf 102265050841116)) (node (node (lf 5301723147) (lf 7674584206371291693076) (lf 5301723147) (lf 5301723147)) (lf 1486246156383641610) (lf 139104664527037) (lf 860288693024784392)) (node (node (lf 14698373275) (lf 8707800042780114944038) (lf 14698373275) (lf 14698373275)) (lf 16443482323) (lf 3227943) (lf 909832139095752740)) (node (node (lf 11141415048) (lf 1098999263142936668) (lf 11141415048) (lf 11141415048)) (lf 7449944167) (lf 3539297) (lf 1004411580903374904))) (node (node (node (lf 4764852231) (lf 7453331357280361742344) (lf 4764852231) (lf 4764852231)) (lf 105565801365660) (lf 7718199347) (lf 1966192)) (node (node (lf 26939175854089) (lf 801730896981262372) (lf 26939175854089) (lf 26939175854089)) (lf 129757137731786) (lf 1958111) (lf 1098983321566609416)) (node (node (lf 121508719730829) (lf 846777889042399280) (lf 121508719730829) (lf 121508719730829)) (lf 9224371956933029675210) (lf 3424567) (lf 1004406082137194534)) (node (lf 61026049810447) (lf 7315742795) (lf 3285391) (lf 111063492804676))) (node (node (node (lf 1122437) (lf 9003074032256896827400) (lf 1122437) (lf 1122437)) (lf 1441187619047669808) (lf 16577781943) (lf 105565599039546)) (node (node (lf 5570207763) (lf 846766896878944292) (lf 5570207763) (lf 5570207763)) (lf 131405666967751) (lf 3178761) (lf 1004423672578670604)) (node (node (lf 1237135) (lf 8707800052675719594040) (lf 1237135) (lf 1237135)) (lf 23623073872) (lf 3293509) (lf 1004418177033715754)) (node (lf 1466419) (lf 13429788193594314408036) (lf 3416479) (lf 1004423676470984774)))) (node (node (node (node (lf 1106053) (lf 1099000918718709842) (lf 1106053) (lf 1106053)) (lf 9076653868811560468630) (lf 16175194287) (lf 105562780467216)) (node (node (lf 9887580933094851559428) (lf 936825693676273676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 126457663250566) (lf 2072701) (lf 129757338239039)) (node (node (lf 1946378251) (lf 1098968476817358884) (lf 1946378251) (lf 1946378251)) (lf 16174948497) (lf 3440927) (lf 1099000914557960212)) (node (node (lf 1324114369164140550) (lf 990906273405468740) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 7047258149) (lf 3539287) (lf 1004403883919212594))) (node (node (node (lf 4630683653) (lf 738665112659066888) (lf 4630683653) (lf 4630683653)) (lf 9224227824150620029098) (lf 13577312605488510795824) (lf 8855301932278463594524)) (node (node (lf 9731956875) (lf 936830091722620948) (lf 9731956875) (lf 9731956875)) (lf 15772246155) (lf 9445872513900345000124) (lf 891817738707189768)) (node (node (lf 51129237069837) (lf 1062940778773151782) (lf 51129237069837) (lf 51129237069837)) (lf 2007189) (lf 3162411) (lf 1004418176631062564)) (node (lf 1342130966965370923) (lf 6912794663) (lf 3178857) (lf 105015709335608))) (node (node (node (lf 13355786375) (lf 8707709954294892953608) (lf 13355786375) (lf 13355786375)) (lf 1564735) (lf 16577880275) (lf 131953878499386)) (node (node (lf 44533509398537) (lf 936838887815643172) (lf 44533509398537) (lf 44533509398537)) (lf 129757137731724) (lf 17249050817) (lf 1004392886252634124)) (node (node (lf 8117414157133615939724) (lf 936852081955274800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1810525) (lf 3391803) (lf 1004417077253636134)) (node (lf 131403384971407) (lf 8255266891) (lf 3178869) (lf 122609640030276))) (node (node (node (lf 2885787659) (lf 738667311682322444) (lf 2885787659) (lf 2885787659)) (lf 1153027620231151800) (lf 25233883192) (lf 131955220676686)) (node (node (lf 12013707411) (lf 90166933356580) (lf 12013707411) (lf 12013707411)) (lf 8191291231262545068174) (lf 3326217) (lf 1099000914021089292)) (node (node (lf 8191210140627507527822) (lf 936852081955340348) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 843877) (lf 3260743) (lf 1062972119015325738)) (node (lf 133603213631667) (lf 16980484331) (lf 3506559) (lf 1099000917913403462)))) (node (node (node (node (lf 1204359) (lf 129755190755432) (lf 1204359) (lf 1204359)) (lf 532537) (lf 16040911023) (lf 95667980976156)) (node (node (lf 86321394720907) (lf 891789699013197836) (lf 86321394720907) (lf 86321394720907)) (lf 1712265) (lf 68727329235005) (lf 860277697908342792)) (node (node (lf 10537361555) (lf 7674692302657953431590) (lf 10537361555) (lf 10537361555)) (lf 6107586579) (lf 3178789) (lf 122606552743972)) (node (node (lf 15503646887) (lf 1062970465587003460) (lf 15503646887) (lf 15503646887)) (lf 7852564549) (lf 3539291) (lf 1004423675128807474))) (node (node (node (lf 11074117765) (lf 765686708007419912) (lf 11074117765) (lf 11074117765)) (lf 1548349) (lf 132507124990160) (lf 100067235512366)) (node (node (lf 11745222795) (lf 6936723459416915230756) (lf 11745222795) (lf 11745222795)) (lf 14027415693) (lf 2105591) (lf 936853734980976648)) (node (node (lf 51131384569869) (lf 9002857878166480322602) (lf 51131384569869) (lf 51131384569869)) (lf 51133398278219) (lf 3359023) (lf 1062954526426628132)) (node (lf 102266259726474) (lf 16577781927) (lf 3342697) (lf 122608163520572))) (node (node (node (lf 13355901063) (lf 8707773004689676255240) (lf 13355901063) (lf 13355901063)) (lf 516143) (lf 9224480056519836713138) (lf 131955220676686)) (node (node (lf 7674566190327676371080) (lf 7674674287159932289060) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 61028331806791) (lf 3187075) (lf 1004400582834143244)) (node (node (lf 1319067) (lf 134148203774000) (lf 1319067) (lf 1319067)) (lf 8389369885) (lf 3440961) (lf 1062972118746890278)) (node (lf 1071961176664260750) (lf 16040960235) (lf 3424633) (lf 14966128708))) (node (node (node (lf 2885902347) (lf 747674510937079820) (lf 2885902347) (lf 2885902347)) (lf 21744091205) (lf 8389615707) (lf 9298239996915272777818)) (node (node (lf 7748434236364146507923) (lf 8707755005684329529380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583965263) (lf 3326221) (lf 122605479002132)) (node (node (lf 1351717) (lf 8707755018878469062716) (lf 1351717) (lf 1351717)) (lf 1594336947366314084) (lf 3195211) (lf 122607894986800)) (node (lf 133053122240658) (lf 1135039063399416036) (lf 8043483056850111528976) (lf 122609103339594)))) (node (node (node (node (lf 872488965) (lf 1099008066416705644) (lf 872488965) (lf 872488965)) (lf 33539064487979) (lf 62129856946281) (lf 131951865233436)) (node (node (lf 702640716170477700) (lf 1062926485121990668) (lf 702640716170477700) (lf 702640716170477700)) (lf 50033081278475) (lf 139105067180221) (lf 1004396184519131144)) (node (node (lf 12550627475) (lf 9002857875967457067046) (lf 12550627475) (lf 12550627475)) (lf 133055538421906) (lf 3309861) (lf 105014366863396)) (node (node (lf 12416508041) (lf 9003074068540780544074) (lf 12416508041) (lf 12416508041)) (lf 15906676901) (lf 3440993) (lf 1099000916571226162))) (node (node (node (lf 1006706695) (lf 74771354484744) (lf 1006706695) (lf 1006706695)) (lf 68723839311901) (lf 7852679251) (lf 1523770)) (node (node (lf 13892968591) (lf 8707610890496253411364) (lf 13892968591) (lf 13892968591)) (lf 15906611409) (lf 2056431) (lf 122604674154504)) (node (node (lf 88521223348365) (lf 8707800044979138199594) (lf 88521223348365) (lf 88521223348365)) (lf 51133398212635) (lf 3162419) (lf 122606686961702)) (node (lf 1053944579064422538) (lf 7584161893) (lf 3244397) (lf 1062972120223285308))) (node (node (node (lf 1140924423) (lf 8707854069482969071624) (lf 1140924423) (lf 1140924423)) (lf 1564847) (lf 16980549875) (lf 131953073193006)) (node (node (lf 936836693155217544) (lf 7305757420083579682852) (lf 936836693155217544) (lf 936836693155217544)) (lf 61028197556239) (lf 3318163) (lf 105012756250636)) (node (node (lf 1826977) (lf 936849882932084792) (lf 1826977) (lf 1826977)) (lf 1810589) (lf 3178821) (lf 105014769516586)) (node (lf 62125695688721) (lf 16040943819) (lf 3539321) (lf 134155384815684))) (node (node (node (lf 11476770955) (lf 936825693676109836) (lf 11476770955) (lf 11476770955)) (lf 178127595151364) (lf 8255135803) (lf 14965792816)) (node (node (lf 10537312403) (lf 8707773020082839044132) (lf 10537312403) (lf 10537312403)) (lf 1712335) (lf 3326229) (lf 122605479165972)) (node (node (lf 160535408844804) (lf 990895279094595644) (lf 160535408844804) (lf 160535408844804)) (lf 1925351) (lf 3490127) (lf 122608834625584)) (node (lf 1396149973103861810) (lf 7584211023) (lf 100065222246416) (lf 1004423677142073424))))) (node (node (node (node (node (lf 155655) (lf 1004423677276291154) (lf 155655) (lf 155655)) (lf 7010591510958326464662) (lf 16175194347) (lf 131951059927056)) (node (node (lf 13624500363) (lf 7453331359479384997900) (lf 13624500363) (lf 13624500363)) (lf 1468229558850871302) (lf 16846315739) (lf 122609640030271)) (node (node (lf 3825377289) (lf 990882084955062308) (lf 3825377289) (lf 3825377289)) (lf 132505178595473) (lf 3522841) (lf 1004423673115541524)) (node (node (lf 56628540203047) (lf 1062958370958917700) (lf 56628540203047) (lf 56628540203047)) (lf 7315726437) (lf 3359063) (lf 12818645040))) (node (node (node (lf 2483134469) (lf 6936714436824497684488) (lf 2483134469) (lf 2483134469)) (lf 103916399648939) (lf 62129722499121) (lf 105563585773596)) (node (node (lf 3154239495) (lf 738671709728833556) (lf 3154239495) (lf 3154239495)) (lf 1486246157188947978) (lf 139104127525053) (lf 1004403881100640264)) (node (node (lf 1286173) (lf 9002947947960004640806) (lf 1286173) (lf 1286173)) (lf 16443400341) (lf 3260711) (lf 1004413778584485924)) (node (lf 101166211170440) (lf 7047274567) (lf 3162467) (lf 1004413779926663224))) (node (node (node (lf 4765048839) (lf 7674692286165279014920) (lf 4765048839) (lf 4765048839)) (lf 138551351550138) (lf 16846332147) (lf 2064508)) (node (node (lf 26939175837705) (lf 828752495148138532) (lf 26939175837705) (lf 26939175837705)) (lf 120960239353996) (lf 1958079) (lf 1099000913752653832)) (node (node (lf 6936696433977169445004) (lf 101159633616944) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224371956933029675162) (lf 3506487) (lf 122606687125542)) (node (lf 91277957943850287122169870) (lf 7315742763) (lf 3457393) (lf 122609103093828))) (node (node (node (lf 1187977) (lf 666609713886167052) (lf 1187977) (lf 1187977)) (lf 106115557171361) (lf 135805928259766) (lf 138550948364346)) (node (node (lf 3422773267) (lf 8707709969688055742500) (lf 3422773267) (lf 3422773267)) (lf 131405666967695) (lf 3211529) (lf 105012756545548)) (node (node (lf 1826967) (lf 1062950674377801784) (lf 1826967) (lf 1826967)) (lf 2883676) (lf 3342661) (lf 1004423674591936554)) (node (lf 1378164161762451474) (lf 1639371844329750628) (lf 3359103) (lf 108864469794886)))) (node (node (node (node (lf 1138821) (lf 122610311299164) (lf 1138821) (lf 1138821)) (lf 1515577) (lf 16040943823) (lf 131951059927056)) (node (node (lf 1206973497100812292) (lf 76972793823244) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1712327) (lf 68727732084797) (lf 860264503768612872)) (node (node (lf 3959660571) (lf 936839987327270950) (lf 3959660571) (lf 3959660571)) (lf 16174948497) (lf 3473695) (lf 1004393987374891044)) (node (node (lf 12282355879) (lf 114356189265988) (lf 12282355879) (lf 12282355879)) (lf 7852630117) (lf 3359067) (lf 105015306387506))) (node (node (node (lf 4630814725) (lf 8707601867903835865096) (lf 4630814725) (lf 4630814725)) (lf 9224227824150620029082) (lf 13577312605488242360368) (lf 8855419025868775440412)) (node (node (lf 9731956871) (lf 990873288056373268) (lf 9731956871) (lf 9731956871)) (lf 1053962173398212746) (lf 9445872513899808129212) (lf 1004411577682149384)) (node (node (lf 33537050976269) (lf 9003074048749571244070) (lf 33537050976269) (lf 33537050976269)) (lf 134155184259220) (lf 3195179) (lf 1004423674189283364)) (node (lf 1342130966160039946) (lf 16040911047) (lf 3211625) (lf 1062954527768805432))) (node (node (node (lf 11208351879) (lf 9002857859474782650376) (lf 11208351879) (lf 11208351879)) (lf 532543) (lf 16846315731) (lf 113262583201856)) (node (node (lf 10035389090457605750796) (lf 990882084149395492) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1695823) (lf 17248952513) (lf 1004393985764278284)) (node (node (lf 8117414155484147122316) (lf 990895278289027120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389369947) (lf 3522875) (lf 1004418176765280294)) (node (lf 131403384938639) (lf 8255266859) (lf 3277173) (lf 120959097602116))) (node (node (node (lf 5033271307) (lf 8707601870102859120652) (lf 5033271307) (lf 5033271307)) (lf 9445602264933595545760) (lf 25233784888) (lf 138552290541646)) (node (node (lf 14161191059) (lf 1062939679261229092) (lf 14161191059) (lf 14161191059)) (lf 8781650092566125297806) (lf 3178765) (lf 1004392886789505044)) (node (node (lf 10805813393) (lf 990895278289092668) (lf 10805813393) (lf 10805813393)) (lf 876647) (lf 3293511) (lf 1099000916034355242)) (node (lf 133602945163411) (lf 16175177957) (lf 3539327) (lf 1004418179181199434)))) (node (node (node (node (lf 1204363) (lf 129757338239080) (lf 1204363) (lf 1204363)) (lf 12953526455) (lf 16040714415) (lf 1277980)) (node (node (lf 10537246859) (lf 8707754992490189996044) (lf 10537246859) (lf 10537246859)) (lf 13960265864) (lf 68726792364093) (lf 1004392885984198664)) (node (node (lf 10537361547) (lf 8117414160427787976742) (lf 10537361547) (lf 10537361547)) (lf 1522279352254488594) (lf 3195173) (lf 1004400584444756004)) (node (node (lf 1035927981531652230) (lf 1098999263142838340) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7852564517) (lf 3318163) (lf 105015306682418))) (node (node (node (lf 11074183301) (lf 765686710423339016) (lf 11074183301) (lf 11074183301)) (lf 35738222026781) (lf 140753663541456) (lf 105564793733166)) (node (node (lf 13892706443) (lf 7674593222366639472676) (lf 13892706443) (lf 13892706443)) (lf 15906611403) (lf 2105583) (lf 1004418174752014344)) (node (node (lf 10478164998020038606860) (lf 909820588183814186) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 67626206978131) (lf 3178801) (lf 1062972118612672548)) (node (lf 128655344124075) (lf 15503777959) (lf 3506539) (lf 1004413780195098684))) (node (node (node (lf 13356032135) (lf 936823496263729160) (lf 13356032135) (lf 13356032135)) (lf 1581247) (lf 2007157) (lf 138553095848026)) (node (node (lf 936828446616682632) (lf 828752498369429540) (lf 936828446616682632) (lf 936828446616682632)) (lf 44535523106831) (lf 3219847) (lf 860288693293219852)) (node (node (lf 1319063) (lf 114356189265968) (lf 1319063) (lf 1319063)) (lf 1810651) (lf 3506497) (lf 1099000915765919782)) (node (lf 1071961176664227982) (lf 16846266603) (lf 3449251) (lf 129755190755396))) (node (node (node (lf 5033385995) (lf 8707610877302113878028) (lf 5033385995) (lf 5033385995)) (lf 21743837188) (lf 8389615675) (lf 122605479125012)) (node (node (lf 1220629) (lf 7674755351953225105444) (lf 1220629) (lf 1220629)) (lf 5436465169) (lf 3457297) (lf 1004400583371014164)) (node (node (lf 19596091396) (lf 909830485801779260) (lf 19596091396) (lf 19596091396)) (lf 1892581) (lf 3293515) (lf 12818350128)) (node (lf 133053390676114) (lf 1957999) (lf 9297861653864642740240) (lf 1062972121162809418)))) (node (node (node (node (lf 1409359877) (lf 6936606350433440595976) (lf 1409359877) (lf 1409359877)) (lf 67624059232299) (lf 62129856946257) (lf 138548935098396)) (node (node (lf 1171471) (lf 1098955282677825548) (lf 1171471) (lf 1171471)) (lf 58829979607051) (lf 141304224719085) (lf 105012487651336)) (node (node (lf 14698111123) (lf 91266444984358) (lf 14698111123) (lf 14698111123)) (lf 1810643) (lf 3326245) (lf 122606552907812)) (node (node (lf 12416491657) (lf 1062963868517335120) (lf 12416491657) (lf 12416491657)) (lf 16443547813) (lf 3473761) (lf 105015709040696))) (node (node (node (lf 2617319431) (lf 74773770403848) (lf 2617319431) (lf 2617319431)) (lf 106115557187741) (lf 7852679219) (lf 1572928)) (node (node (lf 1187857) (lf 8117333094534983532580) (lf 1187857) (lf 1187857)) (lf 14832771213) (lf 2056415) (lf 1062924286098399240)) (node (node (lf 103914654638221) (lf 1062942977796407338) (lf 103914654638221) (lf 103914654638221)) (lf 67626072694811) (lf 3277107) (lf 1004400584578973734)) (node (lf 1433647) (lf 1621357445551800420) (lf 3309933) (lf 1099000917242314812))) (node (node (node (lf 1140924421) (lf 9003001974662858768392) (lf 1140924421) (lf 1140924421)) (lf 1581121) (lf 16980549861) (lf 7084369475098456277038)) (node (node (lf 1204243) (lf 7453331372673524531236) (lf 1204243) (lf 1204243)) (lf 12322920481182758551566) (lf 3326211) (lf 122604942295052)) (node (node (lf 1269911) (lf 1062950674377506872) (lf 1269911) (lf 1269911)) (lf 16980353181) (lf 3195205) (lf 122606955561002)) (node (lf 62126769446929) (lf 16846250155) (lf 3187075) (lf 1004413780866187334))) (node (node (node (lf 13624254603) (lf 990868890009862156) (lf 13624254603) (lf 13624254603)) (lf 1630279) (lf 16980599027) (lf 122607895044152)) (node (node (lf 10537312389) (lf 8117504231320823922724) (lf 10537312389) (lf 10537312389)) (lf 16174948559) (lf 3375385) (lf 1004411578487455764)) (node (node (lf 160535408844804) (lf 1062952873401057340) (lf 160535408844804) (lf 160535408844804)) (lf 1990887) (lf 3539279) (lf 114362027737136)) (node (lf 1396149973103861798) (lf 7584210991) (lf 102264245534736) (lf 114362027933776))))))
set_option maxRecDepth 524288 in
private def p16984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75c0eac165041502f605e81d494db09f40478a6b89ea159a534c4d70abd296e02d8a5a81ab026406a459b8b360d9a533c5010aaa0992532c3e10a55271e24189c694c716242ce44cb899610da51cca3904f9298602d829694bf161c2cc836a94bb045408b801894b706140d44a5982360532286c4f70a19295e1f884ae8807100c16f4a55806e287a529c0370305294626b8516949f155c526c22306d5292e269851502fd0da61aa8368844b043c23b822494930f6c0db4a47899e10da522c57d0b4d287604c8a1c8bdf17bc2164a4386d628ce519810a9483026c07f8148947f016c0c281a4947b0e6451dc02f09b928e628f8566935f26bc1b54a3789160d2a514c06713f12876179806701ad2826144838293e306e411945b78b6e0da24f6c11106a6276623a8342938f0aa41a44089855602224e1c12509160d22457c3f308be12a22f7c36b0b97088c2e541d5882e07522f6c5830ac516de24c859b8b6e166a2f5c309086917a62b2850e8bcf137c2cc45e589b6143a2f1c1530b4d1786465839511a1177e18784348baf170c21640f381e6114c0fb45d1872a27622e7c25d115d172612e8a1c871f0e3c4f645c78426270a2e2c02304f5168e0168a088a7b0f4429e459782b6271a2c9c02d13e107fe12981fe839309540e44263849e098a2adc02d04ed142e2ad850a8ab3156c2ac454f8ab6153a2a4c55b0a91141e2ad850682a7168c0a9457d8b4615f22a8c5a30b2514162d1850480171544005451f8aa2147a27ac55109e913b62a884ec8a8315442a044db8b2e136a279c59709e516162cb85848b8717242e3457b8b9215ea2c4c5d70b1116de2f285e28a9b17942a645138bd2144a26fc5e909bd163e2f4858e8b0f17a42c345798bd215e22a5c5e90a95150e2f485428b5717142e7453b8ba214ea202c5e1080914e62f0853886eb177c1ba44d38bbe134a2c0c5df0b0112c62f584b08b5317bc25845a78bda12c2289c5e7096110162e1840487a716dc1e943758b4e0dd2288c5ab06e9143e2d4837482a714440a9450d8a1e054a285c51302a5138e286815289bf142c0a9404989c60122005c4df0015136e26d800a89a7134c005422584a20892242c2590909289612b8a24942309645144a0587a228424ffc45313fd27161c989e28227094408949ad84ba27120e9c25d03a50d161b0834485db0d8c17642f186c60bc2105c25b0415083612d820c84670964119422d84b208b2103c25b040d082612d82088a1309644d6426d84ae09b2137c25704dd09ae12b826a86970d841a5434786c20d1a1a4c361069104de0b88a04813f0d9c2cd85e50a12094408789d1026e027c04580d2946b0424519c59d0a03175c2804a318616035a517c37f08c1162e2d1858a8a8b175c2a2494f82e209c2457c4c9039e05b205cc057076e0a3205ac0b9016a006243fc8af129e04bc43f4485890a08b2516c409080e0e0a515c59d0bab175c2ea422f84b208ba299c5510a650ec61da83b1099128a6242822e944f0f1c4f34a25899a09ba511c5b309d7165c275423184b208c2510c3e1010e06ea0ebc25d03ad287e1cf8182943b074c50dc41508220e0a0d8c06d036109ee1c5827a94330abc17182cc942f15d42774663842608543314a15806e0402509c02904f1111e12c8447089608b2508c079036113561c883c700da00a426a45658b2e1592507c39f08c1283601a818294170e6c2528460941304c4503c9d713e2159c27ec55109f9071e1ff825503ba02840e34a05848613341384a0385f60da213cc39104f127ae03689ea94030d8c146453d80f206ba06ec5df0a79035e06e815901ad035605980d493ff03cc18e41fd84a607f24fec4e70abd0996127826493f7008c13c45a180a202f4146453586c616843a644818bd214d223fc48108fe0e0a4fcc1730162036a139c25704e527de0b980db00a202cc14649f582220d0a177c363017a0bba2d0c057051911f62ab82238b461682089c47d0226088a4f9c45301e607d20a8c0b102e6034a0a7c14f02aa05424f3c37513ce0fa24f8c0e301f505f61c6817c89cf178427349ef8b0e17a427f49ed89220fa24f5c01d0192023a26ec2750aca13744f4c51d02f5279e2dc85df0b4d279621283e693c7009c0bf49e1878e0f9a4efc425077d277629085b893b709e41f485bd8ac214b62e885bc827704ec0b644d989b2173c22d44d5836214b426a89d98aba09f22b9c5730bbe15724ebc39513ab00b413e445188a2122c0fb49d381ca03ea4e8c15306ce142c2f48598939f039418b49cd81f6146c27dc5c509f5272e08589c988de14142d185da938f05640ab81d70982082a4e2c40d03ad270e12981ff08de150c2f485d2887301f404e4435886a12dc21c49c1878a0fa248dc95b0332246a177c41705dd075612e81d48007000c4d9452b86c60bba270c4e10a5515be2cb856e937f177c2b9456989aa15a24dec3a9031526ee2b485df0b5915d62ef852c8ad715ac2ba49b9800626de1e381ae926f0f1c1e289368b0713642c149b5800216be1d3828689af135c2d7453f89b214fa2b5c4d70ad526ce1e282a48a47178429149b1873a26620e8c25d03a115de26e85768a43177c29049af8b3e13de2e484f682070414081801884e3095c13849ad847e05c413849ab81da07d24d4c15702be05324d3c2010431) (ReplayFast.packedGroup 6 0x14a22dec27d0b7a0f9a2d8c03f0cc115ae2b384f18a3e05f20f8c93707cd056e1e3838e80031d040f88000800701bc19a82a680030004001815b071a13c426e878e89e30004001802f0f1d09361d38041077e018417c828684230e9c0dec423077d05de0488353138105a61d3821c800305dc000800302b60e343a08ab7049a06f402d817b0a2a1474275856502d21b74108875d00c2134c06080e701d6142c2c68330837b0004001815b071a05ec0bb80010006056c1c6851d0aca09f428e84f30dba1aa43ae808f0eee032c14a87c882ef0004001815b071a1d0455b81770f820e9c3bb817b0a32145c29684d7037a0b043e4821d88520efa0bbc0010006056c1c6817b0006056c1c68a388003000c0ad838d043a00042b8851f02f100063a0815b000600843568027005e000455b87c10dba0aec16087c502ee1f2210ec15b000600bc1c681790eee000c01785190a5a06f6001815b071a1f5c0de89e482ef0b44143415b82b6000c01787d282b7000c0bb851d0aca056c00181750d8905a6001802104f9056e13e87d280071d04347816909e205a434a869b0006008c35d815b0e81000e34a8741156e1f4c00182b5052d000e3a08ab70f8a1f0410e83c5074e1a6c0b4801b00061f2415f87cf0eee0e1c21283bf0b6214b41f28491143e1f6a001c2d1000615ac4da469b8d2a05a43b9871c8d2b1d04347c19b0e3a1d040cd8713043a1cc4212838704b60974025819707460efc2d9865f8aca09d210ec1690e822adc10e87310e421cd41d3865f0e3a0aec160838b0e4a1ca41688713136a10a42b485ad077d197e0b4821d0d9600a438e421d8e82066c10e84f189e2008c00e86dc89e31aa4014868e843b1d040cd821d00461aec0adc19902b508763a0819b156e1f5c160829682d31d040b4871d033208743cf41bd878e0f140de44e780de023c27884e700c1184e1d383be84b32b1c2dd42118d5201043e041b5886e036421480cb0c2505a63a0816903361b14398827d0abe135c0cd86a482d31d0434a821102d21aec34f86ad04fa15742b3855f0aea13d426b83bf084a10a436086b514920acc160869b0d621a3c1e88079011e07740d741698d2a06d43a0821113f6157c26b856709da15742b48ab704b21dec02085af074e01841df82f90efe08743a0821113f6159c276855f09ae05a212cc69504b21d0455b825b04ae066433187a284b31a540da8741042227ec2af84d70ace13b455b8041074e01841df81dd03be197c36b416984b205a20dac741042227ec2b0852d0ace13b42ae8575156e1f9c3c381b50ed2010403080c7019a1b9c3ff82c1056a20543f983c70a7a07741f346d782d2096414b41698e822adc0cc816884b31d0410882c115762adc0cc82588d2b1d0455b86c50e621c843898695074e01044fd85670abe13b426b8061077e1b5c06684250e520b0439a4773805e008c34a475d80da01bc0dec75d037a1f1236bc713018e1b2a330c02304fa27f4030456f8ade143a10ec25b04ae198a0b4c7a30ee61b5c020821c82b719841cf818303361a7c0b4815b04ba095c01a80d30f5b17ec3cbc63303b218fa330c19b0cc109663d787a3074e2b120dac25904b609740db8ab30369084656687d3072220540cc821114921da2108cacd0fa60e4440a83951032096412b87ad03e21e5c1088aa10f752b361c3838b0fae066c566816902b62a9c06985fa959b1ddc0cd86a9018e2a9c36e46c58d8a0e341c5871c8d8b1f4c1cc87308d4b2adc39083a70e260efc21482950e51198636284690d49087606380608423096412d8257043a1994108866095970e0423041f184b2096c12e81f303e20dfc00a8196959301b40474ac789ae0efa562c9df0ee51ab655b825b04ba0e8c1d3819700961ab20dec25904ba0f8404381bc9587162c2d34ac1804205f255fc3c706e92af62c1856c95771cc40cc87ac9573136c28e4ab784b6097455ac3b700ae065a559c37d0026065a558c42307cd2abe21d83168cbf096c12e82570426197a524c25904ba2922556c0c7084a181a555c66903b21972554c38713c92a9e1ce8a0c846f08dc31e4667846e199a552c5ab087e116a551c06d012118ae10e83c70361189e2b2827c8c4b189c31282390c551d0612d82570432198c3a04aa1894a091a53fc3ff14fd094612884770a25126623b8498953f117422f8a1a880702ac2014a7d814629f41b54a9d821213fc28085870b3a2a6e199836b04fe0bcc14b40af824a122c1a340ad815a02bc00c4a99847619322e8c3750ba115261b58a950a92169254bc21314852a5610981fe952711b452685da9523195c1a8861e8c370d3c1aa861a8b6f11d42db4a8f861627e2546c259023205b2545c4b3086d29061ae8a4114f20062532c1b9081e2992044c117016e0222544c09705560b1a543c07d138d282603380da938f0f6c0dc434586b6120c15489c7115e0d14162816106320fb450482ec8a8f054c2a381fc8a1b143406745e78bce0daa542c39b08c12a0e01f818c9503059410643df87be06ea53fc1dd085929f616f857b8af6167a53dc247029529e608a80fd029129de07681f0816b02d40eb4a2185de288405e4a75855229d22bfc50b0afd29d625984b714e70d240b0852a94df085c13984b5096e29ba538c033013907560c781d303a213040ea4a6f831e)) (q (ReplayFast.packedGroup 6 0x4d411286fa850b0cd43524225894a16044df8249044a1c1419a80030d4a0f4437b82270de508962248a0a80e301bc0218387078a1bf4014827d0aba159c2b089bf09ea14b4038417781da07da038c2a700de05da024c1350121010e3ea8043147a1cca021c049065208943ea80430dd200a413b8043050a203c38487d50dd200a42b384f500e202443b5806f05ad0a161968048844b08943ea80430dd200a40248127050a1c241938a15101203b43cc827705ab17b4352428580861ba402481310509089602482850faa010c3748029044a09dc2b384fd00920d8419a880913fe0c9c3cc870901c60b4e09880fa844b1fd40248225050b0ca4407422580861ba43cf876b00da1f5401482770ace13d40388709044a205c1c883c701220d4c4ed422580861ba43cf876b00da1f54014836106c60f641578091001e005c093810080e3010c37487d5005204c4551404380920ca440783211012010c40082b50fea0cd40218801056a1fd43b98049064220243ea832d0e1200b413b855d0b02039418b856700e20a0c00584410d1601d603b877e80e3012419088090faa0cb4384802d04ee15742c080e5062e0dcc0218801137e0a8415a87f480871f54024832d0e1200b4194880f04ee15742c089bf06422024072804300e21fd419a82d1062e0dcc15040718faa01241968709005a0ca44078277008615742c0856706422024072868b0f3e1dac03a822506e20a1418b800b067201c428542258faa0aec40b83910f3e1dac1e384c505e612e42188049064220241968709005a09dc021855d08ae1a2c16e83750882089428985d308d508961b0836305aa0b4a03ac7d506c20aec40b83910f3e1dac1e384c505e612e42188049064220241968709005a0ca44078277008615742c080e50d160d8c03a82dd06ea110411285a905a7107c339407586e20eac18b83370b51010e2b380490652203c19088090fd201d419a87f50086163419940758fd215742c089bf0ace0124196870906422024072868b062e0dcc22083330b1a162c02187f505420b4c2d3404386c602e43a987d500920cb4384802d06422024072868b0f3e1dac14980430d7a00fc285807500150b760248329101e0c8440487d5066a0c4c3fa879f05761dac40b83c707220dd216bc79f0fe9089616a85a8838b011c1d6828680931f5440d8049005a1c241918809087a00a43748005072a0cac40782750aba158c2c085ab062e0cd43fa82bb0fb6205a024c81b044a0d0407b83110f9201241974073945611ba024c34d087a0e5413e855d01ca158c2d5856709fa26fc06e855f0d16274c22d811108ea0b74237810704261af40f38295052620043f480730fea0d0c3cf82b7057216542a8876b102e1ba428585a7038a0f2c249841f00920b5c202407393a201cc022800a85bb04442ed85d30aa2054c28989f500e60b741e482a48683206c112843d0f920e5413e85630b56159c27a870908b61fcc1b08363066a0d4c24887f5102e0aec1ec82af0dd201a404842258f92206c1ca827d0ac616ac2ae80dd0ace1a2c1b0880913fe1e643e2843f09fa0e542c980e308b6044423b81e903ce0d4c1a0823b0b2216542a2854f0a162a5402182248f93206c1ca827d0ac616ac2b384fd06c21f2440489ff0f3210fc18f880f06461c243ffc59306aa116a3e4c81b072a09f42ae8581087a0c5c07287090f921fce195880e8fcf28d41b347c990360e5413e85630b5610f43f38817072a09f42ae8581087a0c5c07287090ace147c39887c88fcf0e543edc49108b51f5e0268a008fa7157413a44e38baa138a3e7c4d90ac51f260bf87328f8b0c8c38447c18722276a3ddc5bf0aca284a3d7c1350c3d1e8e27989e88f3f0d841b1878f810e0f84157478781da112c0fb44fb89f6158c13b477f85b60b642f140a5814a02a4269477b873e28323bbc769065d1dce14787e88ed30d844ff475d844e09123a0c20d04311cd652a84a88c4f09c410c45cb8052189a217c5cb085d1b6e13c8a6b0db903be077831c8dab1ba41c587350db61d04364802d04fa15742b3852109fa147c36a875d0dda0ca4372813301f51d7625c815d08d205fc36c86cd04e208640cc819f03f21b3c35d86908dab0d8406f80e501c61b8c36a845306391d063ae86e88e6b1cd41c5827d0aba159c2af852101ba13b428f84d70eba1b243b486d90e82067c0cc86d30d221b3c1d4803f0d3f0efc34f80608ed311a43768a0b0876112422586e30daa039410981e68ebb1cd41c5827d0ace147c398874182f61b32370c6e101721b3a39ac02f005a1b343648731873a294a394c38b1475122e2458125046116f61e283910b7911de221847703d10c0e18182f08a9b29a41df41b1843606ea0c4c0470315029e065808e809301b42ba81b1035e16042698317014e062414281130a9a0122392c373062d1c8609789d28e3b27340bf4713870e0844373ca5102f51b76037808e80d703a403584d28daf0ea401f818a8d9701bc4d946c5874e010414346c1862e2af42d746bb87522a0a35ac52302f51ac601380211041078e0c581e30a761492356c5ed04f9148e29185168d530e5c21f817f03ce037428a46a581d6111418b469f83ba062a34dc399005e09f22a0c1e90a8214421f4c3c707d1010e038804300151a5619a831689c313842b3468f8c4e) (ReplayFast.packedGroup 6 0x92a193c33b0922125437583270f790cee372881109261ee4193c141049509ee0fa823281df08940458007098a12e421980370086287c077827b0f1611a43ba427b8cb2109440e84690f6103be01b8a1f0332294c1c2837906f603bc13d8811064e1e1213dc27b06761e2a13dc27b02d613140eb833b0da61e2439e8783012e0ea421e81b9144e1d6219dc36106c6195c19d82af00fe0c9c375433b864e1fdc19a880a844b1c1c045870b044a1c3424884bf097212a43858043098a12e437a8433064f109432c42a3867a18c213dc36115210896003877b0d91056e36a86de8117001c04540a7886e0fd2045c08b154e1b7a045caa70da9001e02180070f3e029c04582b302b609ec11287310e2109ee01483d2844b0acc11287310e55089602183d304f6159c27a8ac901960a8a0adc6f30e061bf41c5802904fa159c27a8ac901961bd2045c0070f3e010c045838702b6023437983c7044a0c7c19487050e1a0cec37e422582b6022c003879f0de6010c38383410df9056e04580a7000e1e7c02182250e220dc4397871f02b61ce401483c700da0e1c4ed827d09aa15742b3821b0b0213d43c380910e2e0d4c35283270e590dc63cf8711078e0e1c38f802904fa158429682b115621caa112c00701160cac112433b887a17a4509422580860e1c3cf8323065a08943af87cd08621f443ee83c7092210f44f34225870e1e7c014827d0ace158427a852d044a1d9c3b7836106c60e3c1e082af00d2005c048812714290896014822506760d061e38029070e276c13e856709ea0d54551433b8676204a112c0290646056c403843d0449056e3dd815a86770f1c1c389db044a123421d8a0e844b0f1c1c3827d0aba15841ba852d07760f9a045c04301160e2c3ec408b811600a43ec408b8086001c053833b0e161cdc52a881d0fb2157c26b855d0646202c3cf876d00da0894346808b087a0dd41e583cf077e0cac25882cd0b860a5417986c300e210b2112c36307520e9c112433d86a219d2053c02700860e3419e856704fa029a19ec02709e2010a053c779004e010c1c6800706c20d8c164851d09e6159419e83d905660abc13e8069014e1f2a19ec0070f3e010c16485190a5a14742b28027071a09f43ec875f078e279219dc27d0fb10ce607681008593009c0be41c585a20712151c7310e2901c61c580c714d9001e003832b00e108963f580b90ea906d61ed81ba825b0ea41d380ab8e1e02e439140a984ca11f41b34071800e1c0403880a90e060b44381808b008613140b584b902ba0d8c0da86f481531bf40148043071609f42b0852d057a1c2c1e289e50de901c637e87010052010c1c5827d0aba26fc2b286ff000e01c41b180b90de2023433b808b01561c2c16483c50d960bcc28785bd08f2107405440ab8abe135c04682bd0e060efc21486f48153157429085a70afa0b8405480ab031501c602183630dfe02e4378808d0cee0a4c34986fd00e20ca43864071871200fc00e806f04fa15742b3855f0a4226fc27684d703160a9c1518061077e02ac1ff83cd019229141704007808601c400387070e0219dc386806f07121bf4014827d0aba26fc09682a707920f342348507021104b60468389005209f42ae867706c20cd419d870513fe1bdc21f8375079204b2046c36307520e9c37880b90dfd001e1a0807100860c8c202838b0052001c04687ef0ff210f413e855d06ea03061b183a9074e1d2c05c87de811b00a4021838b06460d8c03782250d0e02342e280c10aba157c29089bf09ae0a9c152833b06721f8c05c874f075200fc0c583bf07fe0cf219cc2d90259089601480030ae609f2046c04307160c8c35b829304fa1f8c2ae89bf044a0a92003c34100e2101402183230116001c3f7806f07920f3404683710d6d089616882950ff50236191808d018e1e0a096cac3066102360608029071609f42b384f50d0e023409685e281830e2c01e80c0800f0dcc1a08071080a00a4021838b011609f42ae85690b02153c34185030d66089418b800701d20ce420083ab08f60306060866088f715fc16f43ab81160bcc16343398d8a0eaa112c68300520e2c13e855f09ae1574290856906de0d8c23d8339044a1b143ef80b90e9600fc0c58661077e0ffc06085e2844b11ec014838b04fa15742b383150aa20294036822487570eac3ef455186c60c542a8800b0fbe00fc05c874a844b022c20082cb058e0f8c17982248a0f141c2d44551862a0a0c269454f868201c4202802900860e2c13e83c50a9e207439887390ace147c014817c8a9f010c28184691539140e045837088d70bdc05189af01a11016191808b00861f1c3ee87cd071210f41b88431080a000c2bb850e88630d8c1d483a7083f1d1c05c87c2880b1a041e483cd0b4e162c1118a9a87a71cc438f433d867a0cec2f1434386c61d5c05c87ec81df0d84077434181160dc4038804310260d0c045846906820eae14782c68683010c038881307120d043f887d104fa157c26b83bf0d7215742b4808b0fca0a5c02086c505e60b6433080c702120b2c28183e30bad0dc614a82c6868700a43e8434186c60ea41d383138ea202e43f242dd86c602e43a88291007e1ae216bc3db07e9089616f857d07a501c6045804302ba058c19687070e02052403780710e161bf41c5802904fa15742b384f50122))) (q (q (ReplayFast.packedGroup 6 0x30419a8aaf1415022e03a8005006e06640cd8aa70d86041c3d84075800a022c0cc807481831cbc099871a8117012c1c5808d00ea00dc016827d0abe135c1df8211084a1e043ba8107052a1a8203ac38b011a0cb4077802d04fa159c2af851f09ae0efc212817f0e29001603a80ef000e1b3c01b870f06461d3c1c6808d02f21d5c21e808b0e8e030413e855d065616041ba8751078206c413787550e960014142873e811705e4045875682f301d419d408b88d21d0a03ac1f70eaa012c3a380c1071609f42ae80750ea206443a783290eae10f4045874b0ace13f44df80dd098a05ac16182bd0d9e1d34390806f05a21d1415283c107a21cec0bc81d7036d05e60bc821b044e07a439f41f783221d3c3a380c1071609f42ae80750ea20ca43ab843d01161d2c04683c506e9022e046879f056e1cec045875480eb064407b834d065e012c3a380c1071609f42ae8581137e06443a781790cf607dc3a58335062e0dcc22082a700ea0a820fbc1910e9e1d1c060838b04fa15744df85810ace13d40fb85610a5a0ad415d826f0e9a1d541e083790702108c1f2848d08c107de0bc86cf0262000c0fb874a80070cd4392800283ef1e7c551873a83231d1c1c580c104fa158c2d5856709fa0d844ff873f063e0c843a88757087e1ffa0bcc36101ca038c3a789ff0e7d03b600b801101390306016802f006e1c3a055c7ab020e1ae2025c04b07160642025c04b01d901363cf84bf0972058c1b08363095e08c41ec81f7002e0aba025c04b02f2087c0558037032217142b384fd06c60d0405c839f0182007c07d8329009a1d42076c191009605e42e285630b56159c10f80ab006e03b41998587025b16641b340ed868613f40c880f706c20d3419789ff01da1ffc09643418e92012c0bc821f015600dc083819900f101360988a0d009902ae1b180aa867b00841c689df09e216d210fc04b02f200840c8856b0b8906c61e083c504de1d2a0c8c363083d030607280e303620304229812c8097012c10f81910e45087e025834083630d8406f80e5063a0302025c36301720a443a6804b08521cf2025c36301721d1c02580ef071600b413e855f09ae02341df404b809603dc19d404b868603b4149804a81db0d8421e843f018227fc096404b86821c8c3a4804b06860e2419e837d011a0db410f800701de0134018826f0fbe0dd41e8876100fa006406f80ed036204b210fc3410e4600ac14a821e86db14541c4817f005e1f0a1a0c19b0e910cf63eb8749067a066c391433d8fae06420d8c07d01ba0dd40f483c10361087e3be808d02861f820c8c38d14761f0a0a1c38d0dce0872096c363028502362188191005a087c09683a7075202341b683a303321d245008293051e14d401d81790cc2033439e421f86da13720c8c36d006e28ec09641438f2602e439f40c186c61d3c05c87e2811b0ea41d38079018202340c88749028600ac00f812d03361aba0a1c3a9074e01e4060808d03221d240a1812d0336030404683a7075201e4083817883230ea41b180b90526041c34c417986c61abc05c869881830cb4060414386da05fc28e856508620db413e40c187520e9c03c8469068501e61b187a501721d0a026c3630dc10016003804306c600141d483a70dc2010c00283a9074e0e941d1836f071e03bc0768033057603040a183ab071a1da425f8163046229dc100867b0e9e1d2439d8745140201e401d804d0d3205e401085150a3a136c2ba84eb01d228140d78061043e02842f1414380860ea41d383a3071a06443a48a01009a1a64010817f0a3a15942e28430800b010c1c7838d01de03b43b4833b000e13140b5833d0dda203401982bb0ff20d0408081410286204c19a800503ae2a1a002c769101a12fc0b1876f04620f440fb843b06ea143c28a858502f6001418b4341806603b425f81630402064453b83ab04610cf61a080ef040212e419e803314ee03b410c8509020106460c88a868797148427243c9891a0fd4160843686830e3c10783410ed203bc076833d00860e3419d800707960f2407684bf0972058c01982bb0202050c0a08231095a07dc21d83d30c8e12543f343d3871a1edc3da83d1005e17421e4c4bf09721b443b28033087a04040a181410ece12b43ad849505760f243b143cb800e2a1c0ad43c986c20d8c22d86710cde173414d8374871f03bc19d8037000e010c262816b0d9a1ce4096838f150e075c0c8c07d006603b40c88018825b0d8c096438f85761c9c38883d107121da4396843d006603b42888533071e0eae0a08100871f1c4415d8727097e058c1188a7704021c3c38a8371838214f21a9c07d03710d06262816b03ad0cf6003815a86770cb40774327840207ca10ec38d043909be1b0836300fe0aba077c0370dde010c39486fc806f03bc01a8a1f044a1c34112826f00860e2404680ef006e0ae416187010dfa1c2c1e2865f0a1d09be1b0843d087e1c144ff86f6844b0cac01b40ef806e001c19586c881170e1c55f4037897e12e404582250e6a0894045800701de09bc19d8341006e12e40ae8a1f067a09c41934341898a12fc0b58163028228340cc81d7049609241bc837b042e28544d5801713e109be137833b8dca1bac2488a550dd909be01b84b902ba287c13784b902ba0cea137c26f064e0cf640e8813092e1efa19dc14104e6) (ReplayFast.packedGroup 6 0x148436b408f8802023a048c54d04f9023e15c81e3070a02444378093056223f4477806f00520b3c45e81a507520a4447a804704fa15742b3855f0a4213d426b89bd09e2023a049c2b903c602444378909012622f40d2886f06f20e141bb88ef059600a41718419052206fc47a80470d1e26f2049c135033a20bc063801d012613d42b385c511dd030e1808418812312f425b839f0332067c25582e505620244490889110a6262c063801d007e139a048c2b1069a0e141e2847910462154014806f0186024432240c3870a1012048c6bf0ace13d4048808f0256030c28585a5140511e61d48532878b21dc491854f10650b961bc837705960b8c20c81bf0a4a0b944488853132a266c0638135092a182426e861e85cb15442e284e10dad0ae60f18379097a12dc15f82b5095e0ae421284790cb2086c249849705ca23ac47c83c5155216e42df85750a42159450285c5117e20ac03e819d037222e40df89bd0522011c47842e5873e06640cf89971256135442f42b9897a12dc15f84af056a078c1c282b911de23f416788bd034a1f4c1bc85750a420dc4461807d037206fc4de8291008e23d2167c37906ee067441785c50aba15d42b4857308320b3c17286c511e915ce0df81cb0a7a230a15cc39f0332067c32282bf0a4a0ae42b985518aa2191a15cc9950572266a2b9c03f004617142ae85670a4213b436b81dd00c1149649789290573125432341e38a4a15dc21281e310d20ae445a81a511b600a417e83a906f20e141bb8419052206fc46e804709b71a3c0c542b9833a209c063830b0c0d078e21284bd096e0e7c0cc819f0956196415c82b109b60ea40f1881f1086211401485bc83c70de41bb803f0ae6031c30381e3060206fc20c4573910a221c01185bc89b721cc48889130a9e20c215cc42506f20ddc16584db05720b8c1d4803f083206fc0c581e30a52031c2b285c5110914961c284bd096e0afc15a84af0aee109432c852511b6237c1e28aa90b7e16ec2b284d70b8a209c0ce88b507520efa292c379073e06640cf82b909b60ea401f857f0ae601f40dc81bf031614a429285650a5a171455483c512d515fe1d481c1078e062c4ee8aa88aef083c1c2897311ce067c48d884d0752171401f855d0abe198429084d709e21b5c4de884d008e0a444ba45739262124449a456b878a1f022a8c865092a21722a7c06f00e10026004809089bb02c40b780d28423038c10844db922e124448e42b9909e1244424425984b20ae429a8401884a191215cc19d0332035c4148903155a21aa12cc4db070a100426e8535084a196424984970a9e22dc47f83a9057223dc1e282591551153e1cf819f1326249c42d84d58b8a0ea426a44798cb2193423c8239129e194229ac385124a240c1d4819f13222164299c0230a0f1714281c03f0aba159c2af852109da135c34f44f183ba0efa26ec19d0332240c41484250cb2125c47f82b911d223dc2e283c50ac214b455444db870a23844bd8199033e25b448a8847075227ec26aca69086112c625e822d045e072c041c083037111ee0e581b6880312f425b840088f3187454c865880e300a40384449897a2a2a1eec3dd143106f61c381bc88630e1c4ef442d869e16da20fc2f714f91076015817e881f0e2c4ea4405805209f2200c35b115d0f962678272868304141a040d586020352181c40b06050f4e01786b0844b03dc11243d1800a1d4a1d5c15502c203621d2c247071f092c08c823286e701b44db436f872a09f21b6c11b068d0d0e0af815702910146028816c8683064c105433f81c606c219ec5fb05ee190217cc363016605b2168c35106cd0a9e5538434854b103c1c142a181460be41fe82e0837701f40dd424d896e12f425440d582de035210fc5a50ab20992108c43f03cd02ae52f83308117039434a407586c2112418e402586760094045871f071a0c843e680e501561b7c03a81b083ef112c23041b180561c72055c02501161c7c01580ab0fb2023416087cb02861de20bcc27f14c102ae012808b0e3e02ac0bc87ca83230a543554179811a0a54355833d0ef102ae19d802501161c7c025802b0e25022e01b8025000a066c3558199020e1e8203ac13106521f42012c33b004a022c03a838b005a039413e856709fa147c0bf817901f50096012820f011601d41c58005006e066c01680e504fa159c27e81070d220ca416980aa82f30ca436681310e5d00963948075000a009436681990db10096045804b000a05e438c802503361a9a012c08d0716001c012827d0abe135c1df856709da15742c089bf0ad2039422b805b00821b14126866107fa11b405183290bb602ac2be800305bd05e6025808d0716001c012827d0abe135c1df855d0b0215a404580e508ae00140bc8679033a1a5c02086c50cc20ff423680a30ba617742858513067e110418b417983320012045c0750642115c371808b066211b4060c5870ba5022e0038025071609f42b3851f000a009408386b702fe066c3964075809601d419d802d071609f42af84d706420014046808b01821adc0cd82950e5a08743fd40c1871609f42af84d70ace13b42ae8569011a277c405824d05821fea045c3210f0501d619d808b00ea00b41c5827d0ace147c27e855d0b0203041c5802d04fa159c28f817b0e6d030615d80e501f605fc39382c30e5e)) (q (ReplayFast.packedGroup 6 0xc9c0a841818bf61904051838512c6060414a863b031e06a20fac095006a02bc171842704160c2c4b14095806a02bc0148095060a0882078c4c7098a07d40f9822901e205b2110c2170442109c54b863a8443083c10b838507ee17ec31d80e7018a105c320818184a611bc2e385db0ba614142be81530a86144c08482a101c207f41e18443075a08842a0409580520e7c0cc819f03021304171863f03b618cc04a82e4825728d41b540af880200d601a8645015e259c25b812b00f6082e10a863e8257130425b896705c609cc0ab81510256082a0a8c2130c7502be3228151017e067c4308199125a00fc4d883850cc102561bc84bd098a12dc26080b1023202bc04a4151833e05444304227818e19820a8c20f07ee17ec23780cd078a17620a2c2b902ca034a01ac0350c8904fe4fc80db0166106208cc0b108f2036c0dd822702ae1d02061c36708fa098a047ca4f04c501f65118060806b00a403e803500ce00d4518839f096e00d403d842906f60de41bb81a90232030c25e84b7031e023c057c2bf095101ee0b98272806b0e7c2148035052a046201ac39f006a10a40578119056201ec234895f1082220c2a78960815f0e7c01a81a905c612dc139817102aa0dec126824901ce12f40c781cb04660b2c0fa89f3002e02bc1ee407180da01c203dc99b114221942a7899c806b0e7c25b842906f20ddc01a807b03360b8c1398159027e10e40e8841905fa04664b28469134501ee25b839f006a0dec0d4807b04e6055409f809d002e04640fa812b831e039a08cc03508720e7c25e84b70466078c124407b897a12dc130818f0396023c2548145013a091400b807b04f5023e0e584bd098a12dc26082470496046409f82590b9d01f6014837906ee067c03e82670256023c0a880d701a60b9c20c408f842e023c0738417069a10a411a86410bf618ec05182530776191c12182410c2e18f408789d087770d5c2168642811f085c0cf8199041e023c073c63303ba17ea047c39f049a10a41c283f7037e105c04786470c8217ec31d80a30776116417c825301ee042427f85430af2137c128851303fa0b7c07383cd0a8104ae014807d02560c16133819f06f20ddc547841901660c0618080da825706040cc8429028204ac214839f05f105060a08101002e027217cc32f062202aa03ec029033e06641bc8377098201f417180d701860b9623c80b101a608640ab816f0eba08320f1c35b095101f60148181033e0664214839f06f20e141bb82e3017e01f420c8305132224942d88858812b091c125809505c901f61bc84bd098a12dc23c80b1037601f417281e304950b9609f8a8d02060862171c2e50bf5096612c823284c309840ee81db0c01098631b81df0bf1078e254812b857e14d2047c99b125e228443280c7025500a625b808f03c600a413682e305f21944472826111ad01ce039836a864f063c10542f991ca12dc014826d097a235c13082f90ca6117c25542f991ae09842138901096e09b41bc838506ee125c48382bf11da21b40d182f9037e077420c83010c010be631b81cb11820dcc2e5853085c712dc25e839f0956191432384b7073e0b8c1368493079625a2171c26d0c8e0e7c21382e305cb077c31f42e392f22604248897d057e222c1588977085625c2014c64505c60e7c25b84271202136c0148271129e0554172886d0652239425e84b7095e1ebc48342e5897a12dc15f82b5095e241c1a48a9080530b8c1cf8427120223b41c282f910da00a40ce8291117623cc03384b10bf500a61cf88ed10da00a4472837b06f220b40d280c705ca0c9c23d88d311822b2450b862a85f30b8c1cf842712020afc17184db073e109c48084bd096e12bc26a865285730de41bb84c70572034c17c80b10831136e1cf88e5092e0ca448344b180520eb402381dd09b50b8e17183a0885700a436d42e3897a12dc25584b10c8a0b8c249864685c7191c0cf8863084e268425884b7092e2694171827102e60afc215889e85c718fc0ed81df05c618ca258c19f096e212c258827102e619144b88023084e25e426e8609018e138444544dd884e25e44c084910bf625f406382bf111512c6322819f0332060421389790c7e076c0ef84dd0961138615a856b12ed13764bc89711096008c48c803f130212444be84e1057e17ec26e888b06f20ddc158830112ee106403786dd039a13bc06984d302de037c08044e192660ac415f8977111614f450b86dc89bb26044b888b112f2124401689d712fa159c15f82b109ea222c36e897683c7023c4bf84dd03c612dc13683cb12cd13761cf890a83c7023c4bf81e3121511e605881d083c712f425b84ab033e21840c0864503c618fc0ed81df0c66191c171c23d0bf60b8c04c861683c712dc138894f02e6078c21c889d0857031c2fd41e382aa12f425b823103c50f162e1842a811f100425b808f04da0f1447388d904c219440d5840588520a5448143c5896e0e7c13683c50c8a10a423c840489ab077c258c30b0c1111e631f81df061617ea202c9650797098431f43c5930611a44ad42e586f60de41bb84bd096208040fa8015023a065c0e5823085c70544058863f01a608f40b78616857305540b080d284b303c40fa41e38c8e18f411c823b0c7e253c30b412b804600fc36b83cb00c1023e04784290c89023e04782588127) (ReplayFast.packedGroup 6 0xf4179842905ea0514327813b00b602c423780db0bb617740b782230a0a156430c8367021204cc131403d86d616742ea811903ea198c5218411082a105c0df801307ee02bc05f803d01261394127808f0a4205d42a486d708dd05d612c864a815f0dac2ce85d50a8a16242cc8663025606a4129854908de07f4055846d0666144c1de80af01c610f429385ab0a7e11dc22d409383c219240ba85370312024c2374119831e07d4009811903aa165c0e682e300ce068450680d28233063c0fa8411082a004c25e84c105c602c4033847903b20bcc06d80d7070605540dd811903b5076605f820f082e0fdc1b5859d0baa190431f80ab08da093c047843d03b109661c1843b03b105ee2298382807b290c095801f00c200f4020803f02f507d620b81f5045209640f8c1f10c7509661b5859d0baa08a420884150026083c31d846d08ae07441c14229842e29bc0c7859683eb0bcc17a82fb1452180a0f8c54914b62a5a0e8c4bd098216242a281d083b707b411741d986d616742ea859903b211b4237851309d20e2424784d883b30dac2ce85890a020ccc52181090506007c03041d1866207f418881e508a9073e2cd8498835f043c2f141ad93ee0a5a09fca3506c901f61f785ea8027004c2f583ef002704fc0d1841700fa04fc009839d067a18ec0cb8a3f152d01f609f807d0347039c322407d802601f41ce8217031e068a09fc07d02e6004c033813e832f152431d4189952e05160858429139104fe0a282c1027d01f603e8644830327bc085409586aa08f4061407d80fa004c1ce818104c2105c09d809505ea016c10a8a42812b016c30082fb04c22a5c0d4818f012a068a0c0c06700f905f60c7821880fb01f4009839d034a063c10c81aa82eb192432782f50a9102761308aab0c0d01f6322803b8c7e076c319402980fa184a009c6450076076c014801302ea019c0d281ab04be027410c417b86d616742cc85450af20b840e8409d831e18ca01dc01300ce00ec04e84270852218204ec013005205d403381ab012b083c521403b805205d400980670356069405f838506ee00840bd851d0a3213ac29d806103c200ec0df8197042e18fa009c02900261914171817d082e02540f882fd013902560ba81ab034a083c10b8185012a0e8422b846d0ba6150c0ff417d86f20e141bb8419037e05f40d68427084a06040e5818913c6145428e85750aca0dcc13341899476223a0c0c3850302278c28a852103ea0a4451d891f031226120c0c385113221d414888950302148c0c441ad82fa0de41bb8419037e0b8c12f8175070a0fdc0d681a30396073c013817b0a2a14642ba853b03c2032c14a8803127a01b40d783cf149a169a0e7c89d08520a5444d41ad837e0e140ce81ad004e05ec28a852103b20a4451d8987039e26620d6c385113a21dc214889b0522225c44881ad015d05f61bc8377083206fc0ba817c83a32a5432541cf815e24820c0c17b13c600bc447417d834a072c1c28a3b07a605ec28a851d0aea15940be842504ce0dcc447417d9276224442980c7030104ee32781df0c05004e322802902fa0964009409d884e10940fa401382ea0ddc0d581a5042e004c0e781968027131c26284b7001a004c0278053013a253c0b8813a839f0e140df81cb039e074451d8425045224e20e8c38503a228ec49d417d805205f4322825983e2109c212829503eb0e1451d898e83b30e1451d81d883e30e1451d829503b32644214899882fb00a40ba81a503ea194430381d90c72105c0e5817d04b209ec1c282b5054205ec28e85190aca14b434d81f085430084017883484f705d401a81a484b30e14110c3c707ce16e42e085750a3e26e40bd417d8442181c32881d90c72105c0e8865505ee05f20fac175034a0e1413081cb03ea109412c8837004205ec28e856504cf1a6c49c425983ea109413081bf039e08a61c282b5045205ec010802f10a108a628a851d0aea159429e869b131107d61308175034a072c0fa8221927e20e4560851d0aca1a6c49d41f584c206fc0e781d1870a0ad40e8817b005e008442941d18a2a14742ba85650a7a1a6c4c541cf839e05f41c2842910c200840bd851d0aca27ec4cc41cf870a109c2128857004205ec28e856513f6263a0bec38510b2267c010817d0a3a15944fd8990835b00bc35a4189875a06220d4c64903be17f20c0c0270f462b220a8c0b90b420742078c66d05ee183a057c047137900d605c82968053191401a8029015e01c614a81aa805300d40148151030202bc18580af06f20ddc038808b85fa1062038c267042e0694057825f06f606fc0e581cf01e201c4212882d11a62304045886d018e0dcc0f085390a5d022e0a088a7070a0e844768329120e0c8413a89050aba0ad42228581011623ea038c1a50396242c4178071118505060198140827f0de41bb813e815f06a421380ae8353242c214890282a300a401a81510352242c213830b120106a621284290616240a0a8c151030306042138425052a24020c0c4051215054613081bf034a072c0a88425105a23041e3838511da008c13e87c10aba12342ba8247043606b20a8c261034a072c485882f118610a4481807191de0b3c47e82b500e221ba057c4251201025631a81dd0bf900d632280af006a12dc04a81f504e601ec0ab842707ee130407384170302)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec3354283897a12b2140c4bb095908e62cd823884f70a0418a85e4843f087c1b542738716103c1d385e880f7133403d4267918e28f44a3402f805e0e64356828484cb148409d42638f9e09d2122c02700de292a11ec23d048904ee1d6813a848705c41218a2484c30ff42f74259931a28f447f424d861e0a5a11ec23d0c4909163338624847308e424c423787aa0f5c2644231846209c20f2c379159506360f28269099106260c4818d11de0e1c4764235851a0df4157408187b60202118c15903ad06de1c583a9012106d625a84c1086d02060da81b70102075a0c0c1810665027e205809e845702cc20583070a5500a600e80288443063c0eb41e9872607042138220809301bc02441e78736060a0f0c2530a15077e17f843683b70a9c06b41bf83ba0ffc0ed82fb085d03ae07581e683430b1c0ea82cc82030e2c0d04017802e003c08041af8aaa17542c48501042a077c199846f08da042c1c4804103c1038e0df8867026621e203bc0e30d72010c03b82f3098a12e41b18785086e10a403380f081c708d43978037003e08ac02180770f0a033403084ed0ace17143e840778ffa01dc35c80e30dca08d439780430ef6067c11b40e38fa2010c1c582350e5e00dc016827d0aba159c27a85610a5a06bc3f8806f01c6066c3a840e38fa208d43978037005a038c26982dd008e1f920d7c5750fa208d43978037005a010c1c5879f056a0acc3b386e510220dcc56489e103ba1e1203bc7fd0fa2010c1c582350e5e00dc016827d0aba038c11580770fe21e7c15a87670dca062e03684d280ef08ac3fe87d100860e2c11a872f006e00b413e855f09ae157429080e3011a1a240d780250316134c33083bf014201bc03b81dd0a1906be2b384fd0fa208d43978037044a06bc2c987770f2906be11588130462158c2d5855d01ba15a411a872f006e038c021808d0fa20e2c112868908b60cbc14787690fca1e5414382d905b611dc0d781e8846f204c23487aa8053031c0144235947a1f42115c363007e010418940e381ca038c1154231887e10f4115c7950ed2201a10dc43d062d077e0ed847d03bd048e0b98a08823f048c08f4209855229ca08fc11f003104960928a3683ff102c29541e7888a079a0fec4cd04d907d61b58a630665038607080e30a8d024e0b9809283cb08ac1ef41e3889e1134264410984ca15542ea846f0aae088c1b581e3042a093c17a8429084202a413285550aa614042c4851302120ccc1988441066e039402086c083c70854521810b0852299a0f0c5550aae162411183330062184c4dd85ae83bf077c1324129825203ea0edc2fb06d5076610a826483ab0f6415741d1876613220e7c2e30c8907361bb837d07e9070e1eb83f4804b00940214029808210941c38028837f04c409a88a8831b0e640c6403d890e00f20ddc2fd068906b64668a3d12a106a602385e483430e54486418d87220e2c4854189871a0e4c1cc8998830f17841cb839912a905ee21e845a82ef15ec201417581c61aa20b7c2a905d9036e24280db1421054e1a4831c829b0e6c0fb413b808e0632094c4fd0b6904861458296823308c40bb40d9842a1832061c611047a17ca02cc28b00b102c60a6832b028d02be1aa81ce815b08240ce820c813f0ebc14640998896283a049c0b300ce0c02041c3510222274201ec359016100ee1a6832e80630bdc1b54013813e00c4009803b061a02641af83f1059900ee01d8644802700c4056803b002612f425b820b007a086406c8645010608d431d8a2d08ba12b41a683670b3a14042a2810b14b62a52041c2630aaa175404980ae807b02b41058031007600f400980d90c8a030c0418113846e185a041c2350812101c25e80830705030e25e84b701860d34089824514ad044e13185550b1228b425e84c108ba07b422a83110661036632880d9145900c6056820b013e044c0b7803b00621912089c0ad01cf191c31f80950c2d020e0f6822d010608ba06dc1210371036622e80af897a12dc06d4031861a00c2056c09f00761914056840905e6019c0d640ad813e02b401d84b700f619142048407041e004c1b5859d070602bc31d40ad896e039c04f403181320d7406b80d9075629e40a480310159036e1f881e2813f027c2fd408f86d6023c09585990252137a04fc09f007a1e5a04fc5fb013e00ec25b826d04e61914205815702aa004c08c84090816101c11a84c1041207940bd80db097a0fdc320833d0c7a107c1b582990b320d2c2a581130c85046619e81f081b707b41c1409f8076004c10782170c7619142058a2d067a0dac057859c807700ec25b80db02e601ec107803d013e0dfc20d83810832046431d80b30312016c180409f8076027c25b80db0a1204dc1fb8a1d06d6166432382510c79027e09d809e81f300cc080409f896e036c0b98271046a01ec107803d00260fdc30b80f9048218ec319863d04a60624087805b013e0d340ba824d08ae11b42ed85d302a6150c0e181fe82eb0f541c1830b075e0a5a07cc6170492086c32383550c7618cc1b387e704a616742cc80f90a8a175428981ff03fa11bc2388473030e0ef42a0414586ba053a09dc119007700f401d411981b612dc073c21700f5036e01e80e6817f104c152403d807a103432240b186320db2057c5d503a2024e22b846c807b07d420b81190cc6) (ReplayFast.packedGroup 6 0x56012804900860b3c2348014804b01241098049008603bc0838027004a103c0c84025804a1574290813b052a0a3c35740278092010c01280ef020e009c026871f0d560e3420e82930a2a09943e1404d804e0124021802501de041c1c5840f1476157434b8521052604ec3914049809203bc00187a1009a28f438c404d80060c843d480e500861e84207856709fa00b43bd82d30db10126077804300061e8420785630b56159c27e838b06c200ec3d987690f1a164c21f81270c36116a003c55d0a4211a43ce80070fd900be02180030d4e11a43634005806e0894001834d004a0cbc002802f0d4d0016021819b000900ae4eb855d01ba00aa017c769009200bc2ae89d70051012608386a2805f0374014802b84260842014c1070d8d008e014802d00461a4a014c6fd003e1aaa013c34d06c20d8c3bd8074801307ec075400783f604ea001c003030a009400380ef06c6000c05c8027052e010c0cc81e7059e007c01482c1001100a609887390e3e01fc13c87368013010c1678008800f000c013832d0646001c1b180b909720a5c1128189001200cc15a80290e5a029c015402986c6000c05c8027052e0cb41128323000e062400482b50066010c25c80a7005200bc02481e6805f00bc3ee40498972000c013832d044a0c8c0038189001200cc02180a70742013402440a7840229dc4d38509067101360018027065a001c112818900120d8c05c8297061612e40ae81950281012604684bf098611540148383087a0f04288851f15810026004804c800f03dc1b180b9052e001c160815a805f00bc3ce402b8e3e0b7438b82d504e900a6167872d14761f32013c19d000700a4001820f004e012419d8043011a115c0158a3d0ef2050c54940498086023438f871b0e2a0e2c13a85670abe13d426b83bf08521094395873705820acc19d815b0e4e00b40244027804e000c15040558fb210943bc402780aa000c013405580520d3426284b905e60154162839b141612941c080a680ab0bcc014804300060d3426284b906c20d8c3cf833b01ee089c19081c503d210dc1cd81d5094a0aec02a41e9871a02340f4840f0abe135c1df821d08461e22113c003052606920f4c7470ebe1f640f48778838b0d841b1870f0dde1c7c39687230e5600b4072804704ee15742b0856909a614b40e280690e4e0754157879f0e6e07943888391091a0fa20f9c02d09f603ea0a0c1410c4d079e34b817f947a1aaa0b3c643069e191a0b1c64502930bec2fd407f887a10fc03f872c82630d341978769147605fc3ee87d90f22146c2488aa4809b0d3409887388053000c02182cf069a00a4026800902631c7c366800701ee168c197807f8ed21c5a004ca3b00121b7a026c00300860b3c026871514761de2026c3d10086000c0b584c503ae0a84167808d069a0134162879f004e10a41df85b30aca09d438f87d903d21d7a026c08d150e0aec0138429077e16b42d985750aca09d43af83710f8d009e3e58a3d0e5500260218007004e04c4164851d036213cc004402980860b3c00ac73914761f72001c16b02ba067c02183d1000600a401f801501a601343ee878b0dda0e2c113404d808600dc112834d065e1da40b1815d0292013403f815b0262059c3bc80c70be5059e1c486610b46031c3b8407f8fb21bac2d1879a809b02341a684bf09720f8c254804d081e157c26b84310f161dc42d186d2802b067c0018225002a0d34035c2f305f10056112834d065e2a9c1a6836106c60b14137807f07020c7400a8235052d00a6112834d065e1da4021808d006e131425c86c70d561a8c1c4802d081e168c21f855d0ac61a4413c83750b561b0c1e0845b073a0f22001c037044a0f44021819f005205740b5877b01a60e7c046820f069a0d841b1806b0d561a441c5840f0aba15944df85810642000c03ac1a1059a003c0f340038d6e039400184610d6610ec3cf82b30a1e1a741e386c280d70d340b1815d0292115c046803f003e01341c5840f0cc215742af81670a42135c12986d7077e0c840ee80a10f061b4c236806b09c501361b087790dbe04c406385f7069e17d2014c19f009a1dec1cf83d1006e010c1a6836106c6117425282e1042e09040c181f3001a003c00882cb046a0abc03a83c1047a0b8c3bc86df0fb200a43e142e3807e02341c5840f0cc215742af852106ea135c36b83bf03ba1dc42228782847b1aac35b86a3047a1aba170c4c5009a129422e848d033e1dec1cf803707a2010c1a684c3059a0a3c10c83b903f20e0c1e081670d561b0c01687c082cf023401f801f150614a4275856500c2103c3bc80c70dbd013625c815d04e208641cf834d098a12fc0b384b90986083404c844b095e01341f68aa7058e0e0c14783b885bb1c9c19a872c805f00bc3fc42d9807e010402542cf87120e3439c42ad87d60fbc1c14279872a12443e7827883bf102c0ef428787fe17ba02ac2c7059a0ab41fa405180aa014212fca5d029106e604383e1037102ee05d8018849f15bc143412d88ea0d3c289812c83a30ebc0e8423d888a09ca110c25f047907ae08e81ea82a31034110410187320402047c24f011d016605d8058817b02f40a842b989760832153cab915810a960b88a5885430a540d241eb83d608ca060c46f01820cca148c15902c229ea0d4c3ad0351038e071887e850b)) (q (ReplayFast.packedGroup 6 0xf6c06d4105822618fa017c02f0c7d02fe32282610c8101660318193020a0162037c06f070602fc0ca8289077107a610a865a83cf085433441e5852e2ad40d341e384b6080c01141b18362232a0f0c0b705e1076e4518a3d1155023600c80b7011904c64a8819f026105b613484d0800704f400140af8c2217cc057860a80a7014c0b641d38be60bec31441d1852e069401a804f842e013a0e2c5a103ad02ee07180ba83830c8c22a418f831e06920dec14d01c307940708218836705f40d2419b919e28f44a94191888e2a120b5c135092a05aa033c22100ce18920a3c8b3147a2292069c2fb01a502a617d80a90cd102ee10f862d028e17ba05bc0b70175063625b8282831712d4140418985d20a320c0c96d147a23820bfc8e3147a25ba0bbc45106d9033616382e90341032e013838280a7014c06580cd103d05b643c894d019220ea0b5c871147a224a015c8ad128600ac4ac40c381861832001c0fd0272000c00c416992ba28f446a406988ba01a205ac40d0169057651e882482b70024013846682930d5c104401180220c72021c22d045e06cc021411f8702047a07dc23303d603ea0a3c3ff07fa188a0a1c49f09360202083c15f020d05061bb8a2e8277024424d801300110056266801481e305240784131947a2332040c25b0101047e1bd83f4823b02fc17841119436075a016c9511286256401688ac821300b4462410782ae051a002c3f3000900b60168a0681af0194031801880030614000402184ae0082047c215011d019e1428664809f2ad40d2403b861a10d401d8067009e06aa01dc30d020e067406b803b01720932083c067034a0c340ed40af847602ba080c8c9147a252a00ac48300110006000801481f7021400c40ef8202098a01dc03b0bbd03ae54089ac81c301bc10640dd82e20f92069c2a306aa0d3c31740c7891208ca053c02307e902661cd81e507e902461f983ed00dd0236155852a810301bc004407f848e07b401b407990d628f44464077944202e203ac25d004e1682037c46508c60e0a034c45f0705017604081d280ab1274250800880a7222406580c7108d01461ce82d6809f2a9c06b403585de00d2026c38b0121012e0d28ab5052d012608f8346808f16741b3404581e6270c4ff4043823a006201fc17706d100ee15d822a806f0e3c116402f86d611f40ec402980a6013c003400380060142013c00303a1008e00182368043000c0c6401d8006078a00ac0030761002600184c8800f000c0b640058006126c24f83ed07620e0a001c0150006156c00340038046157c26b855d01ba00740108007008602341c583bf08521c540108043084610a4002800300ee067c0cd87890f161dd41e884a3064a02643c180090ee1009610a8108804700742af84d7004a008c00383950042010c0b484690e2a00140cf8774804b0a4c0024023800e0e542af84d70042010c04683bf08521df2010c007000a010c1c58293052a1f84342805b000601dc1958703005a0ca418f827d100a1fec2ae85670ac603942b4858109fa16ac10d80fb08d205ec088810b09fe163c26f89ed008a0b6c2d7401d947a001e02180070fba001402d800308d228cc1b340058046008438f802300421a5c01286cd00860014377801d000601dc16c838b063e09f4396855d01ca062c388879f0e4e01bc2694021947a008400286fc804305fc0108025000601dc01382b70dbe1f1c037831f0f9a039402182d9054d009e36f87d9138a147427983930042000c03b831f0f9a039401387c7048a017436e4027800601dc3cf82b10ebe27ac3e54025804e008c0018077004a0afc3954025800601dc51e8024804f0bcc00180770046010c14b827f00960b0c0c48029147a009a014c08d00461a5c38f85330e29009e046800300ee1aac560851709ae06f416187d8804b0afc3e540238046000c18f80768047009401387a9000e009401387b3087a1a9c001807706561e8437c8023072a0dbc072855d0ace14842c084fd139e03ec088802904fe01e40608333007e1b5c35d858d0cc202840f04029800601dc0038025004e1ecc21e87a1072a1a9c195802306de158c2d5845b0df203942b384fd01f615742c089cf08ea04442b4867f0f4a010c14b86c505621dfc3d34027800e010c01b8469005100960018077065200dc0cc83d1004e00bc021838b005a023428386c7004e010c1c5819907a200dc017802d011a141c107800300ee0c7c35b843d071600b40468507004a0602017c043071600b4046820f000601dc350867d05b2001c3c5836f0cc215742b385630abe14842c084fd0b56135c4de86bb077e0ffc05080e109a603ec18f810d0f06178c0bd84750435009e3bc816b098a06640eb83d1008612e40138aa70866015432e81c10ebe0d4c1bc8a0c804f05ac262800300ee12e40ae80d3004e0af43e5843702c5009e35586df008613140b584b902ba034c3bc843300aa031c3074025808e0394046836106c6103c139855d0a060f042c084d3139e01a414f82af0d65005600280ee800f000c1948076800b000c1958076800700141968005044a010c001800708d21ce2003c003000a089402182cf1476009a001c005044a010c16780030e3228ec3d04005809a009400a803b0ed203bc02481070086103c002802f0526001a026c0250092010c013c4690fb9) (ReplayFast.packedGroup 6 0x43988323034a269c102845507e602da000c005052e086412d81f900121274250848d001a06944d38205004602fc0ed83f3003e0004044843b0051003624e825b0942009c253839d141a060c006800f051a06ec1f680cd0101006e009809d02fa01d200cc00700050046004800700060904266821704ae001400884a7093a0a5c0d28027073a1cc45068183065e0b1c0068189003900460cc829700ee012a004c007000a000c0b6802d002208640048385073a001414b80070006092c0938033034a269c0c980b91512006402c4011839a047c12b821708ce029c1ce81a500220a5c025801b0396008415580b8805b073408f82b706ba092c12b821708ce029c1ce81d08013001c04c82d707ea070c01a4005807200bc251849b093e12941cd8007041e11741968009005a086412d8005034a28340268a9f0161013617983e305fa053c05d400584b60012016c00900720cb4017845d0946127c252839b05e6001c1f18257026e09c4160815901c60014088802c801300e4017849f0012086412d813a8013004c01c802f08ba126c24f84a5000e095c10b800908ce0ed411881a28073013410c825b005e001c00184a10072063c0d28205032a0154011808a809b085c1798039034a06140cb4039857a0bcc39882f8806f01740d1402f800e047c542802e806b001c001821903c60e92019c00703660272017c051057a01aa000c3830002069200dc04b006a0692003c3e306120fc403e82970892001c0d28731141a060c006800f003605040fb8329058e01e404f828d05d603840e28a6506860e9401b803300a602ba00dc02f06120a5c00381a500fa060c006800f141a1cc41f583f10836083c03c8219007207b41c183a3003605440b081591482039a00dc01b0f5a030c2fd80a9009a20fc064888080730f8c12380f3028a0cbc033834d00a602f2017c309000e069403e8183001a0a5c04f8a47036a11240078a0d07e2083c10c820d01d6057c0ab89c714820e94116806700a601c2003c309052e001c20580b8800f0c2421b8087052e0edc15680570332013c22481b5043205f44d380b914ea001c19681c0800f0fc4184808d0642001c15d8a8703fe0e9411682910195001e16380390372001c07d83a5005e019c029809502fd023622a831b011a003c01c809b138e092c11680cb80ce1eb4080408786120a5c0cc804f089206d403e83eb052e0ca418f80868187243c4a881b712ad02fe0ae883c817b182430082390bfd016602c88cb11560cfc4a04059947a016446840b78046032a03ac07503ad00a651e802911a102c604880088087010c02e40a9907a032443d40978bf611ac32040958c0a0d3c30440898112255200ec01d02b50226455894102ea232a02cca3d0212228a008c01100b20a5a017c107005d021e10c89a7017211540374079813e291a038c5f30c1a02543084059817a012a027ca47081a013a022c289023900ce0c88066805f297407a402988ae03ba00bc3f907f60dd2003c2fd000e023200ac2930065004614b83b70349001e14581e08007004407b800307e600bc1958017031a062c538802904ae133400a84ad08fe07f4107800703420a2414b8033833a0ee2017c003026e00a60e78163005d000e0088003002e29c4008800300520cac107873101ee01140b18032808b05fc32383550c2d00ce323861702d604fa003c2f30255000e0148011008a00cc09c8097027a000c107821904b6040c00380f701fa04ac05b80f08007095c1608097006603f400180d7052d0116014801100b201140b88071022e02c2022c079039e0f8c022808900e101e619582c7010e01c6191832b01fa00644d482c701ae0a5c02b828b03aa0a940bb836d0572086202cc0290022014607b8295041e2a7200cc0ff01fa0062014c0110052014407680f880a30044014873100b2058c19580790c2e096409a81808053004402882c1006604e415d8097027a047c39880fd01ae00640148071022500a65248029034d01c608181930682081c25d811880a3014400880590e6203fc07e807101e22a2400c80d7024101c60b4825904160a940b3405980221cc4038405186560042022c0f1017d0046008832f0622058c055402b8c2a077430e401185860af4008835b06ba058c08f83e300b200ac1ce819900a21722015c0450c2d0046054802b065e0c4406181fd04da09ac08f84b3096e05540ac801101a60b1c1ec83f5073a06ac14982f101e202aa069c2bb01da054a008c2b300e20d241ce80110305030e1218171023e052c08a811b063902a616182bd056e00ac1f1835d04da09ac25b81590a5603c402c822903e101660d188ad10fa2534097802c808b01e40c0812f028d00b631482870c4100ae016802b0432083c19781cf00d60be4078805901862a9c15d8187008a0bbc0ed8a8701a604040e780a901b60412069c1270136025c00c80df03e606c2061c14f03a500b6015820f06b60d74073402b87c6030c19780d9005a073c0f28aa7057601140698949005625420f2c2f903a7038c0e9402d87c6049c0a78aa7057601140e780d30059036603580c387c60adc1ad82bd06ba036402881cf005e03c417780c30152251206cc1cf035a034e07882ef04ce030e04e80d903d2079c1ff82fb0bdd02a603380c30916034c054411383ca00d40d340db890a))) (q (q (ReplayFast.packedGroup 4 0x162419985d50156290c039812b08da017c1c4861301ca04a2001c5010b12042c0bc833280030c2421a8005000e0024001839b094a127c22e800d07da01a4008821900de003c0004011800209c40ac8045001f03c4098400d80020cb422e84a3093e12941cd819f033a004c1f6814300d2086409b82710462056402280f1030209640a381330019000e0028009000600040cf81630359000e00080070012000c250849d033a004c1f683f3010208641208036801b00ac2f8400987e2001e000800700b6083c0b18a42800f00041498005033e0194031819d041e11240da800707360ca4196832100922a140a6800d043206f4075815702ca0c0c00783a5150e0022007c449001d002612f82c7034209243c78085018d001e0008005036a11240328063033a004400380090432091c125807f03da0d7407580ad08aa2a1c0ab832304bd00260008005001100460008005036a11240cf806500c606741078007001a0864007c00f01ce0d7401e81670335003e00987ad016a07bc021400d8002002602d84cf148e077c0098096800f0fbc1568a2d0029001614a8001800e001400080990012126c24f839b0432096c22e800d012202da006c005052d002624d849f04ae0fb40348027052d0006008821904b6002400c849d0942001400382970036) (ReplayFast.packedGroup 3 0x4322820b042618ec114863307fe0954107836b015607d42cc859f0622120428984f70b86000c2fd817304d601ec3238251025a18f4321823f024a185c14c803f05521902001c44107fe09540ee8a7f014206fc0e380d1019e07241e185e7070e01b402f80e903510006000820f0012082a000c003007617ec20d8005000218fa001c03b0bf60bdc0018640800b001c52180c5011e0012000c03b0002002601d85fb099e077c32080310b3215e417b80ab0622028c06e81f10c2e08a431982550806179c0418299021e190c092863c80070bfc20584cb0892291c0a4820b02ce000c0234007835e0762002c36b0b3a)) (q (ReplayFast.packedGroup 2 0xa7c4ec400986220ff420f8251053218f40928643053a0a6c13d400781ca007c1d385690b02005c1ba86c5139e0a6c05282de800b0bcc17d82f50bf61904059800508520094091863e800b02cc4e580c108de016c13f85db01aa05bc111861705a2190a001c0010c8a082c00182fb05ea17ec04986408007) (q (ReplayFast.packedGroup 1 0x2ac0fa8a93148601cc0958599074e0e2421e8041003e03942bc858f000e139427c85cd00c2274c0bd835500121b1412785710ada002c2c1810d139e) (ReplayFast.packedGroup 0 0x21914001800506d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16984 : (runProg 6 (evenMask 217) (s16984,get4 s16984 0) p16984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h86 h88 h90 h100 h102 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u12 := (R (R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86) u90 90)
  have u84 := (R (R (R (R (R Z5194 u20 20) u22 22) u26 26) u86 86) u90 90)
  have u43 := (R (R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90) u107 107)
  have u48 := (R (R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90) u112 112)
  have u60 := (R (R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90) u124 124)
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u59 := (R u63 (R u60 (R u43 Z3024 43) 60) 63)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have good : Claims4 f s16984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6644 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1369,(R u63 Z2820 63),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u65 Z232 65),(R (R Z6956 u88 88) u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u43 Z1782 43),(R u127 Z3152 127),(R Z5914 u98 98)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7275 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u102 Z2060 102),Z3434,Z6140⟩,⟨⟨(R u84 Z906 84),(R Z7731 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u113 Z2534 113),Z3697,(R Z6376 u88 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6721 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1466,Z2865,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u15 Z308 15),Z7036,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1892 u33 33) u38 38),Z3218,(R Z5976 u88 88)⟩,⟨⟨(R u79 Z658 79),(R Z7360 u98 98),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u108 (R u106 Z2165 106) 108),Z3498,Z6198⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R Z7831 u116 116),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,(R (R Z2593 u98 98) u116 116),Z3762,(R Z6456 u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6827,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1530,(R u49 Z2929 49),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨Z354,(R Z7199 u116 116),Z354,Z354⟩,(R u102 Z1966 102),(R u127 Z3257 127),Z6022⟩,⟨⟨Z714,(R (R Z7491 u88 88) u98 98),Z714,Z714⟩,(R Z2318 u47 47),Z3561,Z6246⟩,⟨Z1130,Z2700,Z3817,(R Z6534 u98 98)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6881 u116 116),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1617,(R (R Z3013 u90 90) u124 124),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨(R u1 Z411 1),Z7241,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z2002 u47 47),Z3328,Z6068⟩,⟨⟨(R u79 Z748 79),Z7665,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3635,Z6316⟩,⟨(R (R Z1203 u20 20) u22 22),(R u113 Z2745 113),Z3868,Z6576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6664 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1390,(R u127 Z2837 127),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨Z244,Z6985,Z244,Z244⟩,(R u100 Z1797 100),(R u127 Z3163 127),Z5938⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),Z7288,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44)⟩,(R u102 (R u100 Z2068 100) 102),Z3452,(R Z6160 u116 116)⟩,⟨⟨Z936,(R (R Z7745 u98 98) u116 116),Z936,Z936⟩,(R u49 Z2543 49),Z3719,(R Z6396 u88 88)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6757,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1479,Z2878,(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u15 Z318 15),(R Z7084 u88 88),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u102 Z1899 102),Z3224,(R Z5990 u98 98)⟩,⟨⟨Z677,Z7393,Z677,Z677⟩,(R u108 (R u106 Z2174 106) 108),Z3505,Z6206⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R u49 Z2598 49),Z3773,Z6472⟩⟩,⟨⟨⟨(R Z113 u11 11),Z6835,(R Z113 u11 11),(R Z113 u11 11)⟩,(R (R Z1551 u86 86) u90 90),(R u113 Z2946 113),(R (R Z5341 u22 22) u86 86)⟩,⟨⟨Z366,(R Z7204 u88 88),Z366,Z366⟩,(R u102 (R Z1973 u98 98) 102),(R u127 Z3263 127),Z6032⟩,⟨⟨Z719,(R Z7505 u88 88),Z719,Z719⟩,Z2345,Z3579,Z6260⟩,⟨Z1154,(R u49 Z2712 49),Z3830,(R Z6542 u98 98)⟩⟩,⟨⟨⟨Z194,Z6906,Z194,Z194⟩,Z1645,(R u60 Z3086 60),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨(R u1 Z424 1),(R Z7250 u98 98),(R u1 Z424 1),(R u1 Z424 1)⟩,Z2015,Z3355,(R Z6092 u116 116)⟩,⟨⟨(R u79 Z754 79),(R Z7686 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z3642,(R Z6338 u116 116)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z2778 u22 22) u38 38),Z3881,(R Z6592 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6696,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u60 Z1401 60),(R u127 Z2847 127),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z6999 u98 98),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u100 Z1851 100),Z3194,Z5956⟩,⟨⟨(R u15 Z622 15),(R Z7343 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2083,Z3465,Z6176⟩,⟨⟨(R u84 Z949 84),(R Z7752 u98 98),(R u84 Z949 84),(R u84 Z949 84)⟩,(R u49 Z2547 49),Z3737,(R Z6412 u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6768,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1497,(R Z2906 u116 116),Z5191⟩,⟨⟨(R u79 Z334 79),(R Z7125 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u102 Z1952 102),(R (R u63 (R (R Z3247 u47 47) u59 59) 63) u64 64),Z5998⟩,⟨⟨Z689,Z7440,Z689,Z689⟩,(R (R (R (R u43 (R Z2212 u11 11) 43) u44 44) u47 47) u59 59),Z3524,(R Z6222 u116 116)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2633 113),Z3795,Z6488⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6845 u98 98) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2956 113),(R (R Z5370 u22 22) u86 86)⟩,⟨⟨(R Z378 u16 16),(R Z7214 u88 88),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1978,(R (R Z3316 u112 112) u124 124),Z6044⟩,⟨⟨Z723,(R (R Z7524 u88 88) u98 98),Z723,Z723⟩,(R u48 Z2352 48),Z3613,Z6280⟩,⟨(R Z1176 u88 88),(R u49 Z2719 49),Z3854,(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6916,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1656 u88 88),(R u63 Z3125 63),(R (R Z5580 u26 26) u90 90)⟩,⟨⟨(R u65 Z446 65),Z7261,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2028,Z3373,Z6108⟩,⟨⟨(R u79 Z787 79),(R (R Z7694 u98 98) u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u49 Z2515 49),Z3651,(R Z6352 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u102 Z2793 102),(R (R Z4752 u22 22) u86 86),Z6616⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6706 u116 116),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),Z2855,(R (R Z5080 u22 22) u86 86)⟩,⟨⟨(R u102 Z288 102),(R Z7019 u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1871,(R Z3201 u64 64),Z5968⟩,⟨⟨(R u79 Z647 79),(R Z7350 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u106 Z2115 106),Z3491,Z6188⟩,⟨⟨(R u84 Z998 84),(R (R Z7766 u98 98) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u49 Z2551 49),Z3758,(R Z6440 u116 116)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6791,(R Z87 u98 98),(R Z87 u98 98)⟩,Z1504,(R (R Z2911 u88 88) u116 116),(R (R Z5324 u22 22) u86 86)⟩,⟨⟨(R u79 Z343 79),Z7184,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u102 Z1959 102),(R u127 Z3251 127),Z6016⟩,⟨⟨Z702,(R (R Z7450 u98 98) u116 116),Z702,Z702⟩,Z2302,Z3546,Z6232⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2645 u116 116),Z3810,Z6520⟩⟩,⟨⟨⟨Z139,Z6867,Z139,Z139⟩,(R u127 (R u79 Z1595 79) 127),(R u60 Z2966 60),(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R Z403 u88 88),Z7236,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1989,Z3324,Z6056⟩,⟨⟨(R u79 Z744 79),(R Z7551 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2381 106),Z3619,(R Z6296 u88 88)⟩,⟨Z1190,(R u113 Z2732 113),Z3862,(R Z6564 u98 98)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6948 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R u63 Z3136 63),Z5886⟩,⟨⟨(R u12 Z460 12),Z7268,(R u12 Z460 12),(R u12 Z460 12)⟩,Z2040,Z3412,Z6124⟩,⟨⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R Z7715 u116 116),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,(R u113 Z2526 113),Z3680,(R (R Z6364 u88 88) u98 98)⟩,⟨Z1341,(R u63 Z2808 63),(R (R Z4784 u22 22) u86 86),Z6628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6645,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1371,(R u63 Z2826 63),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u65 Z237 65),Z6980,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u43 Z1783 43),(R u127 Z3153 127),Z5922⟩,⟨⟨(R u79 Z550 79),Z7276,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u100 Z2062 100),Z3436,Z6144⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z7732,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3703,(R Z6380 u88 88)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6729,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1470,Z2871,Z5094⟩,⟨⟨(R u15 Z309 15),(R Z7039 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1893 u33 33) u38 38),Z3220,Z5980⟩,⟨⟨(R u79 Z659 79),Z7375,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u108 (R u106 Z2166 106) 108),Z3500,Z6200⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z7832,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,Z2594,Z3763,Z6458⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6829 u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1542,(R u49 Z2930 49),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨Z356,Z7200,Z356,Z356⟩,(R u102 Z1970 102),(R u127 Z3258 127),Z6024⟩,⟨⟨Z715,(R Z7494 u88 88),Z715,Z715⟩,(R Z2319 u47 47),Z3572,Z6248⟩,⟨Z1135,(R u49 Z2705 49),Z3820,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z6882 u116 116),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R (R Z1629 u16 16) u64 64),(R u127 Z3057 127),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u1 Z414 1),Z7244,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2006,Z3342,Z6080⟩,⟨⟨(R u79 Z750 79),(R Z7670 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3637,Z6320⟩,⟨(R (R Z1205 u20 20) u22 22),Z2753,Z3874,Z6580⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6668,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1392,(R u127 Z2840 127),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z247,(R Z6989 u116 116),Z247,Z247⟩,(R u100 Z1798 100),(R u127 Z3166 127),(R Z5942 u116 116)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R Z7290 u116 116),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44)⟩,(R u102 (R u100 Z2069 100) 102),Z3460,Z6164⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z7746 u98 98),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u49 Z2544 49),Z3722,(R Z6400 u88 88)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6760,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1482,(R Z2880 u64 64),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u15 Z320 15),(R (R Z7085 u88 88) u98 98),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u102 Z1901 102),Z3225,(R Z5992 u98 98)⟩,⟨⟨Z679,Z7394,Z679,Z679⟩,(R u108 (R u106 Z2175 106) 108),Z3506,Z6208⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R u49 Z2606 49),Z3774,Z6480⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6836 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1552 u86 86) u90 90),(R u113 Z2947 113),(R (R Z5344 u22 22) u86 86)⟩,⟨⟨Z369,(R (R Z7205 u88 88) u98 98),Z369,Z369⟩,(R u102 (R Z1975 u98 98) 102),(R u127 Z3292 127),Z6034⟩,⟨⟨Z720,(R (R Z7512 u88 88) u98 98),Z720,Z720⟩,Z2347,Z3589,Z6264⟩,⟨Z1168,(R u49 Z2713 49),Z3831,(R Z6544 u98 98)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6910,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1653 u88 88),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨(R u1 Z426 1),(R Z7253 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2016,Z3357,Z6096⟩,⟨⟨(R u79 Z755 79),(R Z7689 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),Z3644,(R Z6340 u116 116)⟩,⟨Z1273,(R u102 Z2782 102),Z3884,Z6596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6700,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u60 (R u12 Z1404 12) 60),(R u127 Z2849 127),Z4880⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z7000 u98 98),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u108 (R u100 Z1853 100) 108),Z3195,Z5960⟩,⟨⟨(R u15 Z634 15),Z7345,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u43 Z2095 43),Z3467,(R Z6178 u88 88)⟩,⟨⟨(R u84 Z951 84),(R Z7753 u98 98),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u49 Z2548 49),Z3739,Z6416⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6777,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1499,(R (R Z2907 u88 88) u116 116),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z335 79),(R Z7130 u98 98),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u102 Z1953 102),(R u127 Z3248 127),Z6000⟩,⟨⟨Z690,(R Z7441 u116 116),Z690,Z690⟩,(R (R (R (R u43 (R Z2214 u11 11) 43) u44 44) u47 47) u59 59),Z3525,(R Z6224 u116 116)⟩,⟨Z1063,(R u113 Z2634 113),Z3799,Z6492⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6846 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2958 113),(R (R Z5372 u22 22) u86 86)⟩,⟨⟨(R Z400 u88 88),(R Z7224 u116 116),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1980,Z3317,(R Z6048 u88 88)⟩,⟨⟨(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47),(R (R Z7527 u88 88) u98 98),(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47)⟩,Z2358,Z3614,(R Z6284 u116 116)⟩,⟨(R Z1177 u88 88),Z2724,Z3858,(R (R Z6558 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6921,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1657 u88 88),(R u63 Z3126 63),Z5829⟩,⟨⟨(R u65 Z452 65),(R Z7262 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2030,Z3378,Z6112⟩,⟨⟨(R u79 Z792 79),(R Z7695 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u49 Z2518 49),Z3661,(R Z6354 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u102 Z2796 102),(R (R Z4754 u26 26) u90 90),(R Z6618 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6708 u116 116),Z35,Z35⟩,Z1447,Z2859,(R (R Z5083 u22 22) u86 86)⟩,⟨⟨(R u102 Z291 102),Z7020,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1885,Z3208,Z5970⟩,⟨⟨(R u79 Z648 79),Z7351,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u106 Z2119 106),Z3493,Z6192⟩,⟨⟨(R u84 Z999 84),(R Z7768 u98 98),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u113 Z2572 113),Z3759,Z6444⟩⟩,⟨⟨⟨Z88,(R Z6795 u88 88),Z88,Z88⟩,Z1510,Z2912,(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z344 79),(R Z7185 u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u102 Z1960 102),(R u127 Z3253 127),(R Z6018 u116 116)⟩,⟨⟨Z705,(R Z7451 u98 98),Z705,Z705⟩,Z2303,Z3547,Z6236⟩,⟨(R (R Z1074 u81 81) u86 86),(R u60 Z2652 60),Z3811,(R Z6522 u116 116)⟩⟩,⟨⟨⟨Z141,Z6868,Z141,Z141⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2990 u26 26) u42 42),(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R Z404 u88 88),(R Z7238 u98 98),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1990,Z3325,Z6060⟩,⟨⟨(R u79 Z745 79),Z7641,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u106 (R u102 Z2391 102) 106),Z3620,Z6308⟩,⟨Z1191,(R u113 Z2733 113),Z3863,(R Z6566 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6949 u88 88) u98 98),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1736 u33 33) u36 36) u42 42),(R u63 Z3138 63),Z5890⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z7269 u116 116),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u48 Z2050 48),Z3417,Z6128⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z7716,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,(R u113 Z2527 113),Z3684,(R Z6366 u88 88)⟩,⟨Z1343,(R u63 Z2811 63),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),Z6632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6652,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1376,Z2829,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u65 Z238 65),(R Z6982 u98 98),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u43 Z1785 43),(R u127 Z3154 127),Z5926⟩,⟨⟨(R u79 Z555 79),(R Z7280 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u100 Z2063 100),Z3437,Z6148⟩,⟨⟨Z917,(R (R Z7738 u98 98) u116 116),Z917,Z917⟩,Z2541,Z3704,(R Z6388 u88 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6750 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1471,Z2872,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u15 Z315 15),Z7046,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1894 u33 33) u38 38),Z3221,Z5982⟩,⟨⟨(R u79 Z660 79),Z7381,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u106 Z2168 106),Z3501,Z6202⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z7850 u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,(R u49 Z2595 49),Z3764,Z6460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6831,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1547 u86 86) u90 90),(R u49 Z2932 49),(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨Z359,(R Z7202 u88 88),Z359,Z359⟩,(R u102 (R Z1971 u98 98) 102),(R u127 Z3260 127),Z6026⟩,⟨⟨Z717,(R Z7501 u88 88),Z717,Z717⟩,Z2342,Z3575,Z6252⟩,⟨Z1145,(R u49 Z2706 49),Z3823,(R Z6538 u98 98)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z6883,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R Z1631 u16 16) u64 64),(R u127 Z3062 127),(R (R Z5521 u26 26) u90 90)⟩,⟨⟨(R u1 Z415 1),(R Z7245 u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2009,Z3351,Z6088⟩,⟨⟨(R u79 Z751 79),Z7671,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),Z3639,Z6328⟩,⟨Z1235,(R Z2774 u38 38),Z3875,Z6588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6672,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1393,(R u127 Z2841 127),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R Z269 u38 38),(R Z6994 u98 98),(R Z269 u38 38),(R Z269 u38 38)⟩,(R (R Z1817 u97 97) u107 107),Z3177,Z5946⟩,⟨⟨(R u15 Z620 15),(R Z7291 u116 116),(R u15 Z620 15),(R u15 Z620 15)⟩,(R u102 Z2072 102),Z3463,Z6168⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z7750 u98 98),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u49 Z2545 49),Z3724,Z6404⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6761 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1495,(R Z2883 u64 64),Z5145⟩,⟨⟨(R u79 Z328 79),(R Z7088 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u102 Z1907 102),Z3226,Z5994⟩,⟨⟨Z680,(R Z7395 u116 116),Z680,Z680⟩,(R u108 (R u106 Z2178 106) 108),Z3517,Z6212⟩,⟨(R (R Z1045 u17 17) u22 22),(R u49 Z2610 49),Z3793,(R Z6482 u116 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6837,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1553,(R u113 Z2952 113),(R (R Z5360 u22 22) u86 86)⟩,⟨⟨Z372,(R Z7208 u88 88),Z372,Z372⟩,(R u102 (R Z1976 u98 98) 102),(R u127 Z3294 127),Z6036⟩,⟨⟨Z721,(R Z7515 u88 88),Z721,Z721⟩,Z2348,Z3591,Z6268⟩,⟨Z1171,(R u49 Z2717 49),Z3842,(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6914 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1654 u88 88),(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),(R (R Z5563 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z7254 u98 98) u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2025,Z3359,Z6100⟩,⟨⟨(R u79 Z757 79),(R Z7690 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u49 Z2509 49),Z3647,Z6344⟩,⟨Z1274,(R u102 Z2787 102),Z3885,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6702 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u60 (R u12 Z1413 12) 60),(R u127 Z2850 127),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨Z275,(R Z7006 u116 116),Z275,Z275⟩,(R u108 (R u100 Z1862 100) 108),Z3196,Z5962⟩,⟨⟨(R u79 Z645 79),Z7346,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u43 Z2096 43),Z3488,(R Z6180 u88 88)⟩,⟨⟨(R u84 Z952 84),(R Z7764 u98 98),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u49 Z2549 49),Z3741,Z6436⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6783 u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1500,(R (R Z2908 u88 88) u116 116),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R u79 Z340 79),Z7177,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u102 Z1954 102),(R u127 Z3249 127),Z6002⟩,⟨⟨Z691,Z7443,Z691,Z691⟩,Z2300,Z3536,Z6226⟩,⟨(R (R Z1070 u81 81) u86 86),(R u113 Z2635 113),Z3800,(R Z6496 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u63 (R u15 Z1573 15) 63),Z2961,(R (R Z5394 u22 22) u86 86)⟩,⟨⟨Z401,Z7231,Z401,Z401⟩,Z1983,Z3318,Z6052⟩,⟨⟨(R u79 Z742 79),(R (R Z7530 u88 88) u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u48 Z2364 48),Z3616,Z6288⟩,⟨(R Z1179 u88 88),(R u113 Z2727 113),Z3860,(R (R Z6560 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6929 u116 116),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R u63 Z3127 63),Z5867⟩,⟨⟨Z455,Z7263,Z455,Z455⟩,(R u48 Z2038 48),Z3380,(R Z6116 u88 88)⟩,⟨⟨Z864,Z7703,Z864,Z864⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3663,(R Z6356 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2801 u86 86),Z4763,(R Z6620 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6712,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1452,Z2860,(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R Z294 u86 86),(R Z7034 u116 116),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1886,Z3212,Z5972⟩,⟨⟨(R u79 Z656 79),Z7352,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z2135 u97 97) u107 107),Z3495,(R Z6194 u98 98)⟩,⟨⟨(R u84 Z1004 84),Z7817,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u113 Z2574 113),Z3760,Z6448⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6796 u88 88) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1516,(R u49 Z2920 49),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z346 79),Z7186,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u102 Z1964 102),(R u127 Z3254 127),(R Z6020 u116 116)⟩,⟨⟨Z708,Z7472,Z708,Z708⟩,Z2304,Z3553,(R Z6240 u88 88)⟩,⟨(R Z1075 u81 81),(R u60 Z2658 60),Z3813,Z6528⟩⟩,⟨⟨⟨(R u12 Z146 12),Z6879,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u127 (R u79 Z1599 79) 127),(R u106 Z2997 106),(R (R Z5428 u26 26) u90 90)⟩,⟨⟨(R Z405 u88 88),Z7239,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1993,Z3326,(R Z6062 u98 98)⟩,⟨⟨(R u79 Z746 79),(R Z7645 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u106 (R u102 Z2392 102) 106),Z3632,(R Z6310 u98 98)⟩,⟨Z1192,(R u113 Z2738 113),Z3864,(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6952 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1737 u33 33) u38 38) u42 42),(R u63 Z3140 63),(R Z5898 u88 88)⟩,⟨⟨(R u106 Z492 106),Z7270,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u102 (R u100 Z2057 100) 102),Z3420,(R Z6132 u98 98)⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R Z7727 u116 116),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,(R u113 Z2530 113),Z3686,(R Z6368 u88 88)⟩,⟨(R (R Z1364 u11 11) u59 59),(R u63 Z2814 63),(R (R Z4786 u22 22) u86 86),Z6640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6660,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1388,(R u127 Z2834 127),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u65 Z239 65),Z6984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1788 u33 33) u36 36),(R u127 Z3162 127),Z5930⟩,⟨⟨(R u12 Z579 12),(R Z7287 u116 116),(R u12 Z579 12),(R u12 Z579 12)⟩,Z2066,Z3439,Z6156⟩,⟨⟨Z935,(R Z7739 u98 98),Z935,Z935⟩,(R u49 Z2542 49),Z3716,(R (R Z6390 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6753,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1478,Z2875,(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u15 Z317 15),(R Z7050 u116 116),(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1896 u33 33) u38 38),Z3223,Z5984⟩,⟨⟨Z671,Z7382,Z671,Z671⟩,(R u106 Z2172 106),Z3503,Z6204⟩,⟨(R (R u84 Z1020 84) u116 116),(R u49 Z2597 49),Z3765,Z6464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6832,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1548 u86 86) u90 90),(R u113 Z2943 113),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨Z365,(R Z7203 u88 88),Z365,Z365⟩,(R u102 (R Z1972 u98 98) 102),(R u127 Z3261 127),Z6028⟩,⟨⟨Z718,(R (R Z7502 u88 88) u98 98),Z718,Z718⟩,Z2344,Z3578,(R Z6256 u98 98)⟩,⟨Z1153,(R u49 Z2707 49),Z3829,(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z6887 u88 88),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1644,(R (R Z3068 u107 107) u124 124),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨(R u1 Z423 1),Z7246,(R u1 Z423 1),(R u1 Z423 1)⟩,Z2013,Z3352,(R Z6090 u116 116)⟩,⟨⟨(R u79 Z753 79),(R Z7685 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),Z3641,Z6336⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z2776 u22 22) u38 38),Z3880,(R Z6590 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6692 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1394,(R u127 Z2846 127),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z6998 u98 98) u116 116),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u108 (R u100 Z1849 100) 108),Z3184,Z5954⟩,⟨⟨(R u15 Z621 15),(R Z7313 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u100 Z2075 100),Z3464,Z6172⟩,⟨⟨(R u84 Z948 84),(R (R Z7751 u98 98) u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u49 Z2546 49),Z3733,(R Z6410 u98 98)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6762,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1496,(R Z2884 u64 64),Z5184⟩,⟨⟨(R u79 Z331 79),(R Z7091 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1923 u97 97),Z3227,Z5996⟩,⟨⟨Z688,Z7397,Z688,Z688⟩,(R u106 (R Z2187 u98 98) 106),Z3519,Z6220⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2632 113),Z3794,Z6486⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6838,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2955 113),(R (R Z5365 u22 22) u86 86)⟩,⟨⟨(R Z377 u16 16),(R Z7211 u88 88),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1977,(R u127 Z3299 127),Z6040⟩,⟨⟨Z722,(R Z7518 u88 88),Z722,Z722⟩,(R u48 Z2351 48),Z3596,Z6272⟩,⟨Z1174,(R u49 Z2718 49),Z3847,(R Z6554 u98 98)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6915,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1655,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),(R (R Z5565 u26 26) u90 90)⟩,⟨⟨(R u65 Z441 65),(R Z7255 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2027,Z3372,Z6104⟩,⟨⟨(R u79 Z786 79),(R Z7693 u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u49 Z2514 49),Z3649,Z6348⟩,⟨Z1277,(R u102 Z2791 102),Z3886,Z6608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6704 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1425 84),(R u127 Z2852 127),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u102 Z282 102),Z7007,(R u102 Z282 102),(R u102 Z282 102)⟩,(R (R u100 (R Z1867 u98 98) 100) u116 116),Z3197,Z5964⟩,⟨⟨(R u79 Z646 79),Z7349,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2108 u33 33) u42 42),Z3489,Z6184⟩,⟨⟨(R Z969 u81 81),(R Z7765 u98 98),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u49 Z2550 49),Z3756,(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6790 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1503,(R (R Z2910 u88 88) u116 116),(R (R Z5316 u22 22) u86 86)⟩,⟨⟨(R u79 Z341 79),Z7181,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u102 Z1958 102),(R u127 Z3250 127),Z6008⟩,⟨⟨(R Z695 u16 16),(R Z7445 u98 98),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2301,Z3545,Z6228⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2636 113),Z3808,Z6504⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6866 u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u127 (R u79 Z1589 79) 127),Z2965,(R (R Z5411 u22 22) u86 86)⟩,⟨⟨(R Z402 u88 88),(R Z7235 u116 116),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1984,Z3320,Z6054⟩,⟨⟨(R u79 Z743 79),(R (R Z7549 u88 88) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 (R u102 Z2379 102) 106),Z3618,Z6292⟩,⟨(R Z1180 u88 88),(R u113 Z2731 113),Z3861,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6930,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R u63 Z3128 63),Z5882⟩,⟨⟨Z459,Z7265,Z459,Z459⟩,(R u48 Z2039 48),Z3395,Z6120⟩,⟨⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R Z7709 u116 116),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,(R u113 Z2525 113),Z3668,(R (R Z6362 u88 88) u98 98)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2806,Z4767,Z6624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6720,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1456,Z2862,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨Z300,(R Z7035 u116 116),Z300,Z300⟩,Z1891,Z3214,(R Z5974 u88 88)⟩,⟨⟨(R u79 Z657 79),(R (R Z7359 u98 98) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u108 (R u106 Z2163 106) 108),Z3496,(R Z6196 u98 98)⟩,⟨⟨(R u84 Z1010 84),(R Z7830 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u113 Z2576 113),Z3761,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6803 u88 88) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1529,(R u49 Z2921 49),(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨Z353,Z7198,Z353,Z353⟩,(R u102 Z1965 102),(R u127 Z3255 127),Z6021⟩,⟨⟨Z711,(R Z7486 u116 116),Z711,Z711⟩,Z2314,Z3559,Z6244⟩,⟨Z1129,(R (R Z2670 u20 20) u36 36),Z3816,Z6532⟩⟩,⟨⟨⟨(R u12 Z152 12),Z6880,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1606,(R u106 Z3008 106),Z5432⟩,⟨⟨Z406,Z7240,Z406,Z406⟩,(R Z2001 u47 47),Z3327,(R Z6064 u98 98)⟩,⟨⟨(R u79 Z747 79),(R Z7650 u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u102 Z2394 102),Z3633,(R Z6312 u98 98)⟩,⟨Z1202,(R u113 Z2744 113),Z3866,Z6572⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6955 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1765,(R u127 Z3151 127),Z5906⟩,⟨⟨(R u106 Z503 106),Z7274,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u102 Z2059 102),Z3432,Z6136⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R Z7730 u116 116),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,(R u113 Z2531 113),Z3688,(R Z6374 u88 88)⟩,⟨(R (R Z1366 u11 11) u59 59),(R u63 Z2815 63),(R (R Z4787 u22 22) u86 86),(R Z6642 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16984 ok16984)
