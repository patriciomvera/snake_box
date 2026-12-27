import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 81369766526996) (lf 57349)) (node (lf 102816082649227) (lf 1135024762163740688) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079625) (lf 1116992771199696950) (lf 16175079625) (lf 16175079625)) (node (lf 68727060930637) (lf 860285396503117862) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490004101) (lf 3539277) (lf 1044925280483246116) (lf 13490004101)) (node (lf 3422855189) (lf 1008916274136809500) (lf 3422855189) (lf 3422855189)) (node (lf 53332287348821) (lf 9150548936441364922432) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867123) (lf 6376063036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159239) (lf 3375481) (lf 97862440943666) (lf 12282159239)) (node (lf 68723839311931) (lf 105558753935400) (lf 68723839311931) (lf 68723839311931)) (node (lf 16913268957) (lf 9298239990318203011150) (lf 16913268957) (lf 16913268957)) (node (lf 8389615731) (lf 122610311200856) (lf 8389615731) (lf 8389615731))) (node (node (lf 2214830097) (lf 105557411561488) (lf 945863679793578052) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 8265105209906579554348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 909801896486076424) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3277107) (lf 8707809040083765051412) (lf 1204363)) (node (lf 1941677) (lf 117653515862044) (lf 1941677) (lf 1941677)) (node (lf 102158438020455122562727954) (lf 864793388674187322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584210991) (lf 1098983323579875366) (lf 7584210991) (lf 7584210991))) (node (node (lf 1409162) (lf 3408215) (lf 8707773020082839044132) (lf 1409162)) (node (lf 11363716799950563344404) (lf 119852807913500) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 51133398278219) (lf 1008916274136842312) (lf 51133398278219) (lf 51133398278219)) (node (lf 136355885498596) (lf 1004418178778546244) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1269787) (lf 3383707) (lf 990893079265771576) (lf 1269787)) (node (lf 516155) (lf 5637767208) (lf 516155) (lf 516155)) (node (lf 17248821469) (lf 1135043453861691476) (lf 17248821469) (lf 17248821469)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099))) (node (node (lf 1466531) (lf 927837185984806928) (lf 990902974870650954) (lf 1466531)) (node (lf 12101532535098123517960) (lf 864786791067549742) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454227497) (lf 81370236518420) (lf 62129454227497) (lf 62129454227497)) (node (lf 17248952545) (lf 1098953083654438920) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1351813) (lf 3375425) (lf 8707610890496253411364) (lf 1351813)) (node (lf 12953444525) (lf 1080959575597105180) (lf 12953444525) (lf 12953444525)) (node (lf 51132995624981) (lf 9298239979323086733370) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 1004411580500721714) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149535729000462) (lf 3408225) (lf 828753594928267302) (lf 149535729000462)) (node (lf 9076653868811560468630) (lf 900814488306286632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 9150548940839411433544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 1004418178912763974) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962132) (lf 105558217064483) (lf 8560280143281303289912) (lf 10478020867438799962132)) (node (lf 565315) (lf 138546787287080) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 860285394489851912) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 6789140484234552836104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811084653856798556166) (lf 981886979388424208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1116988373153185838) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 860285396368900132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457287) (lf 8560027921910960783380) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 828752495416639524) (lf 11208302727)) (node (lf 92487031319406406267060242) (lf 1135009369000722460) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974708232082422267924) (lf 1080969471202000960) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679251) (lf 1004418177973239864) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 8560280133385698639910) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 100060658843688) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 131948912214092) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643491687329514818043960) (lf 1044946171204460618) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 778255) (lf 123151745450051) (lf 990902974870536252) (lf 778255)) (node (lf 109964384813188) (lf 7379562415175108132908) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906709733) (lf 990866691188293640) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 765686707470549000) (lf 2105591) (lf 2105591))) (node (node (lf 57727112224777) (lf 1008916274136809488) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455082893380) (lf 9298276001523035996206) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 801722103438393364) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3506473) (lf 1098959680723976212) (lf 548869)) (node (lf 8633913991695749628042) (lf 1117024657037197328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107962574) (lf 1008906378532257846) (lf 16107962574) (lf 16107962574)) (node (lf 110016824881924623630630988) (lf 105014501015590) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171595) (lf 3457359) (lf 7453367401470543560740) (lf 1171595)) (node (lf 4094107669) (lf 113254932774940) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 9150566950839874437184) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852679253) (lf 127556167467068) (lf 7852679253) (lf 7852679253))) (node (node (lf 12416376981) (lf 3473785) (lf 9002893911361545863218) (lf 12416376981)) (node (lf 68723570860061) (lf 1080969471201902632) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1080981565829988436) (lf 778327) (lf 778327)) (node (lf 8255332443) (lf 129757338239064) (lf 8255332443) (lf 8255332443))) (node (node (lf 6509830161) (lf 5637472272) (lf 990899676335767620) (lf 6509830161)) (node (lf 1646665) (lf 9150593961442522431532) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 122605479100436) (lf 15638257831) (lf 15638257831)) (node (lf 8658034785) (lf 1062924286098374664) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1062930883168370708) (lf 1089541)) (node (lf 11142328850567594852366) (lf 136347495235612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 9298023806540972556346) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194343) (lf 105014769451050) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3211609) (lf 9002956954059747770404) (lf 1140973579)) (node (lf 93696104730989123407855654) (lf 138546787287068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 7896134315027861192776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147507) (lf 1004423676336767044) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959644179) (lf 3539327) (lf 7305793459875714990136) (lf 3959644179)) (node (lf 1564859) (lf 131948912148520) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 9298239994716249522262) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 6051198663690790535176) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6778331173) (lf 1008901980485435408) (lf 1062964968028831826) (lf 6778331173)) (node (lf 15638012103) (lf 9150449847353957941294) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 1044940126843371540) (lf 62129453998121) (lf 62129453998121)) (node (lf 3187075) (lf 9003074032256896827400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 7231889378995314442276) (lf 13221798021)) (node (lf 12886327468) (lf 900819985864507420) (lf 12886327468) (lf 12886327468)) (node (lf 51133264076869) (lf 900825484228100160) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657395039200706664) (lf 122607492595762) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422724115) (lf 3514795) (lf 8560118003799113007142) (lf 3422724115)) (node (lf 8120639543) (lf 1135001672419213352) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 9150593976835685220424) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 1044943972181205062) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606868) (lf 105558753960000) (lf 9003056044246666379320) (lf 10478164998020038606868)) (node (lf 1614019) (lf 1135024762163740712) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 882780300131205128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054703836) (lf 738665111585325064) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035927981531652258) (lf 927847081589604368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 963865983540953134) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 105014366797860) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293449) (lf 747678906030800916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 7748461263454904713252) (lf 11208417415)) (node (lf 837769598262853778) (lf 105558753935388) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 8265069192104676802624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7718199347) (lf 122607895248952) (lf 7718199347) (lf 7718199347))) (node (node (lf 5704491029) (lf 3285391) (lf 801734196187250730) (lf 5704491029)) (node (lf 94902964506261946789871642) (lf 1116992771199516712) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 1008923970718318668) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554745) (lf 1098989372571549770) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319055) (lf 105557411463184) (lf 1098993765584617532) (lf 1319055)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1062954524547579912) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 9002812823478508863496) (lf 2056439) (lf 2056439))) (node (node (lf 10920940896786378424328) (lf 5637767184) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12322920488879339945998) (lf 864791189114060854) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 990896932388569124) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 9002812830075578630164) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 95660598951964) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757764691) (lf 9150548930943806783542) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104127639725) (lf 891803992060379174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3195219) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 7852204053) (lf 123151745384476) (lf 7852204053) (lf 7852204053)) (node (lf 66526426865737) (lf 9298167925027583557696) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131093) (lf 129749620613180) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416360585) (lf 3219847) (lf 9003001997752602951730) (lf 12416360585)) (node (lf 35738221912093) (lf 109956800512040) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1080983764853276756) (lf 1827031) (lf 1827031)) (node (lf 16980599027) (lf 1044957723861254236) (lf 16980599027) (lf 16980599027))) (node (node (lf 15101075617) (lf 136347495235600) (lf 8560280149878373056580) (lf 15101075617)) (node (lf 57730333745223) (lf 819750794793762862) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 8657838145) (lf 882780299661443080) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 16040452267) (lf 1135001672419213340) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 8855337977568157040698) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040943791) (lf 1098983323848310826) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3440987) (lf 8560280132286187012132) (lf 5301985295)) (node (lf 101717107957911) (lf 1135026961187029020) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 963880277192114248) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986798679) (lf 1062957271447494724) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 5100560412) (lf 891813887195267128) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 1008919572671741992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 7231790284410349322248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284114751620) (lf 864791188308672528) (lf 1044956066809086040) (lf 1026915284114751620)) (node (lf 13490495625) (lf 900815588623450158) (lf 13490495625) (lf 13490495625)) (node (lf 108807751456828358694338600) (lf 1062930883168428052) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3285391) (lf 6789140490831622602772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8707628904894762926116) (lf 2617319431)) (node (lf 16107700396) (lf 864793387331960860) (lf 16107700396) (lf 16107700396)) (node (lf 48933972254741) (lf 8855337980866691924032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 1062954527366152242) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 3228003) (lf 945847186716327974) (lf 10403094675)) (node (lf 4362543145) (lf 95662612267048) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 9298276015816687157320) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 1098987168514957382) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270351) (lf 1116998268757737507) (lf 945863679390810172) (lf 270351)) (node (lf 1613893) (lf 1135026961187029032) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004411577682149384) (lf 7047258181) (lf 7047258181)) (node (lf 1056879) (lf 9002749773083725561864) (lf 1056879) (lf 1056879))) (node (node (lf 31338833174565) (lf 1008911876090232848) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 1116988373153251374) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 891817740586237988) (lf 1925227) (lf 1925227)) (node (lf 3440913) (lf 6789167512429386874900) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8707691955289546227748) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1080969471201902620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038389123694614) (lf 963875879145603136) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 1062972119954849848) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3457393) (lf 828755795830571050) (lf 3691175955)) (node (lf 138001260109979) (lf 102259682132008) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718491165) (lf 1117015860944044108) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905641238713) (lf 1004423677276291154) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269903) (lf 117653515763728) (lf 1062970465587003452) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 9150485875051465343020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547813) (lf 860277698713649172) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 7748461248061741924360) (lf 2023663) (lf 2023663))) (node (node (lf 90068884478223274941366282) (lf 981897974504865808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 9150449851752004452406) (lf 13893197967) (lf 13893197967)) (node (lf 15772246187) (lf 1044925280483532836) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 7748461254658811691028) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 8560199058696801173524) (lf 1335429)) (node (lf 1417387) (lf 109955994943516) (lf 1417387) (lf 1417387)) (node (lf 63228026183699) (lf 9298276005921082507318) (lf 63228026183699) (lf 63228026183699)) (node (lf 1957999) (lf 91265841168422) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3391829) (lf 8560181053094384680996) (lf 13624500363)) (node (lf 7852040213) (lf 113255335444508) (lf 7852040213) (lf 7852040213)) (node (lf 12691900403601495457864) (lf 927851479636213832) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028069) (lf 1004411581708681284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101165808402580) (lf 3441021) (lf 891813885987225656) (lf 101165808402580)) (node (lf 8389107757) (lf 1080973869248479272) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517664) (lf 1117015860944044116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846315739) (lf 1099000919389798492) (lf 16846315739) (lf 16846315739))) (node (node (lf 417827) (lf 1135001672419213328) (lf 9003074065242245660740) (lf 417827)) (node (lf 48933166948361) (lf 9297978763947629002798) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 945860935041040404) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050817) (lf 891787498916200456) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 96218744414351) (lf 95662612267036) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 1080966172667183162) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 97862910705714) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3244381) (lf 9003056033251550101540) (lf 13892706439)) (node (lf 135801968418983) (lf 1135039055815114780) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 1117002666804412488) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130775) (lf 1099000917779185732) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 105557411561507) (lf 990893079266000952) (lf 981886983751221386)) (node (lf 11806492703664705568800) (lf 117653516222504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 860277697908342792) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 9002677715489687502856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 56628540153895) (lf 1116992771199516688) (lf 1099005860212703320) (lf 56628540153895)) (node (lf 1663051) (lf 927837185985052718) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 860278799299035172) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7453223277486374420500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 801730899531415588) (lf 4765048839)) (node (lf 7717969971) (lf 963872580610506780) (lf 7717969971) (lf 7717969971)) (node (lf 64327672045589) (lf 105558754033728) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105585) (lf 1004410481391730744) (lf 2105585) (lf 2105585))) (node (node (lf 14161207443) (lf 3178857) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 11511308769138242404392) (lf 1116988373152940072) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605901) (lf 1135020364117164108) (lf 68725718605901) (lf 68725718605901)) (node (lf 66527500640313) (lf 111057050468426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778267) (lf 1008916274136809539) (lf 1062957271447273532) (lf 778267)) (node (lf 97926681079912863791333380) (lf 1117024657037197352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 945860934235734024) (lf 7315693605) (lf 7315693605)) (node (lf 974959) (lf 8117315064743311228936) (lf 974959) (lf 974959))) (node (node (lf 57728185999399) (lf 109956263641104) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 9150593962542034059310) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 909817291058266148) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 801722101559345172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 909817289648865316) (lf 40134926016521)) (node (lf 7852204083) (lf 927851479636181020) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553951430) (lf 1116998268757901376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315731) (lf 108864469516348) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499287) (lf 3539315) (lf 828760191998033970) (lf 1499287)) (node (lf 1126004372998013082) (lf 1135009369000722472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15034196186) (lf 1135043453861691468) (lf 15034196186) (lf 15034196186)) (node (lf 1121531563521933496) (lf 1062972121699680338) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1564823) (lf 138546786828304) (lf 1099008059235991612) (lf 1564823)) (node (lf 118211393167559) (lf 9298086849239174463532) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449944167) (lf 1004393986301149204) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 129204361732267) (lf 136347495596048) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 8855337975369133785142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 1062972118612672548) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227941) (lf 882786895388966932) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 990873288056471572) (lf 90117)) (node (lf 6862972516324592599178) (lf 1008926169741606928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429406408) (lf 8855364996966898057270) (lf 131956429406408) (lf 131956429406408)) (node (lf 68727060930605) (lf 1004400584578973734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 3359055) (lf 1062939679261163556) (lf 109960357789828)) (node (lf 7852154917) (lf 1080973869248479260) (lf 7852154917) (lf 7852154917)) (node (lf 48934106603593) (lf 9298122889031309770816) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306159701) (lf 14965997628) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642887) (lf 3408249) (lf 990889780730888242) (lf 14429642887)) (node (lf 4094124077) (lf 963875879145439272) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 9298276019115222040654) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 127550328922200) (lf 8389615723) (lf 8389615723))) (node (node (lf 4362346525) (lf 109955994943504) (lf 8117513256112264724548) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 9150548925446248644652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 828743701672427540) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 74772696760328) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3375413) (lf 9002956945263654748180) (lf 1335435)) (node (lf 15906218149) (lf 119852807553052) (lf 15906218149) (lf 15906218149)) (node (lf 102158438020456222074355730) (lf 8265006138411358617658) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449960495) (lf 1098969576328912934) (lf 7449960495) (lf 7449960495))) (node (node (lf 11543855236) (lf 3424599) (lf 945846087607533604) (lf 11543855236)) (node (lf 11363716799950965997588) (lf 123151745450012) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 50033349713947) (lf 1080973869248512072) (lf 50033349713947) (lf 50033349713947)) (node (lf 138554908754148) (lf 107758515585092) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946378251) (lf 3408255) (lf 1044936275599523896) (lf 1946378251)) (node (lf 516151) (lf 117653516156968) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 8265123247394833252438) (lf 15101304993) (lf 15101304993)) (node (lf 2072701) (lf 1099005867393450088) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 95663149137936) (lf 1062960569982320714) (lf 1351717)) (node (lf 13490512069) (lf 864786791604420654) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 122605479329812) (lf 66527500738601) (lf 66527500738601)) (node (lf 17248952513) (lf 8560280116893024223240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1613957) (lf 3408193) (lf 9002758795676143108132) (lf 1613957)) (node (lf 16174669997) (lf 1116988373152940060) (lf 16174669997) (lf 16174669997)) (node (lf 64327135158341) (lf 9298276008120105762874) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662171752) (lf 1004418177570586674) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3440993) (lf 7231952430489609371686) (lf 1224996691971784712)) (node (lf 1515577) (lf 94563100622888) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 108858027212870) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875818004) (lf 105558217089088) (lf 8707854095871248138296) (lf 10478164982626875818004)) (node (lf 581699) (lf 1008923970718318632) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 828737104602660872) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 738665109706276872) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88859811120682653817520134) (lf 1135009369000722448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 927837186387722286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 1004400584444756004) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178761) (lf 8707601874500905631764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 7231952429390097743908) (lf 13355786375)) (node (lf 102816619585683) (lf 900825483422728220) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400518164) (lf 1116998268757835840) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852679219) (lf 101160975851576) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3195245) (lf 8707908129171172032550) (lf 1220629)) (node (lf 136352328261814) (lf 100061195714600) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555767837) (lf 136347495596108) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445145505848) (lf 1044957722653294666) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614215221262) (lf 2684583952) (lf 1044946171204288572) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 864785692092792876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1004423672310235144) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 8707628889501600137224) (lf 2105583) (lf 2105583))) (node (node (lf 57728185999369) (lf 1080973869248479248) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089550922) (lf 837769591349788726) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16040960235) (lf 105014367027236) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 8117369114535909539860) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 7748515297854340235284) (lf 90119)) (node (lf 1417261) (lf 1135039055815114768) (lf 1417261) (lf 1417261)) (node (lf 16107962568) (lf 1080963973643927606) (lf 16107962568) (lf 16107962568)) (node (lf 110016824881924623630630956) (lf 122606687060006) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269899) (lf 3490127) (lf 7748515306650433257508) (lf 1269899)) (node (lf 7852236857) (lf 5637767196) (lf 7852236857) (lf 7852236857)) (node (lf 66526426882121) (lf 9298140903429819285568) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867093) (lf 127550328922172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376969) (lf 3506553) (lf 9002902918560800620594) (lf 12416376969)) (node (lf 4362575917) (lf 1116998268757737512) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 1117010363385823316) (lf 778319) (lf 778319)) (node (lf 8255266907) (lf 134153237332056) (lf 8255266907) (lf 8255266907))) (node (node (lf 6510092321) (lf 119852807553040) (lf 1044942872669519940) (lf 6510092321)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 882810540257738772) (lf 16040911047) (lf 16040911047)) (node (lf 8658034753) (lf 1098953083654209544) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1098959680724205588) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 138546786926620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 900822185156345914) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194319) (lf 882798991828877354) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3277145) (lf 1044925280483475492) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 1117010363385823260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 8043708267617806041160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 1044942878508122180) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644171) (lf 119857706909712) (lf 7748515317645549535288) (lf 3959644171)) (node (lf 1564855) (lf 136347495530536) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 9298276023513268551766) (lf 942181) (lf 942181)) (node (lf 68727329235005) (lf 6124985639985762959368) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88255274378863047984037892) (lf 1080959575597105168) (lf 1098993765584666706) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 9298023799943902789678) (lf 13490512009) (lf 13490512009)) (node (lf 66527500509225) (lf 1044916484390510612) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3522881) (lf 7305676355290286866468) (lf 1105927)) (node (lf 16107552940) (lf 100060658843676) (lf 16107552940) (lf 16107552940)) (node (lf 64327672078421) (lf 7896107289032050409536) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194345) (lf 1004423675128807474) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 3539297) (lf 8707691956389057855526) (lf 5570207763)) (node (lf 35737953558569) (lf 837765192095219752) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 9298167929425630068808) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440393833) (lf 1044957722384859206) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958036) (lf 1008911876090232867) (lf 9003074058645175894072) (lf 10478164998020239958036)) (node (lf 1630403) (lf 1008926169741606952) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1004410478170505224) (lf 1876069) (lf 1876069)) (node (lf 1153060609204256988) (lf 8117306057544056471560) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1035923583015338118) (lf 105558753935376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 981880382318870574) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129425608) (lf 882810541331480612) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326217) (lf 7231871355800711905300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 828752497295687716) (lf 13355901063)) (node (lf 1089973376620322978) (lf 963875879145439260) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103366625961301253300994070) (lf 8855365002464456196160) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111830139851395719213236274) (lf 990896933730746424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981046450943836164) (lf 3375473) (lf 9002812842170206535722) (lf 10182981046450943836164)) (node (lf 94905178124558541550665770) (lf 1135007169977434152) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556749) (lf 1117010363385823308) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775456441) (lf 1098989367538212938) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564833) (lf 109955994845200) (lf 120952453791804) (lf 1564833)) (node (lf 47834058006599) (lf 7896107278036934131756) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 1062924286098661384) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 828737102253850632) (lf 2056431) (lf 2056431))) (node (node (lf 1400875) (lf 117653516156944) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 864791189650931766) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 990882084351082532) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 828743699323617300) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 8707745989688981749780) (lf 1106053)) (node (lf 59927477723173) (lf 100059182333980) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026200147) (lf 9150593966940080570422) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104396091565) (lf 1004411579695415334) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 3227987) (lf 8707745998485074772004) (lf 13624270987)) (node (lf 4093943829) (lf 131948912148508) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769417) (lf 9150666030031676768320) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566549) (lf 134148203995196) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458889) (lf 3375485) (lf 9003056040948131495986) (lf 12416458889)) (node (lf 68723839311917) (lf 963880277192015912) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 1117012562409111636) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 1062970465587028060) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 138546786926608) (lf 9003002007648207601732) (lf 303139)) (node (lf 48933166964745) (lf 819750795330633774) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959)) (node (lf 17249050873) (lf 8560172030501967134728) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3326265) (lf 6567788577942053109796) (lf 4630683653)) (node (lf 11745419407) (lf 819750793317302300) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 102260219150394) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911055) (lf 1098971775352168490) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3473755) (lf 8707854084876131860516) (lf 11745222795)) (node (lf 135802102669491) (lf 1117015860944044060) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 981894675970031688) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986667575) (lf 1062972120760156228) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 10939367452) (lf 8560181064089500958776) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 1080977167783411752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 122605479125012) (lf 942147) (lf 942147)) (node (lf 114852675792889672658288700) (lf 7748299118475156291592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 100061195714576) (lf 1062970465587003480) (lf 1368103)) (node (lf 128106595131529) (lf 8265042160611307880494) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 1062972117538930708) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293443) (lf 738671706776043540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 6789203550022498926628) (lf 4764803079)) (node (lf 1466419) (lf 900822184887795740) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 9150485886046581620800) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974509) (lf 1098983324385181746) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 3260771) (lf 91265371176998) (lf 12013707411)) (node (lf 8120705081) (lf 927837185984806952) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294605) (lf 113255335444556) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528306077753) (lf 1099000917913403462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778273) (lf 1116998268757762112) (lf 107758045659196) (lf 778273)) (node (lf 46734412161093) (lf 1080987063388209192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 909832137216704520) (lf 7047258149) (lf 7047258149)) (node (lf 1056863) (lf 6789149491433807593480) (lf 1056863) (lf 1056863))) (node (node (lf 22542605918217) (lf 1080969471201902608) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 1135002771931168814) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 891802892548751396) (lf 7449976939) (lf 7449976939)) (node (lf 3457297) (lf 765693304540315668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3260747) (lf 9002839860469435924516) (lf 22541129293831)) (node (lf 4094107699) (lf 1116998268757737500) (lf 4094107699) (lf 4094107699)) (node (lf 135804116164807) (lf 981890277923520576) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 107764957872188) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3482023) (lf 8707691958588081111082) (lf 5838921751)) (node (lf 855786745484361882) (lf 1008908577555300392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105181121531399715726983244) (lf 1135030259721961548) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141303956185273) (lf 1044950569250971730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564827) (lf 119852807454736) (lf 1098999263142838332) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 9298059827641410191404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 738671709124853780) (lf 15369543845) (lf 15369543845)) (node (lf 2023647) (lf 828737104132898824) (lf 2023647) (lf 2023647))) (node (node (lf 90068884532266470469812234) (lf 119852807913488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 9298023804341949300790) (lf 16040714439) (lf 16040714439)) (node (lf 9224444023324234301610) (lf 1044957720103157796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 828743701202665492) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 9002920916466635718676) (lf 1597573)) (node (lf 11611234469) (lf 5100601372) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020456222141603906) (lf 7379562422871689527354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211051) (lf 122606687289382) (lf 7584211051) (lf 7584211051))) (node (node (lf 11543855236) (lf 3424597) (lf 8707755005684329529380) (lf 11543855236)) (node (lf 11363464596172407341076) (lf 1008919572671741980) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12691900407449987498056) (lf 109956800544840) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1135043461982863588) (lf 909834883244310596) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165137297544) (lf 3506557) (lf 909828284765143096) (lf 101165137297544)) (node (lf 8389107741) (lf 1117002666804314152) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537184) (lf 1135030259721961556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846315707) (lf 1062977062656868447) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 819750793317302288) (lf 1044943972181147718) (lf 1351843)) (node (lf 57729259970569) (lf 837765193840148526) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 945837291984273428) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249018097) (lf 8560181037701221892104) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 747687704002871332) (lf 11074084997)) (node (lf 131403384971407) (lf 95663149137948) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 1135009369000935482) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 882810542271004722) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3277149) (lf 9003074047650059616292) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1135043453861691420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1135017065582329928) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 909835982755938374) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237069845) (lf 105557613084712) (lf 1044936275599753272) (lf 51129237069845)) (node (lf 12953526433) (lf 123151745450024) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 738665112055087112) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 6125057697579801018376) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 30239724199943) (lf 1135007169977434128) (lf 1099008059235991640) (lf 30239724199943)) (node (lf 50033081294923) (lf 95663149383726) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 747687704472633380) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 7748371182666264117268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79187223900077411688054791) (lf 3162439) (lf 8117369123332002562084) (lf 79187223900077411688054791)) (node (lf 7718002739) (lf 1008908577555300380) (lf 7718002739) (lf 7718002739)) (node (lf 64327135043605) (lf 963875879145537600) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 891813887665029176) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3211625) (lf 9002893904764476096550) (lf 12013756563)) (node (lf 12953526455) (lf 1135002771930857512) (lf 12953526455) (lf 12953526455)) (node (lf 51133398229021) (lf 117653516222540) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955258445950943320) (lf 122609103208522) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 188431) (lf 5637767235) (lf 1098986069003108412) (lf 188431)) (node (lf 97926681115941660810297348) (lf 1135039055815114792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 945830694914506760) (lf 7852564549) (lf 7852564549)) (node (lf 909407) (lf 8560036922513145774088) (lf 909407) (lf 909407))) (node (node (lf 57727112241161) (lf 109956800512016) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 9298167915131978907694) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960491) (lf 1004413778584485924) (lf 7449960491) (lf 7449960491)) (node (lf 3195157) (lf 7231925398996240449556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205152082650513412) (lf 3440973) (lf 945846087204700196) (lf 9740205152082650513412)) (node (lf 4094058533) (lf 109956800512028) (lf 4094058533) (lf 4094058533)) (node (lf 999917328870719638) (lf 1135012667535818816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315699) (lf 122608834625596) (lf 16846315699) (lf 16846315699))) (node (node (lf 1761431) (lf 3277173) (lf 828760193877082162) (lf 1761431)) (node (lf 9224227823600260169882) (lf 900825483422728232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295962) (lf 963883575726997582) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410315186360) (lf 1098993770618060882) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1826967) (lf 95660598951952) (lf 891820484265033796) (lf 1826967)) (node (lf 127008023060679) (lf 963864884029325356) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 860280997248581652) (lf 7986815079) (lf 7986815079)) (node (lf 9445859000902036996286) (lf 9002839845076273135624) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 102815948431499) (lf 138546787287056) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101190345) (lf 9150485880549023481910) (lf 15101190345) (lf 15101190345)) (node (lf 62129722712109) (lf 1098983323445657636) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309861) (lf 891794094777925652) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 1044916484390223892) (lf 155653)) (node (lf 8633913991695816810658) (lf 1080983764853276688) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15034073288) (lf 9298086854736732602422) (lf 15034073288) (lf 15034073288)) (node (lf 62129722466349) (lf 860288695038050342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3408207) (lf 1098968476816998436) (lf 1138699)) (node (lf 7852154901) (lf 1117002666804314140) (lf 7852154901) (lf 7852154901)) (node (lf 66526426882133) (lf 8265123235300205346880) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329415253) (lf 120952655151164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429905047) (lf 3424633) (lf 1044932977064640562) (lf 14429905047)) (node (lf 4094124061) (lf 981890277923356712) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 981902372551442516) (lf 794719) (lf 794719)) (node (lf 8389615707) (lf 127558314950744) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830173) (lf 5100601360) (lf 8707809066472044118084) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 9298122878036193493036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1004403881905946644) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 990866690986704904) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3424565) (lf 990873288056700948) (lf 1597579)) (node (lf 1433647) (lf 123151745089564) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 8855301948771138011194) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449731119) (lf 1099000915765919782) (lf 7449731119) (lf 7449731119))) (node (node (lf 1409156) (lf 3490135) (lf 8117513238520078680100) (lf 1409156)) (node (lf 1499191) (lf 131948912214044) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 1117002666804346952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 138555110105316) (lf 122608700555332) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3959660571) (lf 3441023) (lf 1062950674377441336) (lf 3959660571)) (node (lf 516143) (lf 119852807847976) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 9150593984532266614870) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727732084845) (lf 1099008064269221996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3020234789) (lf 963865983540641808) (lf 990907372917162066) (lf 3020234789)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 990873288258060308) (lf 66528037642313) (lf 66528037642313)) (node (lf 17248821441) (lf 8707908112678497615880) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 6789167521225479897124) (lf 11074183301)) (node (lf 16174817455) (lf 1135002771930857500) (lf 16174817455) (lf 16174817455)) (node (lf 46734814781461) (lf 900825483691229248) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657395039200723052) (lf 105015306551346) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 149535729000456) (lf 3473761) (lf 7748461264554416341030) (lf 149535729000456)) (node (lf 4362543159) (lf 1080958476085461032) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 8855419050058031251528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 122608834773062) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 105558753935395) (lf 9003002001051137835064) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1080981565829988392) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 105012487749640) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 7231862342004387381256) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 100617059360903) (lf 900825483422728208) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 9150512897748741242926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579048063176) (lf 860288694903832612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211529) (lf 9002749779680795328532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 133603213631667) (lf 105558217064476) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1135012667535753280) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 105015709204536) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329107) (lf 3244397) (lf 9003056034351061729318) (lf 1946329107)) (node (lf 1531963) (lf 1008906378532012072) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 138546787287116) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955257345633878072) (lf 1062960569982378058) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319067) (lf 95660598853648) (lf 1062960569982206012) (lf 1319067)) (node (lf 1026930679425286276) (lf 8265006130714777223212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1044940126038065160) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 6789203534629336137736) (lf 2105567) (lf 2105567))) (node (node (lf 10920940896786378440740) (lf 1117002666804314128) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1495254456089550916) (lf 8855274924974350483510) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16846266603) (lf 90166329540644) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 8560090972305744085012) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 882786896731209748) (lf 155655)) (node (lf 33538124898341) (lf 1135043453861691408) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1116992771199762486) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 882796792805621798) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1400971) (lf 3539279) (lf 882795692824231972) (lf 1400971)) (node (lf 3825508373) (lf 117653516156956) (lf 3825508373) (lf 3825508373)) (node (lf 53332287332425) (lf 8855446067257749012544) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389599349) (lf 127558314950716) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805747849) (lf 3539321) (lf 9002920932959310135346) (lf 10805747849)) (node (lf 4362575901) (lf 1135012667535654952) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1135024762163740756) (lf 1843423) (lf 1843423)) (node (lf 8255266875) (lf 134148203995224) (lf 8255266875) (lf 8255266875))) (node (node (lf 1581217) (lf 123151745089552) (lf 1062957271447437380) (lf 1581217)) (node (lf 57729259987013) (lf 9150666019036560490540) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 882786897200971796) (lf 16040911015) (lf 16040911015)) (node (lf 8657969249) (lf 7305793433487435923464) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 9003001981259928535060) (lf 2483101701)) (node (lf 11745452199) (lf 900814488306286620) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 7600959380553625829434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194287) (lf 93464864423978) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3359067) (lf 1062939679261392932) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 1135024762163740700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 8265069196502723313736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 1044942872669577284) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 119859854393360) (lf 882806687940509752) (lf 6107389979)) (node (lf 1564847) (lf 138546787221544) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 9298167939321234718810) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 6567707497755597504520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 94569074278532) (lf 1116988373152940048) (lf 9003002015344788996178) (lf 94569074278532)) (node (lf 128106595147913) (lf 900815588086579246) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 1044957719029415956) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3219847) (lf 6272631656766815633428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7453250307880231714852) (lf 1006706695)) (node (lf 131954281660588) (lf 100061195714588) (lf 131954281660588) (lf 131954281660588)) (node (lf 51133264076821) (lf 8043681241621995257920) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974511) (lf 1044940128856637490) (lf 1974511) (lf 1974511))) (node (node (lf 5570453523) (lf 3162467) (lf 9002839861568947552294) (lf 5570453523)) (node (lf 66524816023607) (lf 864786790262095912) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 9150666034429723279432) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440295513) (lf 1062958370959122502) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 270363) (lf 1008911876090257472) (lf 891820483057057852) (lf 270363)) (node (lf 1663171) (lf 1080983764853276712) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 891817738707189768) (lf 7315726437) (lf 7315726437)) (node (lf 1056891) (lf 8560027915313891016712) (lf 1056891) (lf 1056891))) (node (node (lf 1035927981061849222) (lf 963875879145439248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212802) (lf 1008901980485746734) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465800) (lf 882795693293994020) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375377) (lf 8560036929110215540756) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 8117396144929766834212) (lf 13356032135)) (node (lf 1089971177395601554) (lf 981890277923356700) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151126) (lf 9150512907644345892928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1004423675531460664) (lf 16577896691) (lf 16577896691))) (node (node (lf 10000416900) (lf 3408241) (lf 828755793951522858) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 864793387331960872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 1008926169741606988) (lf 51132995575837) (lf 51132995575837)) (node (lf 141303956283625) (lf 115455096979538) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1826977) (lf 5100503056) (lf 127550328864828) (lf 1826977)) (node (lf 56630151028807) (lf 8265042159511796252716) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676901) (lf 1062972116733624328) (lf 15906676901) (lf 15906676901)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415))) (node (node (lf 32438747504683) (lf 119852807847952) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 8265006136212335362102) (lf 13893198023) (lf 13893198023)) (node (lf 16846250187) (lf 1004423674189283364) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 7231952420594004721684) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 9002893894868871446548) (lf 1138821)) (node (lf 1351139265865949220) (lf 102258474024988) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 50033483997203) (lf 9150666024534118629430) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104127590573) (lf 1004413778718703654) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 3277139) (lf 9002893903664964468772) (lf 11476885643)) (node (lf 7852236837) (lf 136347495530524) (lf 7852236837) (lf 7852236837)) (node (lf 103972048137830297584173128) (lf 9298239982621621616704) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 134155384815676) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 828750302433935496) (lf 3391869) (lf 9003074055346641010738) (lf 828750302433935496)) (node (lf 68723839311901) (lf 981894675969933352) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 1135026961187029076) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 1062972122370768988) (lf 16980599003) (lf 16980599003))) (node (node (lf 319523) (lf 864785690750451728) (lf 8707908145663846449220) (lf 319523)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 909808494965243924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050865) (lf 8707745983091911983112) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 16040452263) (lf 864786790262095900) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076883) (lf 981886979388637242) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 1004403883919212594) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3490139) (lf 9003001990056021557284) (lf 13892706443)) (node (lf 101717107859607) (lf 1135030259721961500) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1008916274136907848) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 1098986074036666436) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 5100822556) (lf 909828285704781880) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1117005965339246632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 666607517547266056) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 963870381587218448) (lf 1098999263142838360) (lf 30239724216359)) (node (lf 15638012041) (lf 8855337970971087274030) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205353373736) (lf 1098983322371915796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 801730897652367396) (lf 4764852231)) (node (lf 3959873587) (lf 102259682131996) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045637) (lf 9298059838636526469184) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 1099000916571226162) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 3309923) (lf 1044926379994873894) (lf 14161191059)) (node (lf 8120639529) (lf 95663149137960) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605909) (lf 1008919572671742028) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528305946681) (lf 945866978798223434) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221207) (lf 1135012667535654947) (lf 990899676335603772) (lf 221207)) (node (lf 97926681115943860034904130) (lf 1117015860944044072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 909801897895477256) (lf 7852630117) (lf 7852630117)) (node (lf 1007735) (lf 747672308961034248) (lf 1007735) (lf 1007735))) (node (node (lf 57727112241189) (lf 1116998268757737488) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 9298122879135705120814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 1004411579561197604) (lf 8255283307) (lf 8255283307)) (node (lf 3490065) (lf 9002776801278559600660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3293515) (lf 882795691481989156) (lf 22541129293829)) (node (lf 3825623077) (lf 1135012667535654940) (lf 3825623077) (lf 3825623077)) (node (lf 135804116164759) (lf 1008911876090396736) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 107758515421244) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237139) (lf 3506545) (lf 1044928579018129450) (lf 1237139)) (node (lf 1126004372998078634) (lf 1080966172666970152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218715) (lf 1117024657037197388) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284712) (lf 1044957723190165586) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1826971) (lf 123151744991248) (lf 1062977062656868412) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 94563637755948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1004392886789505044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2023615) (lf 8117396129536604045320) (lf 2023615) (lf 2023615))) (node (node (lf 102816082665643) (lf 123151745450000) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165199) (lf 900819986669961270) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 1062954526426628132) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 8707691946493453205524) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 945837291514511380) (lf 1138823)) (node (lf 15906218155) (lf 113254932480028) (lf 15906218155) (lf 15906218155)) (node (lf 102157552558725185994768402) (lf 864793388137316410) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211047) (lf 1004423674323501094) (lf 7584211047) (lf 7584211047))) (node (node (lf 1130628) (lf 3539285) (lf 8117477209723059650596) (lf 1130628)) (node (lf 11363716799950966112292) (lf 1117005965339246620) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12691900407449987481672) (lf 963880277192048712) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1135043461982863588) (lf 1004413780731969604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402568) (lf 3539325) (lf 945857082320977976) (lf 101165808402568)) (node (lf 68723570745373) (lf 1135017065582231592) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 1117024657037197396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368227) (lf 900815587817930768) (lf 9003056051943247773766) (lf 1368227)) (node (lf 57730333745161) (lf 8264979110216524578862) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 1004418175557320724) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249018081) (lf 945830694444744712) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 8117315080136474017828) (lf 13221568645)) (node (lf 131403384938639) (lf 963865983540641820) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 8855401027962940342330) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946281) (lf 882803389875388466) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927837190347636870) (lf 3318163) (lf 801731997163995174) (lf 927837190347636870)) (node (lf 9076653869361651925142) (lf 837764092583575592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8265105225299742343240) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521685) (lf 5100601379) (lf 1062950674377670712) (lf 51129505521685)) (node (lf 17248559289) (lf 131948912214056) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 1004393985495842824) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 6272631650169745866760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 56628540203047) (lf 864793387331960848) (lf 9003056064037875679324) (lf 56628540203047)) (node (lf 58829174317131) (lf 1008901980485681198) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803301) (lf 1004393987374891044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3482023) (lf 738671708655091732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8560090981101837107236) (lf 9597689991)) (node (lf 63225610002451) (lf 1080966172666970140) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762974726248130400632900) (lf 981890277923455040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1004411580903374904) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 3309929) (lf 8560235097389424853030) (lf 14161240211)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 119852807913548) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 990902975072010314) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778263) (lf 136347495530531) (lf 108857557303356) (lf 778263)) (node (lf 97926681115943859833552900) (lf 1135043453861691432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 74773166751752) (lf 7852564517) (lf 7852564517)) (node (lf 115457138689183988937637950) (lf 8707610875103090622472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338833158153) (lf 963880277192015888) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468997) (lf 9150666020136072118318) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 945860936114782244) (lf 8255266891) (lf 8255266891)) (node (lf 3227925) (lf 7453286327881157722132) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152083120300036) (lf 3457357) (lf 90165859549220) (lf 9740205152083120300036)) (node (lf 4094058517) (lf 963880277192015900) (lf 4094058517) (lf 4094058517)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 115455096930364) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 3309941) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 4362575931) (lf 105558217064488) (lf 4362575931) (lf 4362575931)) (node (lf 138553499295962) (lf 1008919572671791182) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410180968632) (lf 1099000918718709842) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8191210140627507527822) (lf 100059182333968) (lf 8560181070686570725444) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 1008900880974118956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1004396185324437524) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 882780298319200264) (lf 2105473) (lf 2105473))) (node (node (lf 129205167038635) (lf 981902372551442448) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174932169) (lf 9298059833138968330294) (lf 16174932169) (lf 16174932169)) (node (lf 68727060930661) (lf 1098968476817285156) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 909808493555843092) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 1062930883168141332) (lf 286725)) (node (lf 8633859947400709554314) (lf 1117012562409111568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16107815112) (lf 981884780365381686) (lf 16107815112) (lf 16107815112)) (node (lf 68726792233005) (lf 1004403883113906214) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033517067) (lf 3440975) (lf 7305793448880598712356) (lf 5033517067)) (node (lf 4094107685) (lf 1135017065582231580) (lf 4094107685) (lf 4094107685)) (node (lf 53332287348809) (lf 8855419045659984740416) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566579) (lf 122610311200828) (lf 8389566579) (lf 8389566579))) (node (node (lf 10134659209) (lf 3449251) (lf 1098976173398392882) (lf 10134659209)) (node (lf 8389107771) (lf 1008911876090232872) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 1008923970718318676) (lf 778331) (lf 778331)) (node (lf 8389615675) (lf 129749620613208) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 113254932480016) (lf 9002956971651933814852) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 9298140892434703007788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 105013293056020) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 1044909887320457224) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1044916484390453268) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 131948911853596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 9150449853951027707962) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194347) (lf 860285396771553322) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3178841) (lf 8560235096289913225252) (lf 1171471)) (node (lf 31339772796967) (lf 136347495596060) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 927851480038883400) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 3506559) (lf 1098979471933276216) (lf 6107144219)) (node (lf 1581247) (lf 123151745384488) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 9150666042126304673878) (lf 843877) (lf 843877)) (node (lf 68727329366109) (lf 1099008059235991647) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2751766533) (lf 981880382318559248) (lf 1044950569250914386) (lf 2751766533)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1004423673115541524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 9003056017858387312648) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 765702100633337892) (lf 13221666949)) (node (lf 16174817453) (lf 864791188308672540) (lf 16174817453) (lf 16174817453)) (node (lf 64327135158293) (lf 7600959383852160712768) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657395039200723048) (lf 97862910935090) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 3490145) (lf 828753596807315494) (lf 1204243)) (node (lf 3825655849) (lf 1116987273641295912) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 8855446071655795523656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 1004423676470984774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958042) (lf 105564055699520) (lf 8707908139066776682552) (lf 10478164998020239958042)) (node (lf 680003) (lf 1117010363385823272) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 882810539452432392) (lf 1990851) (lf 1990851)) (node (lf 1153060609606910172) (lf 7305649318299359805448) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 819750800901554310) (lf 105558217064464) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 9298086850338686091310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 1004403882979688484) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260681) (lf 6567788569145960087572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 7453313358275015016484) (lf 13355835527)) (node (lf 133603213598867) (lf 927847081589604380) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 927847081992372288) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332435) (lf 101161445818424) (lf 8255332435) (lf 8255332435))) (node (node (lf 5704425491) (lf 3309933) (lf 9003074048749571244070) (lf 5704425491)) (node (lf 33539064487979) (lf 1080963973643681832) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 981902372551442508) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775554793) (lf 1062972121162809418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319063) (lf 102258473926672) (lf 115454627168316) (lf 1319063)) (node (lf 125357547602052) (lf 9150449846254446313516) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241445) (lf 1044909887320743944) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 801715504489578504) (lf 2105535) (lf 2105535))) (node (node (lf 10920940896786378440712) (lf 1135017065582231568) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 7379562420672666271798) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 122606553071652) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 8707664924895688933396) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 8117450179329202356244) (lf 155659)) (node (lf 59926403964965) (lf 94560953106460) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 8855401025763917086774) (lf 50033618231379) (lf 50033618231379)) (node (lf 110016824868412175078228012) (lf 1004410480183771174) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1663115) (lf 3162451) (lf 8117450188125295378468) (lf 1663115)) (node (lf 7852204069) (lf 119852807847964) (lf 7852204069) (lf 7852204069)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306045013) (lf 129755190755388) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416458901) (lf 3187075) (lf 1098976173398622258) (lf 12416458901)) (node (lf 8389140541) (lf 109956263641128) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 1008926169741606996) (lf 1827035) (lf 1827035)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803))) (node (node (lf 1843361) (lf 131948911853584) (lf 1098986069003272260) (lf 1843361)) (node (lf 40136939708425) (lf 9298276000423524368428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1004410478975811604) (lf 16577781959) (lf 16577781959)) (node (lf 8657969217) (lf 7748515291257270468616) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 9003056024455457079316) (lf 4630585349)) (node (lf 11745452175) (lf 1116987273641295900) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 8265042167208377647162) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040943823) (lf 1004423674591936554) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3391835) (lf 1098968476817227812) (lf 5301739535)) (node (lf 101717107957927) (lf 1008926169741606940) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 9150512912042392404040) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986896951) (lf 1044957722250641476) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627475) (lf 105557411520540) (lf 8560172056890246201400) (lf 12550627475)) (node (lf 1581121) (lf 113255335444520) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 9150666047623862812768) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 666607515668217864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125355399856260) (lf 1135002771930857488) (lf 9003074072938827055186) (lf 125355399856260)) (node (lf 15638012101) (lf 7600959373956556062766) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 1062954525352886292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3252619) (lf 6567779561946705330196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 8560054952304818077732) (lf 1543577607)) (node (lf 16107700398) (lf 1080963973643681820) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610181) (lf 8265042170506912530496) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 1044957721042681906) (lf 16175177961) (lf 16175177961))) (node (node (lf 10134659219) (lf 3195235) (lf 882796790993616934) (lf 10134659219)) (node (lf 66524279136297) (lf 900815587817930792) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 9298239987019668127816) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926621122665) (lf 1062972120894373958) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270359) (lf 1080969471201927232) (lf 909834881834975292) (lf 270359)) (node (lf 1728707) (lf 1117012562409111592) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 891787499385962504) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 8707601867903835865096) (lf 1056887) (lf 1056887))) (node (node (lf 8486322024707295297670) (lf 981890277923356688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1080959575597416494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621449416) (lf 1004410480049553444) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408145) (lf 9002758786880050085908) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 8560118002699601379364) (lf 7305658333200028598407)) (node (lf 1089973376418857106) (lf 1008911876090232860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215052822) (lf 9298086860234290741312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846332147) (lf 1062950674377728056) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 3441009) (lf 7453313361573549899818) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 900822184887795752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 1135026961187029068) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283577) (lf 122609640079442) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269911) (lf 5637373968) (lf 134148203937852) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 8855337969871575646252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 1098953083654496264) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 7453313342881852227592) (lf 2056383) (lf 2056383))) (node (node (lf 90067113590792198824411146) (lf 113255335444496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 8855301946572114755638) (lf 16040714443) (lf 16040714443)) (node (lf 16846250155) (lf 1044940127917113380) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 7453313349478921994260) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 9002902902068126203924) (lf 1204357)) (node (lf 11611234469) (lf 105557411561500) (lf 11611234469) (lf 11611234469)) (node (lf 63227623530515) (lf 9298239977124063477814) (lf 63227623530515) (lf 63227623530515)) (node (lf 1080994218402152620) (lf 1004418176765280294) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624369291) (lf 3375445) (lf 891802892078989348) (lf 13624369291)) (node (lf 7852236821) (lf 138546787221532) (lf 7852236821) (lf 7852236821)) (node (lf 12691792317210438565960) (lf 9298276011418640646208) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104933028083) (lf 891820484734795844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970997764232) (lf 3416479) (lf 882806686598266936) (lf 87970997764232)) (node (lf 4094009373) (lf 1008916274136809512) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695256) (lf 1080987063388209236) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980598971) (lf 1098999263142862940) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 981879282806915088) (lf 9003056050843736145988) (lf 352291)) (node (lf 57730333745221) (lf 8855256906177794457646) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1004413777510744084) (lf 1908841) (lf 1908841)) (node (lf 17249050849) (lf 9002893888271801679880) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122437) (lf 3391803) (lf 747687702123823140) (lf 1122437)) (node (lf 16040452239) (lf 900815587817930780) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369477) (lf 1008908577555513402) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 105015306321970) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3178845) (lf 8707908128071660404772) (lf 11745222791)) (node (lf 135802102669479) (lf 1117024657037197340) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1080973869248577608) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 1098986069003329604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 123151745310748) (lf 945857082723811384) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 1135020364117164072) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 1004384089891045384) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 8559955857719852957704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239321546759) (lf 981884780365135888) (lf 1062977062656868440) (lf 30239321546759)) (node (lf 1044945627757707400) (lf 9298059828740921819182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 1099000914557960212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 7305649324896429572116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 7231925407792333471780) (lf 4764917767)) (node (lf 3691405331) (lf 102260219002908) (lf 3691405331) (lf 3691405331)) (node (lf 51132995510293) (lf 927847081589702720) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974505) (lf 882806688410271800) (lf 1974505) (lf 1974505))) (node (node (lf 12013723795) (lf 3342691) (lf 1098969576328626214) (lf 12013723795)) (node (lf 66524816023593) (lf 1008901980485435432) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 1117005965339246668) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621024345) (lf 1004418179181199434) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 221199) (lf 1008916274136809507) (lf 1044942872669356092) (lf 221199)) (node (lf 97926090784102505085681668) (lf 1135030259721961512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1004413776705437704) (lf 7315693637) (lf 7315693637)) (node (lf 1007727) (lf 747672310840082440) (lf 1007727) (lf 1007727))) (node (node (lf 31338833174537) (lf 1135012667535654928) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 8855446057362144362542) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 909832139095752740) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 6789203541226405904404) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133315338245) (lf 3342667) (lf 891802890870947876) (lf 40133315338245)) (node (lf 3825623061) (lf 109956263641116) (lf 3825623061) (lf 3825623061)) (node (lf 135804116066455) (lf 1080969471202066496) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 122608700391484) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237127) (lf 3539313) (lf 9003056036550084984874) (lf 1237127)) (node (lf 1126004372998078618) (lf 1116994970222805032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295962) (lf 1135039055815114828) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410315284664) (lf 1062964968028889170) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237135) (lf 131948911755280) (lf 1099005860212703292) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 1116987273641558060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 860278798225293332) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8560117987306438590472) (lf 1958111) (lf 1958111))) (node (node (lf 96218878664843) (lf 131948912214032) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714383) (lf 8265042165009354391606) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930667) (lf 1062939679261450276) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 8117513229723985657876) (lf 1204359)) (node (lf 1417381) (lf 5637472284) (lf 1417381) (lf 1417381)) (node (lf 102158438002440724053245970) (lf 7600923351756606799930) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211023) (lf 1062972118746890278) (lf 7584211023) (lf 7584211023))) (node (node (lf 11543855236) (lf 3359063) (lf 8560199067492894195748) (lf 11543855236)) (node (lf 11363716799950966112276) (lf 117653516222492) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1794139) (lf 981894675969966152) (lf 1794139) (lf 1794139)) (node (lf 138555110105330) (lf 945863680263340100) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 101165808386184) (lf 3359103) (lf 101160975827000) (lf 101165808386184)) (node (lf 532543) (lf 113254932774952) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 1135039055815114836) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846250171) (lf 1099005865245966440) (lf 16846250171) (lf 16846250171))) (node (node (lf 1400995) (lf 95662612267024) (lf 9003074066341757288518) (lf 1400995)) (node (lf 12101532535098123534344) (lf 7379562416274619760686) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 105013293285396) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018049) (lf 1044909887320686600) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8560036937906308562980) (lf 1220741)) (node (lf 8781505959233624260750) (lf 1008901980485435420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 9298167921729048674362) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926084186217) (lf 891817741525762098) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 149534722342920) (lf 3375457) (lf 9002812839971183280166) (lf 149534722342920)) (node (lf 9076653869361651826838) (lf 864785690750451752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 8855401035659521736776) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 945864779774967878) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 900825483422752832) (lf 1098979471933505592) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 136347495596072) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 860280996443275272) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 6567779555349635563528) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88858040197222780681601030) (lf 102260219002896) (lf 9003074085033454960744) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918146) (lf 1080959575597350958) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789388489) (lf 860280998322323492) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 8117306064141126238228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 63225878437907) (lf 1116994970222805020) (lf 63225878437907) (lf 63225878437907)) (node (lf 102762974726248130400632852) (lf 1008911876090331200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255348851) (lf 1004413779926663224) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161436819) (lf 3342697) (lf 1044926379995103270) (lf 14161436819)) (node (lf 16711622839) (lf 900819985864507432) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 123151745450060) (lf 53332555767885) (lf 53332555767885)) (node (lf 113643749955258445950812216) (lf 1004423676739420234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 516111) (lf 123151745450019) (lf 1044943972181000252) (lf 516111)) (node (lf 125357748953282) (lf 783720898799976492) (lf 125357748953282) (lf 125357748953282)) (node (lf 6778560549) (lf 990896930509520904) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 9002758780282980319240) (lf 2105595) (lf 2105595))) (node (node (lf 57728185999397) (lf 981894675969933328) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495245658989871172) (lf 9298239972726016966702) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 8255266859) (lf 945846088077295652) (lf 8255266859) (lf 8255266859)) (node (lf 3293461) (lf 7748434233061047418900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13490004103) (lf 3490125) (lf 990882084149493796) (lf 13490004103)) (node (lf 7852236851) (lf 981894675969933340) (lf 7852236851) (lf 7852236851)) (node (lf 1108007568553853078) (lf 8855401031261475225664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 12818513980) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 3252619) (lf 882803388063383602) (lf 14429642899)) (node (lf 35738222026781) (lf 927847081589604392) (lf 35738222026781) (lf 35738222026781)) (node (lf 16913244378) (lf 9150666037728258162766) (lf 16913244378) (lf 16913244378)) (node (lf 2056315) (lf 120952655151192) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 102258474024976) (lf 909834882774548548) (lf 1318945)) (node (lf 8486466157489772093634) (lf 1116987273641623596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 860285395295158292) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 891787497708158984) (lf 8658067577) (lf 8658067577))) (node (node (lf 129204227498123) (lf 1117010363385823248) (lf 129204227498123) (lf 129204227498123)) (node (lf 16175079631) (lf 100061195894838) (lf 16175079631) (lf 16175079631)) (node (lf 62129722662989) (lf 1099000915631702052) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162407) (lf 945837291111677972) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p31811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c0be45478ab600cc22d835c86cf151c29d836690bb1b14082847c9043248445f48018dce1bb43bd47498e2a130a1d2c08d013501de1a6807682bf162415a80690399033e087810902f901de2f8809907a100a6046822d040d002606880cf02f9001e01480af00ea01dc0af8007074a20041a491e306ce00a401688210a9615ac2b790bb215a1b443a4800921352086110882123f642da410c5650ad642da400c3a5005e00b401492128fff16c43a5c8750ffd00262be91e51041001e0af80ad00ee01d405780a7005a00ac01483a5000e48341a4920b0012082c10c921680131534016802b0052027c046808f1f5a3ee43a58fb70afa208442d885d0f521eb446c880d10de16bc825860500111d2e1a492028e930e8c50c46cb8a2618dc1fc446186920d821f0c0212385001e0038349074a00a40528367041600b42b286cb07c106fe3a4875f0e95001e8f1820b005a00bc1d28461209620343d688012122195c6e78029037e001c81c819d0b1217241d4809d003a023c0e591d11439001e32b802f005a001a0dfc02d005e41d48488dcf005247dc13f81bf2072200c50c8a11143a0ea48e8c23507f1200e047809c837f00bc0168461041606fa003c0070002200c0e090870aee48222edc1a123a1002600480030bb5200e0048007000216040e083731006218e45e8862a4034804405521f8eba191c48f921d924223aa90dc90f10d9483e3d4885aa0a3216c43ac90f11b1057e05680af02ae0544017802d005600a4004800700060e940af80a5013a082c046808f20a2483c2f081f110221ed443a83c3078e136c0a183e524331fa443ec8f310f9483e11090a0a0a3088482850ad844242b20afc02d074a00a404e808d014a082c0af920f069202b403b80af0056482c90bcfad209620343d6885d1042480c7db504d8bb2175c8265215921e202a909d09324230884052520f874a4836017802d00563ed4905c029240f027401080eca3eb15ac1b351e590c616c43da88dca097001c00190498bb207c2419c0fb02f91ee63dc8832912b1ec444a482180120004407c57d06e51ef63d688da8f7716c4297869482bf02b4057802d00520e948f1815f0f7647e41f047bb841600a436591fb240d1b2e1a4802f005a00a40048007000a000c29d85650ad642dc8fa85d903e2027440788110042023c3d787b5213e224c43a83c7093e0d8421883a3214e42ac84c86610872119c20f415f815e01dc056815f23c6082c1d2802f005a00ac0148009000e000c00090391f6a424423085890cae088484985d903e220343d6885d0d9617241d49087211a0dc423391e121151b2e016802f014e02bc056815f23c60e94230820b000e000c11090930bb207c440887b510ea202c3d488e1207242442c4819d20ea372c6e780290012152c8fb87290c1e027400e808b011e073484483c707b6127c84784f901f2148c0be45df8f622082294c7ad10b9057e056807700ea02bc017802d00520024003800102be14a42bf81c110061ed44318373074a02942308349013a0234901904a8bb7175c1e14529805e00b401483a5014a0f848fc8461843241221f0c219209d0a9e43888ff112507be1a4836482bf02b403b807502c2057c0ab8151005e00ac003800300024794153857f03821ffc40087a90f5a22dc46c880d112207c40f785290a6217642ed85df0bc216bc2d887870c8a23ac47688f10f7e1eec3de88ad123e1f9443c8899118a1d740a0814307c21aac36686cb06121182153d1e5015a01d401482a7074a478c0df920723f600bc01680070006000432b8221212617640f8880d0f5a20040e085770b02421c904c3a90b91481e017802d00524244902c34906cd06fe017802d0056001c00180010a7614fc90285650ac2415c7da909301a617640f8880d0f5a20040df82a504d9481629e802f005a00a400380030002424411090b70bb207c440687ad100207042c0909924070e8c1b05201921e23828ffc7810c8d47f64888800854f47940568075005e00b401480070006000415381c110021eb440681ef05ce0e94840907523f315948fd43a5843e478a153c02f005a00a40038003000214b42bb858103e220343d68801037e0a9c8f1821f074a09fc8fa91f723f247ee1a483af06c547e68319087212a0ea432b86f10b9947de2b18565212947d684890b923cf0d242b78366874b420483a856520ee0e94256c6570b9111868f3851f08c212b427951f3833606b28f8c0d301d947be3da8874a3db1e1c36f51eb921e1ffa0d8c19b036147a62bf85b0a3cf05840ab8009000a108c20f84d70955479610591e3805202928f0c0d501d9477e06291dd918a1f4e47987d2820303fc081802681fb040407e8026a3b703dc07a8026a3b302b406151d780da073219bc31f066d475646291d38f7a1f4c06046a581a609b234fc6a50a761a7a574d1d305a60b141688ae8a3a7474c5f882c71615474e16482d515b94746069867304d9473e8a2829520d947361c6839b072e3e620d5c1930355472e0ce854304ca073a8e4d1cb239247348428275220d07ee3b3875f03f60be28e5d1cb051609cc143905ea39b09e41479054a39347248e5d1cb04fe0a5482951cba0e609ec87e51c9a0c243e41419126a38f0194034817ca38b010c1b351c3807e03b280fc4370892407a8e0c18b0669) (ReplayFast.packedGroup 6 0x49560748144a4a7123c28d5251864e1e940c8833ea49f1e643a3524d8312492e05691d4a493188419280ad0451491e3229245922a245c47652438f0a0cd2920c5050f1a147291fc0a50f261dea91ec34b0a2614441c3523b8dd61bcc3bd5239810e07c291bc19b008a06ba2aac55503ba075c81c4555a186074c831411f823e15742ac9198823f424c2aa90948237046c0b3811ea46b037c21942ab86460aaa918c53f10a11ec618f87b0a44b00bc1ac5221855e33e290bc21b0f75484604783cea4132104901c921102d4796282851d0286478e46091d7922e1f928e8c18d227f03ec08e47af8d5a1eba878c78d0a0a187c1f590ad8c8e412690e8882814b1c4c38885488143028400a80a4839706740e54e65811e0f4267cc19d23ad2576193833e927b158c37885c691f7055c06048e5824e12aa470c6210c8d236e31081b50455231e04783d290db14140c587b10a3a216e42488219192231a3e2c5670f7f087c3ddc04103611ed619182cb0f63062c19c47af864606d4310822b02b60ab23d6c0f9031a0b6c08e47a98e1e04b4176477d86521c7c37cc6270ef50d8e02383628cbf19f406f826c8cbb14d4470860e8af7160402c83748a8f1fdc29fc9110f8914f61da80828573447c15c913b0ac644fc2b3829520d514ce029807a85730ae483587b5240644fa1b0c84f11b20d6c34885b085730d847b98573225a0e6c29e8533226a0d142a5856d227a0f641ac88530f5e239442787a9119a175c2cb87b50d9e44fc29f853b0a6e39947348e631cce151c0ed90c70af6478c30485a70c7a25746528cf9246e0edc32e865f0cc648d403691d721f61be40e582b904de08d437ec7170ef51be63be87990f2e318c678875d0316147c410891e8d9f1bf43b086f88af70d847b985470ae644b41cd853d0a6644d41a2854b0ada44f41ec835910a61ebc47285d70f6a44fc2cd91e30c11151e1b08f730ae644b41cd853d0a6644d41a2854b0ada44f41ec835910a61ebc47288510f5a236c2eb87b5227e398c733857b0d9e1ec42cc85468f630d842b98f730a7a14cc89a856d227a44b41ec839b0f6a44fc1a2854b06b221443d688db127a213c3d488cd246e16c43418b208a8f152c1b08f730a7a14cc89a83450ae644b41cd856d227a0f642a3835910aa1ec447d88510f5a236c3da913f0a7e1eec22d886d1fe51b3e2b6913d0f6a478c89f457b8a9616bc2da86090af615e436787270e4a1d7448f87bf117e145c5948b0f08022c9a29ec02f005a47948964533811e14f429c8533068644c41f683d08a67023c1b08f730a9614f429c8533225a15cc2b5906b227a07841e8885b209206aa42dc7f50f52216c90b83ed072a44c2825c04b00f521b602281ac8a8f082c10b922b0bb243c2299c7b5227e023c1b08f73073614cc42787a910b614f429c92208a67152c29e853906b61154221920907a50db60f081aa86c347441b6836122590db68e8836d0a8d14c6907884e86db1ed489f836d07b244f42b6920320d50db68e887b5227e42b433091370a6614c404280210a9614f429d836d2096213c3d4886d078a127c21850ada15a44f48e88015242142b68e887b5227e152c918906b0ae644b4912836d2096213c3d490ad0a8d412e045904aa15b175c8e8923120d615cc89692250682021400e854b10da23341e183e7247244c42be8535032e42b291cc53d0a6e0eac1c152318bea47443da8597034615d41b0c3b106c12386470890f119947463da913f23a248b4918906aa46f0d142eb8534a46b1984331913701be43ea919c5d70c1948c629f853d05320a0c7f990fb0072034c013522f806e027a916c21f0076026a915c3592453183c913c853242723fc472520b8c76092a8f2c57320d54746009809c8f6b15a489e87b524161ed42b8906b0ade44b401a854b0a7e14dc7328e6923a206ac0ea81e1218e3dcc03081cb0466484c7f98293223d202e8f2880aa42714fc29e8039242547462b8906b0ad244f4824c213223d1ed62b8906b0ade44b401a83410ad244f42a592250f6a0d641b6c38906d91ed62b8906b0ad244f48e88085003a15bc89680350326152c29f8537109e215c3d487b510161fec0d581d5218e072c1168225209243c2912c3d90a8d482e9058ff3244700fc04e522187a2485e1f383ed226215f40298372a427009c0868008a4171fec3da88570ae241ac2b7912d006a0d042b1913b0a96482c89a83d906b20e6c7b9920d806e0272905c56f225a14f429c920d24160f4a906c57120d615bc89680350682158c89d854b0a7a14dc1ad8389071a0e6c8988f7307da018c1c1520b888a115c904d139095e44da901c295223d3ede362810505790db61b68547811e44d21b6cfb70682152c29b8085004a00742a3884f10a61ea43d7886d119a2394901913b0ace15842b1906b227a44fc0c991d10bae183c1e1868707ce14d41c1836d2261480e00e80150736020c7b94fb79cca39a4019802f1fe63dcc0458fb68a8f0d042a58537010a009400e8547227e15a42b18571227a44ec83585d7071a4744898838307ce0f0c43687a90fea23848fdc1ab0b5218322a3c3410a8e0f847f951f790da4796487884ea3c71ca488f51d1841e42b604690f086c3009400a8360a137007400a8082a0970d042a38ff31cca39a41ac802f1ee63ede0448875821a)) (q (ReplayFast.packedGroup 6 0x141c472480f8686203a3dac7910f6922f601b853c8053067c0144339863e0ce2114c325045107ce0cb81f283e3065c0f843c7868a0f1a45ac18723b11476282851c86df0d0c1b7437586860dd2156c3230559070e0ca81c2838306540e0422b864a08aa113c325044d0f0e1a283c285530c8c15442eb86420baa130c19904c1213618f91c0866b0c7c19a4333863e0cca198c31f06610d661a0835886ab0d041aa435d86820d7220fc347083d0dc61a1837086e70d0c1b9437786860dda20dc3470835108e1a38422883b0d1c20e44ab8a0e12aa1f4c50b07d1129628384a490972134425483d909a20f2418c84d1061207e426881e8faf21343eb41639192058a3f5c8c90fd521fe464887e91172324445483f919222d23eac8c90fa9004641f80108ffb20fc3fe47cb907e1f2a3d9c8bd0f65016e479805a91e323cc478488991e62222435c8f310d5206e479881a9137241c44d4825920e2092451c907114521a6483886891d3245c48a48af922e22ba44cc917113121e648b8878906f245c41b48d1924223423dbc9210f6d22b649088ac913f248444f48839242220a41ac9211069209e4908826917723a445d48ab91d222aa45cc8ff117121c647f88709153244445447f3921e1fca3d3c90f0f4d223e487888e8ebb24a43ae48d792461d7246ac9270eb9234e492875c91a3247c3ae466b91f219aa29ac8d30a69233e4688534919b233c29a47f3919a14d23f8c8d70a691fbe46a853482c71fcc0b147c18fe2058a3dbc7ef02c5016e3e0805a80231edc00847b38f6600423d5c7ab00211e9e3d380108fcb0614282851d1182245c3f28125028a24543838733117e248441a828505d94b0e023920485d30c8417442ed86420bb2177c32105dd12a628384a888d31424234446d8a1211b2238c50908e111ae284846a88df142423743eb8a160faa1e0c34507810f161a283c4877f0d141df4421868e108228dc5050a35145e28285168a33141428c501f88a2407a8fac34923e94af60c592c2a52b0ca495e436586920d923a4c50f0e910cfe193833ea527143494a528f833a4a3a8e2c3492389499e2889266a5070ca49415221869e4a4a0d6c5932441066e0cd81aca5af062492047b18f221ec292fc5e124bd48461a69210a46b19f491a48c7869a231a3d4c3210f5139961a68e648af70d0c2bd436780860d9a1b1c34906c54b5602291f2847f0cb411f41af833606ba1fcc51307f1080e0cf8202840f067c1034205833e0812962c34d23890d7e1a4835e87ab0d341ea43cf869a0f3a1e6c34d07991a960d086a4857f0cac15f42c186560b02215c34f08550bee19482fa85eb0ca417a42f386520bca0e6c19d039907260ce81c8839f06740e74269834209a2136c1a104d910ce1a78432885b0d3c21641c7833a071a1c2c34b070911fe288847e88fb144423e42bb86560aea15ec32b057909c60d0827084d70684135426f834209ba104c19f04110e1e1a5838687070d2c1c1437f86960dfa1c0c34b07010f461a683d087a70d341e94431869e10c223cc51108f111ee288847a8a4b143429244c78a1e131a261c50f0985130628784c0898b143c26240b7869602da2b6c2df2589088e2b68222a51b0d3c94652d38ae248da92cc19b24b12176288885c8cbf068432f4fb786563eda8fcc04323f1057e0ce815ea5a3011c8f352cf99f207342c483b6a59b00cc1ad52cb8a861a72403c907100d229646488a49057241c41548fd90ae23f2964c18f02394b1e030806d076d08f63bd823d02f902de0368593070d02ce05b80b3004d0d6e1a0835aa58b0cac35d80f905794b0e28287910a3507ee09981faa03b407421c8453089e402a80ed01d088e110c806501da03a116c8c0442f869e10ba953c0fb254d4b062b085ca8fdb21343f6529d83164a7295fc12d0e1e103c25452bd8e2e0bd2852d0a521163ed4220908ea577123c2428c7c8a3f141428f52b9891e12145a14365807a0d9295bc5890b954ad631486270a914ace4618905920e2412958c505030a138c28d52af8b12171a956d015231e10ec8c352ab8ec21da43a0442f8cfa10ba954c7950c261d0a953c5110d820dec23f52a59b6e3bf42228eb8a54740248b4844522b54a860c78118885f037c217529f876e0fb41c3529d8a0a1e4428d885b066d129e093840f094d088e020822303614a6e01f929984320e9294bc50d031e1e5c29242f786520bda94ac18f0a49204e41f8812a52703542185291a5164a3e03081cca51b143c288842aa51716442c6877aa51307d417a5287887611147c85285869e035421752838e2e0bda852d0a51f7610f47df50a588ae111485246f98f2a1be219fc799067d4a061a7842ea4ff15f402985b100f649f646e87c9917a1f2293dc0f9057d49e60ce858903914876193818d067d205e90e8816a4ef02b411542f986520be293ac3290e2e0be2939c77f0d1a1cca938c5510b6149be31a86310a9149b6233849886af0d041ab519b876e0fcc1c3517ba336462c1ca917aa3370e6c1c7919aa4d70e6c2a8835aa4d31da43af86faa4cf03ec23e5265865219bc33982faa4c705940b78116a4c30ca4337867305e9497e0cb808703e549762ab835c90af22f442b525b82ca05bc08e52598ae601240d747df917a1f7a0d6c0410359495e42c87e1907e1f8267cc59319f1) (ReplayFast.packedGroup 6 0x50ae2b2835ea8430ca419580df0cfa09c2a0dc57103613886339826a9c0b19c439f86a29c030e542be805306e90d962b783649b73161c1c24d779aee506c7004d779b7250847108e05285635daa1ac53b002e06baa15d41b050a3802702ce2106520cac19393cb008a38040d782790ace3814704ce0905c50ece1d9942aa86715bca18c03d240950be1968327049150b62b292c2a85715941b25429865a0c9ca13c657049d50963389220a84705e40b581169c131d9c3ba86f49b7336e413d8e08a84305e40b592d30ae206bc01d8116a83f00eca0ec571035d506e194832b04d609a49e5853b0ce6005c6bb81af1c420a646dc541986560cb4a0bc061038d50563108644a8271e3c99c5353a6a606aa33bc67b0ced5046356825505920aa239ac7070e69503e0c08146a81b15bc1af540b831e03ec292876108fd5026355848b0db5501e44a8534a80b03ec08b5403872e49c2a00c051005e01ec9188356898704dc39084c2a5b71e0c96d53ff8f3a1bda9fed30d06714fee092870705d94fe636182c0a7ef1e449f953f583124e4a9f9c1890a3d4fc635980f305594cce278933291af20dc46b53ef89d22d029f6c55f06b54cce1849332a7d7187c32251e3830a049c26891e30a354fa69f491470daa46fa9f4c6d10db2452a9f3c5a516a54f962d28b5ca5e3169c97853e38d561b7a9f0c0dd01b205f29efc3b127514f761da85cc91fb139427384df15511a5647e8694a78703cc9e153dba7964722874c25521d14ece9d98358a617062c9855387830e49243c7920310820ce29b1c12709ae495291cc4f10c021e040c2936324724c9a9b4c1810f024da22e7c8d1270d17362e685370b9d23ee0c087d50fd623ea9ecc18123aa4d8a9ebc1f505f11f063e080c0a7ab01440e153d3830a4d8a9e8d3d1156613c467853d189d2139454a4889911223129e7c2550f514f3612a82eca797034c13453c9820a11fa9e3c0fb08fd4b6e28d92db0e654f1615588310eb94c9e3c19326a7871acc15553c18f0206049dfc60324f54d6e9ad8886a77b4bac06153bb923a051a9dcc7eb10754cce09287072666051a91cc8c50eae48e23f2c4e90fc94ede07d926aa6df094c15e481187d60fa42be936f07891ece3d98810a76b1d5c39a53b38b624ec63de8850a75f010c8fa53ad8072017c01353aba2de400422d9152a75300f423053a78b1e0e129d2c5390a8a1a823ddc5710f7547ce8f987bb002a14e410353a39146230a9d0c1eb05f14e7e2b186a0a73b23c4321524ba49614729cdc8af11814e6616d9250a72f0cdc9cac1470fd621229c9c0af01814e463a3856f0e221a820e2c1c504c6009a9c7c1f524e94e363389284a71716a403c864311ea1f5406247c18fa61f029c4c8af11094da63009368a70f23ac32253858b5201e4973538386d20faa9c0c7610ed21d1a9bfc7970e2e1d1a9bec88307d14dee35e877aa6f30eec31283e88cef19dc3bd53778c4a08a29bac5b126e71ef43fb53719092208428f536fa3de1fba9b6c71509ea1d1a9b5c24101414da6056862124f54c7609282ff028d21a618a931c873f21a41cf5367815a03029b2c65f098d4d8e27487830a394d8646288f10fa622fc90180ad0c42238448781db01854d0e18a934290671444419535f8f0a0cdc39a935d91d2210a99cc18726710bbe0f682eea6b7228c237535983164b3a9abc04308c14cd63c79334a6ab055c99c53258a224c929a9c7fd10b14d468ee851ea69f480c3e6534d82ee04529a5c70f077612aa9a4c1f90be54d1e05883eaa68b49dc0605343830613a496753078e42131a8e9c18525ae4c1c462815723a54d0635980f308dd4cfe07c82bca603187c980533d815e0fac1ca8646a67702b499cc337261a030299bc621266b4c4c47b8644a6671cd448ec7ed12394cc60a3932fa5c60302996c16902ee045a995c589265301840e55327a5ba1472992c6c50ef54c8e2c481caa64315ac1af531fa61a0cda98ec785066d4c6e30f83e8a63301e406153178b260e1298ac70509554c1e0c293068c9304dc39084c48c8719243a88642a627060c988c78f066d4c3e39a87570c894c363ea8848a6171e4419b5309807606ba983d2d723c7478c0a3530590422072967c791259d4c0e07c82e2a60302bc1f452ff91e2191a051c08f01454bf60a391e30a394bee1b583ea91ef212c47b52f980764a7a97bc05f01054bd6093870525e7103c25452f18c3e191a977c51d25db208447a52eb91061f32974c62504554b9e06192e5a4ee191a971c7d30fd14b8644a8854a5bf05dc08e52dd8e6a4b6e47488c0a5b34b5c8ee80c2a59f0cdc95fc84910421472956c045253f159c0d751dfa3be147202fc05d00be05f2948c7b30fdd23ee47d8146a513038c08a527fa3be4b5a46ac16311a949ee060864524ef1f5c47b526b86f211fa92ec7051191494e05780c2a4871e0c274851aa47323c4322522b81be19f413752258026479600f80ec86c3156c1b0423d865a08f204dc03f01350d361a6929ea3830d049154929833a4b3a493c32b24f524961ca927e924706749484921830a47923d7c2cf0f5d247e80e92ac894f141c25349178f12494a436c31f10d9245628392be922300bc93546f98e261be2487c32524ed241e196928891ff0c7c92148f986824972479c341244923962f092389193))) (q (q (ReplayFast.packedGroup 6 0x143428784f6a8eb0e8c0f754738a724812a38c5110a1e4dca9bbc6730d45348e058937699f71434288850f19f651a478894711a46134c67454719e22144428784df0996339aa34c50f0a1a13e267dd4690a1e1444682851319f60eec66d546f830a511428e5257a4ae03aaa36c49728d722a44285469a8c23b8aa33c17b02da045aa30c50f0a264842a2fc50d0a261022a29d3d51de9513e3c7861f030e513697f8338a8931e3496b9445a5da191aa14c78f06654bfe97f8846a6bb4d743995421a8a601f29cbc5110a1e4e5a9eac67125194e5e06a842ca6e70d3c91a53558a1e144c2f383cca62f018c1c0527989e206043c0831526aa4e5a8fdcaa9099e2a828e5c721026e0be2792c06d262d3c7e3cd86fa8dfb1e5437e4efba76216ba774c2af239609b275ac05903813aae2c48e28906f20dc1764e8f8b0e0e0a73cc5430399185e32986169ca3179c1e84e4d8a82072a71fc5f107a538de9b981aa9c6315f41ca805306e538a615781cc9c4f1c5c3a14e098afe4f52702c57d072a16c26fdc2af04d937d627f91b09bdf03ec23d4de98a7214dc1f68383003a0f420dcc78b066a370436f41b7832a06dc0dc92909b0f060c9cb4d7f9ae2031c6bf8e370502361a2b4c73f0ad21a8a6bfcd71018e0a4c13d8d7e9baf15a47024dc1909624326b8c0c71b82375c6b8827d1b91375e0638dcb1b92370419583271bc6375c6f4825505fa2faa6f4cdcb1bc6375c6e48329064e30846eec30d14ad375e01f843723c237726e8c78b067137166bb84309b170fb404784af079d09e629c8278818f031c6bd8d8a9b7f0c246104d8b86520cac9e5826b0ce6362a6d7c3a90b89362e6fd8d71052e37226bdc32d064e097610f8248818f094c063855f0aba0972063cd69018e362ca1482991af63c7a6d4c5d90c19366600e809e8b97150c29d85ca9b1750a46d44d7b86520cac7104d6986520cac9e543618cae102a126c60124f5031e194832b279635a4a1080c71b32093421b8d9e849b0ca4195824d1c4236d2126d4211b3200d41a081b10afe07540ca832906560cb4330826904d600842a282091af6362c1ad836110a21fcc3de85d90b5e09346d74d8b872e367a6bbc01700420272063cd69006a06c42bf81d528420ca4195832d053209a413580c70042196c2a28673041238c477d84451aee06ac10794451e4935de1a081b1032a1fd444787f3084217642f0849f1e4a51247744d6984a60ca41958d5fa796097414c8d8a849b18ec1968327049935661968327049d354e1ca85329a9b15f42d742038ce24a020d8cd7724f235dc0d8820290c7218c3f741b1843e06c26a3c02f28c1202e405835883630cac196945f06560cb40e380130361080ea2782031a7f34fc2a985511b9534fe755855f1bdd080e6bb944f288a080a69cc2cb181909e62a2869c84b70cac1938e088407080c5f1825b04f237bc1418e4c84f32f8c33f832b064e34e46e082791c12371269ccbe3289a0cac19682831a7238fa12dcdcb050638ea101c32906560cb4101825b1a7e351c00f82710a8607226a3c32b065a071a69fd44d06560cb471d8e3f1b8234e672881c71a72150401a8329065a007403082091a82389c0f08547041e06aa69cc32b065a07225f1c32906560cb4467c26b04d2150c12fc01f039d0976194832b1d6a388471d425b86520cac78f8e211c99080e1018def04f63a22101c25d04be080ca0c8d468407080ca0c8d688407080c5f1946b04b6176469c425b84062f8c467866904b52f8ea0c8d5284b700d4a26832b065a071c0e4941904b600742a08d4d1ab2483c1e9838d109e12bc1ac83dd1abd233e101834117c60664466852904b75134195832d038e0724a0c804b003a15046a68d5307a20e341f3880e840700d41a08be303320ee41ec85d70406096c3f787f1119e215c3fe921323f60d625f1d44d06560cb42bb857d039e01846a642038ede0ca43bc832b065a082c69f85410be6073c00e820284b70ca4195825b04b22f8a69fc329065a082c10782051a73506469f425f84ba506469c425d83325134194832b065a38a40f081c70392372c6e88df5009600742a085430aee0d04017839b041236fc2ec825d1bae0f441f3880f241e14a442788cd11e619a46f48ddc84bb17641a0819906520cac1ec808706b2213c3f987a704be09745f14e29a89a38a46e8827b1cf138a67148dcb1bea519c7478dd6a8cf00bc1ca805307b25182747c02f0afa0e540298343033251ac6df85d91d1e1fbc32d86691bba37a4a30d46706b137a6195832d07ba37a4257808f08620f4c00f8541039d3a3e017839500a651822a3c02f0a8d38a601694691d1e151c0d5827b041e38a22a3c39500a6151a747c27b1d1d51ae194832d0be202641045469811a0ca419682190405519e42c94658f9601eaa31c547035551863e4807aa89f35dc195832d289e517e29b81c8a8bb4dcc2d7545b8bb21fcaa2cc5e10785515e2a083d0a89f513c6bb5455883e225443045478a8e01eaa29c5470355514633487f2a89f0cac19692050026071aa26c32b065a164c03681cea4f30cac1969278a897170c37a54498bce231aa23c01d0139511619683270ca60936110824ca887158c25654418cae100aa1fc57d06dd50f625788c6a877018c1c24c3b85fe0c5461d54398ade4712a1bc6710d35) (ReplayFast.packedGroup 6 0x14446c280b725a2393c21f84431d8e108474c4d858b2e140c9cb8d751b0a393c21c8e8c9b0b165c28193971aea143428794391c1e10f427c8e1c9af30abc1714cfb91ae2e2e071946691af363c73d8d8f1716150467d8dd51a663af401b85531c260184041838907623a642d680351d9e084c1ec835910b21ff40d582931b0913de13d82871af213dc46b4d8f8756199a6c2c5970a06077c08888d699f72e2c29b9308971733ec5c58d791b0a235c6c78dd51462507c1488e4e9b1f2e2c6bc8d8511ae33ec6c74d51806e4a625c5ccfb1c2601840bd877304a62e2c15e81cc971733ec5c58d511baa507c1428e4e9b1301846c0c037010535461408b8b8b2e3602466c5770afe15f45c58d3d19f6354451888cd1b1239046bc4d898aee15fc2be8b8b1a7a33ec6a88d851b2e235a6c2ccfb1b1135462bf857d171634f42bb8e131aa22334984941f0a76393c148828511ae368c6bc4d5185020a346bc8d8511ad2e2e0bd816d00e22e2c0f08db311992e2e2be857f1aa235e47038b8b04fa382a5c5c57f0afa381c7098d511af228c4466827b1715381e2bf857d1aa235e42888513016e381c4668e4184f639ea703c0711b6f05ec0b68db39b6628c26a8c07102f605b408e807102f605b46a88db381c6045a6d1ce131b270abc136801f1c5135462be857f0a4e165c51885030b5a23346c9802d1b46393c2ed82af1c2635443fd81ab04262e2a6a8c5770f9235426d1ca31119a15fc2be8d9d852a34da6bcc5110a2635e26cbc57d146223346c7c2871cf536267098d8580c238a26c0c1110a05182642992130c1135f69cb85029af3390405b8e029aeb14442898e17016e3b026a8c5110a260dfc91e8389209534f628885131aa202dc69e4d379cf62e2e2888513016e382a46bc5110a26397405b8e068f8747ac3e148cd8a22144c9a846678a22144c98b46658f962192281c5031b6616b628685130ca61022281c665001e140c5c58d8f1e0a368a281ca311aea064c46b85031b6e36740078f110aa60d1446687bd001e28c46ba85531e2214342898da308121b4431d85ac8a07003c2818b8b0cce15bc6c7450391ae003c5188d750aa6140c29b85390ade363c01a8d331b2e0f641ac884f10b248543fe8d371afa36242a98219035607540148d789a6f154c0c9820f11ca06ac1b6822503aa34dc9948d789a67143c28983cc91af175c2ec8d9728f635f2333c38917160d7c6c74503a8ee28c46ba800f0a0647146c745038a061996a308d968a0700d41a3855303263c44699850307b20d64427885910a6485490d87f30ffa484c33386650cd236047578d851afa021c107925f11ca0f0c1e2860d23820c1c09682ed0c4a18fc46b4d858aa602349b98d8503554dce105809e9d5f00dc69b836d1b13084c6c44d8583be07540f08d851af23abc69b4d9d8a22143c33086631b3a4dcc6c04a31a8d228c2a40c50d0a261012a3fc391071a3a92a2dc4670872342a93fc18924fd2e1e0cb854d28b528c65c38a30a5ab09b417d4b87843e4b52518cda7044636cca0e8db70e4e1db43b287410082087c6d38db31b1228c410883a51af928c6286850f170e28c2a0ec041283951de9ea8d9ca8eb4ec49385401872e500c9d883589e3b1a4468f4d938a22144c2bf857d28012e2e78e838d1b252e1e5c584d1170d345668a8850a8cb0e6c47941c18afe01440ed81c086db154c1b654538aa606aaa00cecf016e387a9a8c57f0afa36f66de80b71ba947d60c587910672216c95e4f238ae60124a3a44198f4e10643f94f1d8a22144c1c4839b0702018c69b4f118a22144c2bf857d1af202dc6c94f05873a0e4469b83a71b253bd60ed94009dc702bc0c48ed3a6a2030a762ce0f016e3a62757c061055e08b40e34e8d8a22144c70d80b71d89393e28885131c4a02dc7694df38096144428980b7070238741d580511ac536b6286850f09ae138c6764d158f7a16b2689c6731127034c13744f7855e176a210c04323ea3b2a09fd2b30dc5003ea308ee31a26175c27b8eaf07b251a47888d151dea128421e8893027e3c8c3308421001e00141e291f711f104fe09f8e4f1be5224e1ec85d7112622544388855078a000c47c413f827e4b4c6d64e4f89ee3abca348f111a2a3bd421e94611dc6344c2ab83d90bae00d447c885324263a3439682130c1d04fe27b8eaf28d23c4468a8ef5087a51847718d1307b200cc065813e9a2b51a47888d1328c23b8c27b8eaf07b21444287834f246a393c9cb8dad0066115c064813f91f221643f080eb027e3a3267dc063247913de68985f50eda1d94286850f19f613dc68a4ecb8eda1d94286850f09ef1d0c27b4d159d963bd467d8f231a2617d4a308ee30eda1d942878f110e8210fc25087271a293b2e9cb817b0a2205b4287842d251a005c29d81ef0762045a67dd4531e0a15bc67d817b02da119c76583a7022e011ca3a47f1a8ca1fc21d3c5110a260e9a689c5110a1e344c77a834f246a4e5c9ea8e4f1b5a0a147914d138a1a143c68984f91e21344e78e8f2328c23b8c67d84a1087e344a78ecf1d28c23b8c67d850d0a1e51dc78884a11e0a10d42338d0f1d96121c65983a319ba0f5c75743a780c60e9c1c054778e7e51da689c50d0a1e343c3b287731e0a1bd42448d12a8fb0b6c4ae547b8a1e144c04c85f107a951e6339826ea8ef)) (q (ReplayFast.packedGroup 6 0x1b920a5c03502953ad62c08eb4a11f060c18a88fea1134f84218414ba6a637520a4c149029a052a825c03103551f963c187e49e3b49c49d883549e2300041ac4f0580d20732738c7891ce13bf609b82fa9cc33984850909307ae42ca77dc06d039501f6918807c856b01a415a474b8afe07043a585ae9ddf37043714ecb8d1a3c72762cf9f239a3e42760c8250fcd3ae63bf868d0dbd3abe1ec88f2856b0ad40e64ea19d423abc7a2838b1e8d3abe1c98399210d3a9641593f0873f0e7c4434ea19e9242341c790969d3300ac7a24e95831639c2747c60116d13a361b5846e9d071ab436f46418c82242273dd2bd10b6213273cc02107a139de36991ba9ce3124c734c13f0a3d3986730908f07b64222730c3d907ba427272fc3ad00c63a3a72ed2b30a3d396648288ee8c8323c43204e5587de3992727c0630705392677d83589c872c3418e8a169c832b245078315157d38d648086de9c4b14ec29b82af1c52007c1384e1f8aa250020e2c1a10389386e2ab91c09717061c5c54e178f1e4cda70ac18726751f9618387e4924750644914dc3889e370a6a5c5571a951b360c486cc82db15440b646fd86521bf2709c0b126f1383e096934a9c17061c9b34e0983124b3a703c4d725e9129e26b84a6922f141448b48db864a236a6eac55f1ba9380e188931286db00b41b64dad89da36b26ffc1db1c11379e18493fa90d3060c4344de1831e44fa488c341122123960cb88e480530864014484d8f2221326eac03506b1373e2a894649b8f0e64228835a9b87156c1cc835a9b7b00240764db78d8a4f226d9c5830b0a1dea6d1c6730d41367635682aa9b2f07d48e548898a3a22241f54d4b87b20d5269ec06b070134ce2c5838280cf019c0be4ce799ce3f8413d8fbc99cf0a4c13e905897170cc4904890e936b26d488982991fc926d61418281205d235e96992370ace096a436c67704dd0b6624482d88f731ee41ee83d922c11ee68aa83db229d1dce12a829e8ecb187c0578849108e1f5444588f1267a030a36bc62f0a911b3605691d525ad180e3c8886c8ad7180c3c086448a0702bc30f83ea89ef06443d285248947025c25b83d289431e4c37a44418c3e5122210c18326390ef60c180af265e4c7216cc78927c505ee90787f3077a38c20b6c38d2599015602a856f25a205ec0b69431022d015e10e809e80ab13dc1a188cd0a1e144c2cb947f11ae154402a8a310a0616b49cb805705b2379c7848eef1c92064c01a866908421fcc427835907b2484476d44218ba2175c6998eda85b3015c2cb80550a064e5c27b947f0b5a28c446b855106860da44669481076e51842108193006a0b6442788510f7a044422081df1cc2397c71a8e710bae5142220c8cd0a1a1444a0192b91a9510861a18dc31bc237e46ed819908ce19a406684370bae34f216cc50d0a1e0d6c27c843708923bc202bc4f728fe235c2cb8055146216b428184210bb60abc9cb80570aa22334288946105b2371c7308e711cbe00d423384370bae0f641ad884f10aa483c90d88ab06ea49b424b800b0dae0f1425084a312422a7a16cc4f70b2e235c02a8a310a0651fc9cb84210bb60abc02b87730eca1bec15285110db20b646f08467086e342a16cc6d90aa22334286803503be0a1ca0188dd11be215c3dc835b05b211249ac8b5480af379c73482871d05015602a8b8b283e379c1498e8280ab10845c5807111ae110427b947f0aa200cc1ad8855115621643f0884f241e038c02a846700ae507c2b593d51bc20a04721405782f605b408c40558882038c27b88cd0a22143c1ba8499092e003402b80550dae1b3436c80eb030a26d427384d119cd26d60bd851102da21b428e88c3118a20ac3e982ad018626d44e68d8f85b604626a5c8cd0a1a1444a0189259672122459d48d782f605b449280e3022e2494a0e88d71b9d249675284f70b2e28c42818dcf272e3a8423385531d4a13dca3f83690a1a14442cb8d8f1a960edc0f0802d197a32c424789249b1f3a943b285110ee6165c08886fb1cb21b640ef8b469b0b47ec5514d758f12478a2b5c76d02ea19cc157826d04d6007c2b544218842386a69bc46719613416000835a8843108470794611c2a13dc288850f28d238742248d371c2e119c2508d049a6f14442878597069e48d49cb93d51c06140c1428e24884334dc70e9439084134de02194611c2a4ebc70f83db0eca1dcc2cb92050a7615bc94686f51c4a34dc70b843919c534f6a03841e9a6f38943688e1a91af0a641498e95052650cc73b456b838e08b417c444191ae15ac2208d3705323ae269bc56b0882038c288850f08b64a941a79235050239522b5c4410ad6235c69b8dcf08b637fa69bc0e30a22143c69e845b1a6e4a9269ec5110a1e3a8469bc42d286a4a3267dc01f1cf1235e2b5844127aa3a849ea84511ddd15ae220844508763a92220d1c50a764a342b784410ad63b2a220c4411e32111c778444188b2110477e44f789ee33ec46b8db699f714442898dbc89ef165c67d850309ee4e5c6ba44f789ee367472744f7868e33ec2cb850309ee4b446c744f799f636142cb850311ae34f401689110b5a21643fe836d1b2e13dc69b4d979c3e084c69b4d8f8a22144c7624d858b2e140c28685110a1e144c9cb8d751b0a02dc6c78e99087a13e47634d8f8b2e140c9cb8d750a26) (q (ReplayFast.packedGroup 6 0x236aa98c3791b6d54be48f901d08a210dc811552d98ea29a42688c72aa2b0184a8a48b99172214a687c4db09ce343aa95cc5906222a2aa89d52b2a263f12a95c44308b63eeaa8ec4e309ae2d2a870c2cd15c53426248848b1a112a7e248848b153d40f6a8e8c1385960b5c6094f599eb240f40f081d321c116362c681c8aa5343047b581d320c14bbe3c692ef0c89549e57d8b1b059a2b7aa85d50b1611160e2c185670b9143be2eb85d921dd549657d8603162d548e2648746aa43159c36b551f9f3e3d5c0ea8f489ebb2bf43018b269eb73d6c87190b703a63e927adcf5b1e9e07547ae4f5b83c23d6aa53d4ab294d100e31b840291ef23dc988551d991e0b3c5f6551b960e2b941668b54aa33062c0c28a16a9d716ac2d48d1c91ef23dca755459810e51627accf591e9607547d150cd83ba074c86650c983ae410a81ed0b103b640f27add04103b642da7a9c553237d3cee8648f531e9a3cec0ec8f409ea73d4c0ef81d11eb53d4e7a98f76a19343240f181d703ba40fa864d0c9206a076c83750c983c2074c86455178aae154485b51958aa615642af9194aa2b16340e54f5383aa3d4aa89c44521510f16427921b07895446a888f871e8607547aa5511aa2242040ed9036aa23074c0f090d4aa1f422c7da8447212954362d492feaa172bd417f8a26aa13121465e4d8785fe361aa83d0c72276076c7b9550596362c442478b16aa0716ac2d48cf4a31715342ab918aaa03476c08e407d91e600bc03e51afa35e46348cc8439230946bea808437089e46baa80d1bb088646a2a62c67d298953fe0188f30a9fb155c08f54fb8ed61d8c3a352ff8f1e4bfc9894cdd89a23372a7cc48f1515361e0928d868ef31de43bb94f7a7c210b2a7ad2090b4a5112a79c5a50c8d53c63c78338a9df157c0a554ed8d5a0aa2a75c78f0c8947ee8fd92eda5da190aa74d3710f61539e0c587910a3e216c985434b91ee4c421a4c34b06920eda61fcc3f06020c5452d4c3f987e0bfc55a54e58e0a049c26e84a8a97f52fc180831514bd52fe55d82ff18854ee63b894bea6c70c143d493b926c5538e41287729cbb1e242448e5d05b1538641b89d6a9bf03a4151483d8bd20fbc1e64829905236723aec3210d5a0b2412a875d106220f4a6ecd9d29a7055417652fd8312139c97e41c380b2070a41bd4d312d20c244de4829906e20a2a6dc305060e29d24b3c30d05fa259aa6cd117224a0f6488d47e18fc2237aa6bc81b1059051618d8144a9ab0c6c61f5483a9063192a69c301062a259a31cc91d0c721a82a68cdc127c5533e2678a6ca99b3fac87c828120c1532e0c5851ea99318542a454c791d21cba734c7890d56122473454c581be10c23a0c4f50e81458602c9160a9871e0c44454c1831239c274ac78b1d2952fe1f993c680472e843008baa80330064011809ca88f004ca2354bd871a3532a5dd13122760e3489654b9860a309aa5bc305183552d65378c2306123242a59c58b070d4c9e3009326a96319cc1365499a93230941828a70a95f1e243c58c8ca95b180463154aba9560e5c1ce8f7ca957455c1cc8f86a9530c6c64b54a7a2da454c1cd8f82a94b162c1bf46398a6e18e2a51cc9514e20c2461246e594ea1344645434f869e1b92530c2fd061a0c3c53054898f161e3c6665487a90e522424584851891466e8cd858b076d312e2498489189518e629c8638a94313c426e8ceca93f0c341878abaa93b060c186939528a1526e18682fd14bd526618682fd14b9525e2f483d0a92b022c044817ca927004c00a80bca92317ac103548f84aa4f0aa46c4e71641522e97691faa3cb1dc48f293c6a913314c2418c78a90f3204625849118e147962c591e4a90b1b4c8da41458e0a137409381448dc33964370548389ba3172760c1250d2203a43b98ec1028151fe02083a4a8ef0c349b15467836a4fc2a32c5830b9148de06991c28c53063c20086290c561dc49e391e5a46e4792a28c183061a0cd273dc2d31cf550860c1831511fe3704a10491d8a86151431c4145828a2474939533789de4cda9adc77f26b519063c3868d0c02190436e535b830a4d6a92ac125060a49529adc31b09d21a349ad851aa86b1dac3b187428daf160c2e346338c661b5aa10c77f0d161b7a810d021086e404a1a7c34f069611e20d0c1a1069e19f42a45419852e42baa03c28520b104b6387812d095148f6057923c958b16942d58ac48dcb040423f46e18dca1d3c37051e59c9e0dfc1c191e528094de63c19378a8030c0438393fb8d161cca9e4c18512d14ec634980e908bd4de62728516a6e71a443468b40a6b7230c460890511d21b7c3aa92728f5711fc3d58478a6a30244103534b99a21a4465d533d9c1e4e24709523d81e648f299dc705024e4cde399891d02894cbe27586930e7148f61b586b324794c761a983e4a5c74b8c0a453178f12147a97ac021003e02f2967c10505814afe079846ca54b1d8c3b886f4a3c71e245ac49b5936a478c85c9271850a0a6482e523da6b60faa3d5c0ff086114fe29f87aaa46f004c1c1484d8f224afc426490391d2240a91ac317029148263c6851ea3f71e3428b51e3936a3f02262c4f5098945ee41582ac9d8b45ec76251cd805a50828e0c72d0e52451273dc30d1cf545862c08376a29f0f6447c50b3826e04bc21850a1820a0afa84ec4910d16) (ReplayFast.packedGroup 6 0x15478c82990222369a0a6c6630cc204ae72594711de104a6021809c81d7157c1cc814a80b70b2412a86ad0e0e1dfc346832129ba05344118901122623fc3b9829d1d721b7439987310062064c226854d0992057441c8de705da0bac0ab815502b204a409585d9041e36743ae882d106218f42bc87df0b5607840ea80eb0fb21f743ed92131152183427284970fc21fcc3d3866b08ce016a3f0c93709ee24fc200894e8fbf00c40d587fb0fbe03aa0aec68d0e0e1dfc12a82c929ba244c398873309921ab448086dd0a9a208c3b98eb9053a00c40718321029a23fc3e682a50d9220ac1548d9d03aa15fc0ad80ef02ba03c43ae863d0fc2571c27b82e325411f8622684e9092603ac3f085aeab8f2c1c0c6811700e2030c4c6414d859209540a654dd904e20d4a6e54e384aa379c07494e310714b6e274818525b5216eaa8885b29e1228635c84788e9f1d3c3a6840f08da12a445788a08c6b0cb431a877aab8b161c1bf55c389ea1d22acec1352b39564601b9590ab83024c1e855bfa41e0dba9ddd3bb0e6556f610c91caab770b0c92855b7826e4c1c21795b6ab7304dcadbc72105ed4876170921cab6b161ca1d55b38d7249aa6e0cdc10db9240e48186daab630b8412755af9e06114c6d5559d8262009aacdd59b2b3956b60b884c6a60f04dc98355ab8e321c742a452e18ab64b822c2c5850d7a1522ad4c50b0a0a33f2ad3c22d1ca90f0628585070781569622a8efeab4750fc6a755a1ab16564aacfcd5d08a634d2acecda508a63bfaacdc44b08b23682accc50b0a0e021c2f083c6aaff561cabf958eab2f1ae437a559591ca089412543c190be483c438884f0782000c1ac558f8a0e1414ac752e188860d6c97095938a0e1424330841aab23023c013558f8e4e13caac6c5090a0a10ec24b95812b17223c453558991562182ac3c50b0a0e175c1df543f8a161424a1f55859156125aac1d2e12b03141c28480cb083955fe90d88b6aafb0354013557b80a60dc2abcc7fd06d955de2598431085a1af49e355758d921a2cab9c69f23714e8e90493a308dd55c63ce9292909b062c426556f80760184041556d8d2e1a64319556b86561aec3bd4e3f8f1e50422c9c0991c7d01b603685928b6f16f42db8548a38f471c0e75567aace0a641418fda8b27164c1c155698d8211faab3cfb5050a415aab2c67704d54d2e9a586930d1a32e2ab1c127281d558633c86750ef5557e2c481cca6c709549b1555d920649ca336c66f0cda1deaa68c1870f16534419c555b83020c740a3555986260cda98cc18726314ba605892e8aaaf18940da890ea9d31e44a745555a3ae210c19854e9831653a2a64c6b70d6a15229fec611299139660c393fc93fb39644fe555385be249aaa7c5c31e3d4ff69fe80c284af095c15547ab8b76553a1bdc7150e221da425086990f560dec05255518f1a4fca1e5c3cb07f1553e2e080a4902f169c3c380ad11c2205c46d554d8d72064417080fb278e378408c80392a970eac4c555498f0e4fcc46188c5120a23c436d94f58eb2191aa79c697094108560d28214a9a71ae423f44298852131aa08c621015a4e12496c92d16214c7e1bf94a5247b163c3bd504fa6e6413a874c57303dd413e59f869316b93bbe0c388f68dc3169437089fc940f18844fe4a05830e0cda4d3c5a50c42269ca044765830e1e3c3b2833684571884115881713fb1e1ca7949f3a7fa030208ac0f9022927c6338842a8b8b150c2e249ed8b4a1b8a4e0d31f018926de82782112101269e72c8646932f187c91e498b80c6020a496cb3f0b4a2cf2495ceef067120a602384608b7f17b41e6414d829e05344144321908a2104415883529a60aaa102c7151256273c3af921d0e2a24ac4e7820505c2281a102c7151256273c190892d134e1c5c4e087110e26091c4cb820503da0c0c87682db136e09ac87445b98b7216fc05243218e2a24ac4e783211409206e3c394f486431e1c38a89a70c421c5c4e083210dfe25cc16d898b136e06d43569411105a20ac40d88d302c2236a4b9c18d067d24b638a82d5131524ae495832f049d24ae38a89a712e6281c4c582d10e2a24b4495954713be27c4501860313e6137c4f649f18ebe4a4a4efc7690e7612824b9c7150e2e270419086ff0f1627f44ef84c90c06280c1ff89f112e6552417f833293fb1c5416b898a93bf1e2c38a871713820c8437f954b13be10041fe8a0313e214143d8862513f9552e3c587150e2e2704190875f0dfe4dc450183ff13e2552419c817f0a495526312850b13fb2124420888b11a2428435586ad06d227f46db89b6a6e31e2c0c587b109264dc2aa3c5bd0b6e029202ac055001d51be3c6946eaa8b055c1f4554386022852aa0ca17161a0c2457654b586022ae261fcc3f296954f63c687831929549e27184cb14d9545e2d48642aa132cfc2418b46a9fb396436d4dc78056371aa57c55f2a2d4d1e2fa94fca3371e1ca5744c58e2a1312850c625268d370e0178dc29df71b148504e558b263bea20cc5e91ca90d1e1a3841886930d248cd4cb199625424664848119812f9ea93953d059e0b5c5f3553fa27641ac0ea90c6aa7b2fec1658c529a670fcc699553baa76077c0ec903aaa7742ac0e890deaa731e2428d5537a44e0d52a84ccb1091e5422658ccb519721224658553583ce201c4225533a406))))) (q (q (q (ReplayFast.packedGroup 6 0x1e14399417582ea1deaaeac65304a1574e8ae838d22d9108e2848507084500460088877078d574614a82932055573e9268f00ab9b175c1ec860c9d5f155c75755cb8abe06aaae4c53106b517863b4875f0ded0f1607c82df2591070e2c081c2810f021c2f083c4ab8f40ac22291aaab8b1da43a15585899a4cf2abec189018147560c491d50a3939167228e3aa5cf1e1c97355678fa6231428e52e7815e187c2d392e6aaa70adc0e6433f831a0b6c19f55058faa030a9c4d31b27122322a81c51d29eb23143e993f4a66f03a434993369037124c40d54dd91ea52d63ea80be8e6b0c2439a51a589ea1022012d1a52312110c8da401b804a006c04e46cb81761b2a82cc29520b152be33c842aa9471804977547b89de2a42a3ad50528ea2d542488b3aa8eb124c2468b3ea8e3124c2468c78a8bb1c542185179a00e420c14c9178a88b511414a8e3aa88b51147e2827f1f5d511613e829720bd51063bd84bb1cd94ff62478cc69ca30fb472853d5857e163c362943a873f0e7c85053cb85b63bea9dec4cd09ce137c55046638b1e1ae4a1d45e5aace198a2f1c5e30bca1dea058c0b10c4a22229d5d1cb09f94b3e2af92cea73740ac7de82831fc14e5e3c986faa6f7528c620d37b14ba0c54620537b85fe52d29aad08d214611147de535381fe3c6298bc67108614c3604880930be546563b887630df5424e8ca94af2126153484852ed8d2e1a642a452cf806a4d4c1ad4e779cee46da3b9c79f0ee54a860b48118a43b4eac90e8ff9089e402290ec45108a6456a900c31b185146a62478481168d389e3cc8e26a30b4054225900ea0534614814844f20614616228845b237544de2c786b9070d43a67e0827d20b9422662f848f18b1408683786d120e53fce4c082cd12f93f6607d8f198d7211f278ac1f5047d35ee0938d7a9e170614268851c9e03062498b4ef581f23c12778c6c5259d3b7e1d880829d8f0e6ca3a8dce8cc7198c84a4eb9895e531208ac18d02293aa607c928e9d0f0cec12845338a6638021e9c5ed096a0f4a73fc3ed00d939ce6cf824e9cdb55842184e4dab0a2182332c09307e20f3a299c6650a6516fe25a85be9bd3195c2e644ad8b1212b20f7cde907da07bc009801528ae0e0a725c3ed07053916141829505323f6271dce3b05020a4c8834e3ba01209ec7f44e2f830637b66f694f09c3b1aecaa94df3890a1b8a6f6c8490faa061c9c94de389c6180a4e0c187062227026e5d30d017d27b6355848b13d936a618d868d0e71369e17f93128c1f0844307920124bd367e3cf921c9af706142689241273612a26b1c5390a8a1a8a063ce7f018e0baca1c8d6294a32984a6d8a509ac7358c6cf82971e15358e06382eb1ac649646f14d6386520cac9e5827b1c89031e1a88d63018e39126b1cd631af6378a6b1c27b1cfd357e06a91c2946300fc401494f84aa43e2288c51126f524fe33b8270927b1e0412649378f9e475c0a042e9824a0ba20a8c0392af903161168e4d005102fe05f8151018923fe3c38845108e241447894f50dc520e644c88c0906302bca094823815e4ef428144ab8a3a4e6c25547e18e2e493a3efc5370a861a8a3eed2ed25ad016e183805a8fb702ecab09088829f053c06047d9836a02b4310890f269e030a3b9c2dd0ebb1aec37d47318c4219ae3c694452aa1199e2d381e68cc7068cab3910905024052328d50316561694594464fa25a44dc2228ff2874f36dc72a8efa86430cb43d0862d0ef50bae6bd8dcb05d609ec73942eb9af6372c194832b1abe38ea0cbc3ed1cbd05762bf85ae82b300e46de414d829a40a48c68445235105368108451087646120a5d3fd0e8504ae2ec860e81932a2c67284e919bd0156047922e8003052c7548159001e000419086671ac500060ae814b1d5200046f68159146200cc00788cd0aa20d041ad8197109e032402a8f19029a04ac76f947b26aa38bc5c38f148193052c754850f0a26032404283cf1dbe04ae1ec812a82bb00046f68a3102963aa4175844502ba3c620cbc14b1d5205640078551000237b4518803306b2213c1d38d6328c23b7c3278e2f010e065a327c0011bda00ec10d83a48193052c75480011bda28c401980c9068206543d38df300b23b1a0cbc14b1d5200046f68159146200cc064800f119a15441a081970bc21e9c3f98df3029a3b1c78c805900a90e9e0a58ea902b2003c1d38ef500a90e9e78c80011bda28c414b8e8682bb4f54778415980021f146f64049809243a20a5c00124b237b2000d45f000215642a98f150ca2003a000c63b02963aa40ac864f000247e4007400182963aa40ae88cd0b5e236446f920f0ffa06ac1b680010062358c6d383a7272e3b1c778837508ce3c02327c50d0a260e24202415982b2052c8fc8ea8829705742af86631ac60c84a2f863b0cd6193c479814b10a6074c9098e1d0ca23c546d4860d1c5e1744014464f8a1e144c9088edf0c9e0f6478a466ba8be18ec3318d630642157c0ae800f02b22334a2e836c8cc7157c01a815d0cc6003c0ac88cd03561fdc3de86670b5e18eca2f466787120e343338ec68cc7143428983b528810bae22d844305d6369a2d6c4671c0115e632b893c86430e24288851307360e3c00795c51d8d0bae9cb8ef082bb3a1c109812b8b5a3c52064c0cb019204aa0acc00f03be07840ea8e6d1ac6) (ReplayFast.packedGroup 6 0x4fea76dc1250e0e4eea76bc183061a5554a3b4ecf85ae123c8fa4ebd8f3a565a759c2d718f93a762a1853b0b91342e2438d0a9a9b1fdc3de8d4c9bf314ec2e3419b843e066a6edc5430d41003e01693ed2462003a6d6c4371b330e64967400f805a01440e9807a8003003ca3480009afb46a45aa4d6d807203b26abd2c7039934e62c485c899df08b410c824a8af7119c2bd4cdd8b4a16a45144a8f85ae34e2466c657255d1dde057861f277d1db62458d068cb71224690451385a22cea287c1b31c39143601b8d9901050f3626884e919dd003e007850f1b5a05ee0bd84e319b905ee54784cb1515003ea2f850d0a1e144c31d876d079a05ec32b800f0ca63b9c74e854d080a0e241d183b11db63af46ab865b03c249646ed465b80a6003c46685af11b2237490787c90b5a48f46be8ed682f752043298657001e0f5c1ed8eb3076235b40bd81e10cb505ee1ed83d71d660e8c76783b11ada3c2432b863b001e05ec32dd2591bf105ee46683890aa605ec2d7865b11b2483c2d6928d1df105ee1a281930aa616bc0bd88d88edb194c3bb876d28c217ccb2a8e9d1dce0f5c7594e9d87ba0f6c74e565580864a626d6c50d0a1e36b45518a9109a62aba6d6c50d0a1e36b46878cdea563123c958565385be1aec70e86fb0b124ca40e592250235594613782c0ac9f139430147db8c6e144c19687da9d131a4c27787329b9306c474481d51b914afe35992beac9b39546db4e059c02078c702408787b2021c6ea486390c603fc23d564b826e1c848e582f70132592632f930685df08a43ab82ee85f7048437f82fa9faf0a647eb56478f021804a0a56458d721bdab21c78d0c8d5906038811aac7f139c366555ba3ae556ab1ed1db022d58ee2b186a280cf01ac03356398b8216ec2a45637826e1c84261842f05ed026604c85f1040d58d6057818726720eec9bec0c10ea24df43e65633a10a0a1482a56318172009ab17c31126b158b60938317281d54fe383953eac5719c485992828957049c0c284aaa5b3062496c4057811a015aa51c5630ce21bc4350486388f236dc35e826c8257083c2ac8853242604ac391827886e7218c1b953158e2a1d0a976c4d90c3e4c522dac4e5294514ce01785328b6716d429385b2a47b00ac03d458b8b1648f200dc01b25d9054600d8150ab23006cac8414b8036052aad5c01b2b55161600d8584ab3b006cace47ab80361eaa1bdc01b06f5551e00d9546a993006ca64556d803655b22dcc01b0b7116de00d85b6aa03006ca804633803618ca937c01b24dd071600d81c4a75b006c9d652b580364ad291fc01b247d029600d80a481fb006c07e51db8036476a080c01b0201009e00d80268a93006c2a4562989b2187c30087810e0a4c5448d872e873f0dac1cf56278d26138439955df89d251222e1c5c30d723c7a0bac17302e9575e18a95d6a69f06149a7473985ae1ce28c1c44b2305497626c925ca9831884aef4edf8d5a530271fc03d1dbd27b63c389ec90b7062c42d4257830e38fa078c0f104ad4c660579318a3cb063c8f255cb806a572aa65c7912995045616d8114ac4b023c09443218a1a0c82214c131085153ce35a94f2aa7b1e44a9e41ef874607ba059c01b003202ca760c2c91d814cee26e933aa3cb4ee48f254018f0a500284ec77f2139343e2768d0ea9b70bf4a6d5477830651dab0fd61f0f61588e0c387cd0fa6480c423890f0ea20ce2b10c60524f54db63cb936c9f8f09ec7e3561f90921f54705561d830a4902b0dc6ff0e8d586638a924e929f0bf4162894eac2f03e4160553f824a4cdaa9dd53b2a7d58562d38646ac2703eca6952e58f1a187c97293f4ac23049497e5147815e3962865d0cb228e0754838560f830e53c29ced39d1211583616b85a72899582e26b8914a7130eec9c45103a2e641fc1419102ac131c543a255d789ba575ab03c7a312b9581686b908503a63e2a9fbc631047d4746170869ea0771e2c72c4e8d8d724f1c07d818d05c2474408c803913151ce62d3903a8e6f1ce43a68736913f0dac441889f07d61d647465171a2e24fda95cc637292d40ee0c5861f289918260ed81e1207514b62968608924b4ae449255c78afe154c0ea85b0a03b00cc80e52578066032c80ed25706b5247e80e891f2a5e571ab01c03d01054d763c2935d066558063c88e58abff02749118037280957f61878a96abf70124a8855f987fa02e405a817702d2488c6c08116abef006c38d871f0b6d461e0178e1aa307113c21c9182886b112c2248435230d57d626b84ef09c634b2af9c185030606044e844c1898e130438a8500abe3006c0bb80b5017204740a88118abdf0c3c1868aa8a89b1e3ca2655ed8ab60d6aaf4c7d32bd157ae26f8602a8971e6ca2555e9908e0cc2af3c20b04a155163599544a69f138c92a52a9916a4d3c4875171a3ba22d28b2c69105a6534228bc7890a2d456638b92a88f731ee48b2915907ae45c229fc53f00f5551620792be9c0b414470254c18b560b3ca6049a78f0e269a98ac88b107e0eecaa29314a98f531c4605467858e519a807d01f201e10ec8c155e585a2180a805c435201554cea9987ccab1705bc08c526da4da119c06686692b16107aaf1c49d06af51ac1ab55e186d64282aefc78f0c8d57768b4843722b5576e16d86a4abb310ec2289150a4bb0eec92e55d78e0a)) (q (ReplayFast.packedGroup 6 0x5b5627684f11a355b4e673900120fa0a0488056d1837e4c5427c54db8efe1a3436e4e059c0a332aa38d47118a6123c624426783fa099c17b5201a9b64802b66c4e118c94b7627292dc9be71aac6f948fd8a2a23f4b6656cf8a2a32c4685c48d0926342a736d2311cd95b3606484e109c62a5a058c79101614b763c192dd26f1531e3c194c70a395b2e27284df18f55b26b0980fb1cbe0472b63c6b9272d52ee89d9131057252ec1ca94311ee51446288877a879f1e543a34097812e0f3ab62c069039528be5178315171d5a4e72a8f3aaa3f1c5cb494609aa3e182486f81d321555aeeb5d81dd03ae40dab5dcf4303a23d52860d0c12d7642040ee8f86ad77077c0f18f42a183448c83081e11ed52e265c49061206e07648404b89a182077c0e890d49707116c223915097033cbc7e481d31f6516163b4858496f72dec5c18b89090a2e025c1d6bb09022e0a5bdcb7f16f62df2b61cf8707223dfaa9bc5572a6e18322aac5551ed94f5672a93d4ad8341ac89d81e11ee55afe261842f1df95af60d981c9235306c48d456bb891e2dee2448b7aad731a6495a55558b1659fa325c79b0c961bacaaa564dac9a3bc2861d0c303b63db20e2c2f704020712a96cb1d162e13a450c50c1a18207548915527aa4e54b29f7d3ef143d5ade217891e84e30bc406d8270ad6b0be4097956505e941b62748a7a9eeb3dd48a081e120d95ace0da92e8a77b138c2708a2a99db05ec6768cdf09ae2a420bdd3bd02f55ac6a468a1b09be287aa46c4e329195abe5838b5515e628943c58d86ad5b136c2688ca0ad57430c83181d5225d40e60ec81df207154563169514a1eb0ca40be4f638032006c3a149b7936e084c4db820f21e93d3e7b18f4ead5300fc6de56a38d162c02558c4cb156101ae03580fb070d3d8eb518f62ad4f43b4830820f22495a9601a857f03aa392279ed6a51e7a08447a156a5841e084c7b052cb8a6e4b2a1eac0972b3a0f52b46d68d2a015a8e1068f88a1e743cc1069124ad432beca748b16ad3f2bec1628adead3b2c4c5888481162d539e59394e715f95a6e27c93150a015a66778806d1b6d5a5e85581e31e915a56650935918895a4e3ca8742ad23337c3018c588d7f1afc15e568f82ee4a828e3c18d064e1eb492d91c68e3f11cc3bd471b8e3e1c6cb1c48b1920a22c2b46c03f02354d1e3c386e28abf156c2af9347217540b6b3a902cad17023c1fc51c78b12471a8d1c3d723451d8e3b887630ded5a262c39568ad0f1dd40bc847e8b0b17cc2c25685a9921bd2a67c4e9299d5a0e06b95649dfb1c8477e479f8f3e1a6ab40c001070d38166178e0517ed59fe00083849afb19b435085370d8d24964928d7cacfb01a40e3425f84be09b2a7bd07320a60a147d854078f2648ea431d1a903991b0632f88628a2314443608548a73726d42f28397273653dca0390aea10f59f48438391212159f61cb838b21311f0e3e1807a9c0b016c66446d38a9e1b4c7024e77a7d239dab3dd28d2cf348c4940567788b611648c4567588a2114c22691928d7f1b0c35f8548ace71e4c00c86e90c6a006ab38c5ed0ef559be8f386ceacdb40a48c6566b8dd21bbc3bd5065a0c641bc1c69064acd342ac846838d212d599e7a490ab07364232b32c6770d4911de0358476817b024405e5661acc259948bb86d522d9599636986d922dd598eb31915707224532b31c38b072e457a8b5d01f22d6115c8005661a24e448c368911eaaa71644aa9565f898213e2b2ec7930e8540762288dc7203a216400687cb2479390e7218311062628aa1d2c0430749596e89382991fd5099e1338548acb3532477c565787f21022724c5511c9158ce840839b1e85588e089810b25ed57de089810b02f956b6148908488d746a40e74469918622fc45188ad08d211ac3aa815509514eee0938705277503860b8817701c10406080847aab13562424a559791561252049c097012621d2ab5c29922dd559633b826ca8cb192ca3244bf897e05d2307c5d90c1d54d6a9a8338aac3520498c5555865257dc3bd545588ce032c33094550af553de9cd82990502443aa4ac133288304bc01353a78dee1ad4136447788ee4e9a8aecf83071e4572083c107021a5102a40c2cb036a588a9a6c169269951de19580f902f951a616f86bb0f264e5c37b85bb0b82006c77c86312ca5518672296331f651c761e4871d2b5a0fe2a2fc2012395510697b92228a4b1e5c27a85249a6711cc25884b30ef600046994ee789de3b9aa0dc18f01f60462059c0b3047d01a6034806502f94fee06f867d1bf547a62a791e8a7c300eca0d52cd8ab64b3204ac09502f94b6e383830925b54e16057861f27091a6e35c86fa8b8b0eac23f40678b8a1a6a000c00100cd162e000858aa77f0004ab245e38002178a9d6c001288139b60008e6c927f000449f4635800218d20acc00102b14c7e00094f690db000443652f780025252946c0012ac119b6000866ca517000498f51c78002471a91fc00125ed48ee000956a9b7b00046de4875800221d26d9c0011b651bf600086fc8cef000433b523180024f828fac0012759017e000805e847b000411e46f980021be28d4c0012515248e00089229e13000491d4ef9800248fa400c00110011df6000877c819f00040674009800200223bdc0010ef505f6000817c9afb35f459f4ee78efe) (q (ReplayFast.packedGroup 6 0x2c6050824725be3fcc92d824318260edc1fe83691eae24944198efb02fe546cb5890e1091e2c2c56c80b116694baeabe93f5015a2b4a6f1c0a1048e090c32b863b0b5e3d5ca3a83b707fa0da46f1948d2af22cc4583898d15ae42849758e0aaaf357ac2478b0aa91b287c5808b3b291a180a6f1cb21164e2bf46f18a1a9eaf5cb405045af84163d5c89d8f73227a431c896857f043e462c1cd85af20d655e446f572d843e3cea897d72d225e0e747b6572d872e0e647bb5729962e2bec50c972916295cae5938afd14362c94b94c4d10c055b3e97b809cad3b4a3421554bfa2de454c221916696732ce4b4e4c3fa88e0e120ffc1ff013930ee61d8c3f091e52fa8aecaf114362cb43f28b26a18b45748a941ff811e07fc2f9460b8aae182c1ad4eb3a18a2bec1698b1a982751d460983a719625b3ca438eb305ae120c68c4eb39d663492b6dd12d29de41aaa5fd4bf2db55b16414811a971b16a45c655078cae541a23ad1a92d890afe23a967880db01b415f572781ae09b2571cae3058a2c027c6c39d1f195c966be877aaa03011ca80447788ee0fe2b91c48f1601581e0c69606aad303ec6db956903995c665938b2309022c82a83cd9f04a12ce659c8b4309062cea59cc487091a2ce296fc16b02f204727f9c16925bd0df67f9899080df0df403753238b0e59fa862c2d105aa314a609cbe7151e12342488c13191d41a686281d320d1437e05c932286ff36cc2a442bf9df60dfc69e858f057d3d5ea8381d783ae437c7ab56c18c6e5c8ab4bc6b90709075e0ec81d71f3d437e0f181d721bd46861ec91a0a12f5b04b4b81df2e313d267a48395212d5c8e05d823eae430edc1fe838686af0d5c24c571f8422084c822571dac7217ac2f78800a1e743cc838559790aa1b44acb571ba7d64124281571983ba3e7ab8bc89323915246046823129213c1686690728cdf19bc39d963a88f3217467c847908f616447824103874e071c72a81c9020655a2b8ac5870b915c4e06d82f8acb7596c830571181ae09bab85d1cb118d4d4e136865f26a55bee261865f2b71310e182831b18850bde17b82f4a883100412842f785ee0804a20537baa824decb8585a72db55b865518c7505fe30daafad4f10672466c6974ab1abea138455856dbadb6309c1848c96abdf57bcb70501fae22315418d8a62a01f0a0487f500ba03e403c226900aa2d745ac8a9500da01a11629f3cc530b4e31426dfd3e716a930ee61d96fb1b7e31eab88c30f061a2a1ab87cc95099e321ab86ccb50c063122b85d54126f6169ca5f4c3b98765beaa87d5132a1d5c2621c84531f75343e6878aa2a147428c7de8447215d2df65b1860316f951862a0928f27ed415e82b829504f6442282bd09504fe415a8a8c44f08724542a22d44528c157f6afe8c6506362992afec30d2bf95c1e22884371ffd5c16b6a9080adef3ecc2289074adb752fc5395669ab3a131a06bc0d72db552ee3ba87670df5421e84396688ebb1e743ae5129adee5c125b8d12929752dbe5608b710b4e2dbab7cc16509894dd62a99375035512fe25f8e6cace352c433990f581b6035c87a826a8ca31944b7c55c793be1a8a984d25324ee4faa71bc03b253e4c242b886ce8c6b247433645e98bd259c215ad5c70aa638da11ec635056a08f2899d23b10c544a6894912f071644ca894c391072e44a2b7bc5ab2dee324ab82d6f716114d7e3ab935ea8af0fb4a2b8e4ea92f525c1e9877aae071b0c99457018a8214e42e456ff89c6138454351ab8ed21d7c37a4df98a8637e221ec43d23555bf65808b41062a287ab7dca5715520c045344cdd99ba2adc2d58a26adf32c3c65285a719455bde2d485a516155bd654985a715295bce6718b210b4e3382b78c5a714bd54de2eb9536adab5b54149827b1fc95b56882828120094cae82b8fb504fa41d268ac5511a2a0d6a8e3d32b238d40761cc901ca8d30caca34568386224ce2255c4d109554ec627793b0aca303e4b28553f860e54fa8b2c48522c93a2618d8e88a4af111492b56278f06589aaf8c1692be15176388945ca9c71a4ca71567789ce5b52adac4532ced51fe0bc9682879b139c1e6437b8f560dea10dc21b28fd490e0c292428e3b086c8f9462f8c5e1c72958c78925614fb601a93ec84e319ec1384719875a56d2214c719085146a60d991a880230d14008533786364cdaa71c30929c53b061828ec0a5e31e1c978557789ce51ba6d4c77f1b51037606e95768e97076c3a556ef98c631943458c58aceb13ac55a518591fa5b54551502d85260a547fb4267945e2d9a097c12f04cd4036224902c88b31164b3a918488b346248c78459201944ae3ea88089fe33fc47f6843b22552a3e5478beb059e31e2816c44f20595b968448c629fe310dc2288ff0adc75b8c18796e4a0b70a5413f905aaddb324462f84eb18e95bae63284e914c91afe35f819d05755ba6427835aadcf5b9c16982d116555b9e57e82d518c552a6a548a72adcb0c6c53756e3956a0c3464856e198f60c6c53456dfa50a131a305d2270c155b7683592cf2259438659f90e11601099e00c826705f15b6e06d817cadb354b458b884d15f5550e2448cde8edb1db468c52d594322c7418a8afa8267008409992d4aa835504aa156d7adae0c341828c22adaf29bc17e8a5aaa83550418a82ff15f1550e5159543142d) (ReplayFast.packedGroup 6 0x40b6816956b20e656b47d9507385160a247e2502dacb640b483982971f615c86040807f004d5a4eb4983b6ac2f585c57c830514555c26273927eaba318dc20453c983124f228e7d1cf224155ae1468287051e4022a70cf7b1eda110c7b8412f84da04bc1355145876e0fec1c35141a28a44e43689140a94301146de541981ae09a2679d56b2ba250647de49c3a94233ca41bd4e1106e270c17f8978a4f7060493d5303a6065c7aa41d48314c91366b9084d914e942a6b8490a908763f12b98c48f090a33a2b97c8fb109155ae800956b20f9595eb2b840a80cb33e43658064a2d310ec2299168ae43136c2788c8a89b31364536571f831e045ab88c18f2809598e1d18db6abd700641d195eb0811595e1d19656aba7598cae991529bf737ec2a18e289e3b154478e56499ff20a648ad4cb9865209a265bccb70b4e32e2aeec0ad2075564600c8d2d9aee5642679ccf309b634b2a6ad64904d54ef6134867b05f14bbe425960ea51b1d5c9774cb3a77a343a621ccb322de40ac13e910e94bf310c55d830714bd296e52d830529a944060c2851ea0bb2d745aa84e914513f8682e908104fe42e2659ccb3052e0a148804cb39fc209fc8004a7b8f121b7a269c4d314ee326c26b8c9e89a7134c65984db14f5134e26984ed14fd45468a895dca2874a348a156858f3a5a12aa1c02f00663ca2676cce32a86336a467c2af119d2abe0bd8aaf19d95baeb6596eaadb30bf45cd56cd85fa2852b5ecc21060a29a2b53c4cd09ce29fab4bcb4116762c049a18a1ea30716948c1417585620acc160817502f948069009696ac2f0c6cb0b539d8f0e169c9ce86dcad3f31446678315150552a61b48502a93f527ca545697852a5a2e7d381d321c958c6668831b1509480614a8f2b83c207547af4a61a10241f4368908494a30754795458d94a2298490040659caa071c2c6806507f1585e1838a14abd70fe405a9630aaf329941828c1ca2d70bf45295033a01645aa6b2d61705c5349624884831a492b4e310861f15a50bae17580c707320e5c6b24a7d950a121453e4b7189462dc2214c42904d11a56af6855b0d293cfe82e903303b63cfaa8dd5ef091a5b8aa3dcef128f62172a57c2db049d4fbe149829520292fd65d889db1972205c5fa5143a44212c438f9142a7cb272c4b782ff137d0c06180935ca58f08d412742f1a0ea43fc141915a858305f4178971081fb03f416051ad8e2a52ba597c269277e09ac06b83f712391d9659787651311450e9469284887f4f945ad4435886a13bc2768b2c886b28ac2758a1a804b10d4012443da286093a21ac435087a115421f443d886a10f48c75193847e093a8c1d39d268d343e9f78b3a99db05ec6878ceca1674b1c49446799fb2217417142f5a396531417a4025804a460c8c9843723590bd617a82f30cf242caa8cc5a70c8546162d388e0955f33b426984ed155d2f8e26f96cc956b2ad426a8aae84e32f8c13840c9a30a0322a5dc6a504da03d408b547ba8f65312a3fc6a528fe045a3b6c76d196151ee8e5922aa20706249b0505ba0b6440a138c1c92cfa09c48d450439ea242e40ed9042a44f3d4413f8f3ea383187c49e518ba98a365c91551119f820a5c85c4a5b956a0c1c52d505ba0b642d413d9110a0b3462c8e0827f20b14706887827b215d462e8b79101050641f287ad0f504d91db6685876ca2875b0467c86ca887f10fc8c0512f977627a45ff8ce319c2205c5904d0d954e2a945268a3b12de205c50f465b9a1a196c68d50f3a54a5594a2246c38d861832870c1dd03c642c27abd5ab098d30367ab82d3058a30327abcbeb059231e27a7c2250e953bee2778a249c934b54b6c4de391fa51ec67940b18ca602c269ec01f1b7130fe05693d8812b02943a1409181220252609c4f51619304635b969696e30fc40be4b39a382452c3959142962b3cf47a74b138bd2231a567c0892d152a3e79a845b1f411b0e91383588b5f1e24771452d86b214b4724437d805e00d47a041d7a1e65c7cb5340b183ae02c432b80a10486091c72a85af151e0df454786570162028412185af048e075c0d981b124b63fcc3618c12951f02c405082431caa195c1058a8f22763dcc89e912d226200bc8c5821f212e41ac2a381aa951f195c05880a1048639545b885af0206075c0d981b124b63fcc65886c3831e51dcb3e45af8f364654934923b2d79075e058865701420edc0bfc2431ca902c632b80a1048e02c4a5d86cf03ae046c7f992d31e7605fc0c780092386046a0bfc6570f361bec35c91950d6e49a491d817f0b5e5a7c61f8ec48b5f195c3cd86fb0d721adc77d41d781621e6c32b91950df61ae435b926924761b3c0508247048618ec2d78f57225e046c2ed817f08022bec567898316262b7c18f80ad030e14240798a190f82049c0928b152b722bba0bfcefb167102c605082470cae18ec058840102fe378492d8ff3031e0ffca3b811d17ce34f4762948703ae4384248950883af2a3c16582d7090630420bfc0a10b5e44bc7ab8b1b162237842428b128163028412382430cae378c058817f03ae249c1d386c3187e0df67628eb283af091c574417f9bc6195c05881d70142091c96f8ff324b6090c1fe817f06fa249c3618efba88e5c821bed51b06fa5ac4a8c851923ba4baa0bfc8331df605fca8d96b10a3223143e992eb06f9)))) (q (q (ReplayFast.packedGroup 6 0x8760cd905f0aa6394c1b6904b1ed2041c7f4415f843a028202bc03700ad026e0cd905f0b223944889809b0486088488a8559295e3da40af8e870aca4424b67910f0732463c6ea56cf9fd250b66e3910e9d0f057c04d8e512226088488a94af1ed2066c82f855907123a1c47996ce9d0f026c7289113044244540cd9445231e50b4884415f813616440cd822d21d6082c112884f242a23948868a312889026e2c88e5122265ca40af82332e723a1c045809b232d5ce6728865722253a1e7298e8702f95b3e8fc91089ca3164411690eb0336417cb67819b20be52bc7b48e512e6a442a728c19b20be52bc7b481e10b2208b4875822506da1fd490a88e5221a5ce42a98e51222a17640f8800b28c539460478e50ae730e6c1ca910903de442ab9bc037013d5ca60cd91c8ad9f083488354af83364724030810b0226360472980812d9d35362a981e106da0e546a645919caa442ca5791130336417c050820b2e6a3da499494170b225ca4a2257358aa607841ca973380a6518ab94c111267d52be0cd85890392195ca5791c8a32f066ca22518f87b228c4886409fac46027a7d0d18f1f4e3e5c1cb8fa0a31f463c1cc839b2371463e8cb839d231d5c9e18d830f142d3bc69158ef0ae331c4c9a451a1a34246ca982d3052491571657694e915e5464e10c91929b7f1d84ae247ab80321eaa571cdbf15c50dfe39e873b0cda0dfab8bc78b0db95c1683383d920e14fbe9f7831cae0701440e9946296632cc47ae4abb95761b2a2b2c5651a713f767ee83d91fb522e645c835caddb16dc8d5447782ee11da810d0210db21b5485c51d9a5020092845c18923b105d60ba90f49b2714ec29b8d929563422c2288ab0a117422c21d8fb4adbf00ec4c552f3824e4bcab61c3bb0f9a220c9805247a48e1cda1d0c35309220e82b50c2db074d592647f960ea8fb0eec980518186a6103c8c047a3831a1e8ca3e55018f0218049f5489f815e494c44f87cca3c754043c691e2aa032d4c3c38b548f571eacb2e54c18bb207ca36bc7630dad392e1a594c080cf158c0334d0f84160282659ccb31a1d34968ee80be9a17046c0c795009963161c1d48e4a81b34a0494280d902311db63b68cb11a163492a31c02d28c547ce11691f2a907005c00f80829f370e647cd44d989b2520a7cdc38b1f35561615b81c8817b02f40be533d8302050a7a3c0692aa51b1e7a386c71e992cc6ac28af316622b5c99e8b4aab0b53a45768acd15fe5614582504d8b5234c2305d04d0c151b86447841c8bdf188437042078bde081aa73c7591ce145fe1ed917e863b592483a425f8a6e14ec12f43138626325c18e8a72a30718048c146c787264262239c4730b1e19d43634dc99bf24e7a697d71929cd32de6978cb72d4130ee3b783290ece0c9c61d8dc89fe31d5436e464f9fe2193a15dc2bb2e064cfa61dc74318755ab638b96958f2e1d0ab40c6cf272e1a8ab2dd63b0e762002b1ed40b01ba37baae3c58b070953ae1cc83971e9952de49680e915794fe6ae386f4a2d73bc49fc8386a1bb52dc186916a8aeb0064b1e4095803215d404a50d9ad0228a27bad2b3268d36fe16882c717d532de8948d2f1b7d2af666e8a19150a169c5414a0f9f9a437422290d8925b24b4a758cb68abf376c0e5411f8abe047a181c303157a283a1b1c56f06c53d2e7a58f749bb714dc6ed44c38a02130a48ec0d7123957561429176ab23249c3b0895ca96f52dc531460f87b2183a913d22704f60a547b44a2dab2228b41868b60a01f403c83a559186160c5c53151a387ba468a48ed727123a32e25c6cb172cb63322562cac52ba92dbe0e890d8958b2dbc5628b8ca1d35b548749704812f12dc04b54a5ad2a29dcb568c9e9e8b3d141ce9090a90b5444b944abb9e4a08fcb6094a4945f1b64a424313945e0c4c1888aba9a5f34bca7493e691ff169447f53e7a2524f9a697d65b2b2234bab2dc5ab0b4e331a6dfd4e91b7d4ef69de94baabab2b1c5628ac09e932c643008b1c9e8f3d241ce83911e8d43de8df820f21ed2c8e595848b1645457eb61839d0726457aac8c5a9199155d65a98b270c022d5aab2c985131e18044c9555985661bf2a67c64d1971456eb2d8a0ea1ff456c87f82851ff1473e3c1851e8dcb533c37246c19b6e1b028b7c55106a9415e82c86a519e50bc682b82f0a1c31c146424be398b22f8cb764cb99972559218cd65b063228aa77dc2212ba90c0e18b8303142932ce6598efb16ad3eee03f963c956310dc7dd43cd879a2ac211cc10f007e0424b6740bd847202f285acf2f200a07847d94447a2de459c22390009f471e7437d4f4ba1c23e8c0ef8f4a81c308fc07080b2a0e70ed408d428ba39e41cc14582872169515eb8b902c8eef1e043bb53dba7b640b24e1d4472b210f361e689c2a7770eaca2b469b8f3a1a6a2f5c7852ab108ee2f5823aa66356acb6f4d7d8ec235f21b9c18126610d0e1a183728b0b1dc42c241c5838a0be27b1c4dd277514ce1c88532829700640a54e778e4655d26c2c7931ec52ad61618e76956336145588ab4ae27186c30e87f2ad032d3c2688b54acb70c6c18b8ac8957b0c1455e55ad84da5c4c135532586564c92a11d4232b59582611080a0ab5b498c1db94052d01036e136826b01b649d29a8c79709ea582211dc23b26a134be69794e9192541ce83f828f22e5) (ReplayFast.packedGroup 6 0xafa083c1b1020d11de3cb874085671dc415943cb8ee211da05ac0b507950eb61d696de96df062c9e441ff83fe0282296c54d0a5924fe3d895f48d87155c361432986525ad225fc165097d19ee3ba8d7c858319ec16042bf82ee0afa17bc01905ed133e38284cf094901b60368db68e831c543a048df82ae4bf246ec61326d923260c480c10f12559a1ddc0af024e0eec99e87e3110622b41f487571191214e02391e08ecf1e1c3c08cd08e975aeca94471dae4e2c341868a2a88fb11f423d858f0705195632a87890f16313a32accc90f22314a2e8cb6f212117266f180c8885310a43c7878519ed10a6630878118c90676afc824e817b50f425785451b89015605e819b1f8a237479c819d00aa40548158399085102f60cd902f205a36d405e8f390acb588c9064429ac1240c40cd8fc52012084c8158055202a53bc96783d9123e403480d8eb9288902f60cd8fc5205658248188055202a078405e8429202e36b40758d9920460f648068d8b203506760e981dd1f9e06747fb40a38082087c05143d580a2155c1cd81db1a8d015602a83af2856015602a93df1e7102f62a6839516f5015681792591f8a154c02a8221206202f41af838907462dec80b40bd80aa3f14105836d0fea485429d900904323f5411090310416010c04e80850042530417282e704de026a02acfc50086015405183a5275e406c7ea9031041e0db43fa92152b29015605e8fc5043e02f47e28653206217247ea85d90aca40542ab80551e7200bc31d87c5008240bc6ac839b1a8902f632990310b923f542b290150aae02f402a8f390c76083cae587f70cae1ef481794bd07aa1d9a2e4c6532062015479c863b0cae40bc2e48fc50ece569c80b84291a9917262b2901500aa3ce432b902f0736194c81885570c76085c8f98fcf0e96089438e45658aca59547ea45658ca640c402a8f390c76195c81792591f8a1d9c1078d4d07ab405c0bf80a0817b159402a8f3903c2066c7e24055817a0f540319017076201521eac3d5202e01541d883d5202e580c02a45c7806e552a1eac3ab017b4ea402a8c3b202d01560cd8fc5202a00d446e902f0aa618ec02a94bd11be1ff4a29820b07a9015646e902f03363f140ea8fcf00c236040cd8fc5202a2374817838d0b8e3754429921303aa3f3c03081df1fee18ec01a855300320154110820b048640c43619233038e406c07c811301020ff405e45c783363f1446e902f03aa3f3c0308d8103363f1446e902f03aa3f3c80a80550442090c818932907b2150480d83fd1cc9159632b902e87ab0154286419d8cae16240ce81c90aca0abca22419d9b6a08d41ea87c5033a364ca22419d8b1206742e385c90e363c221eac2351b6a0f543e28e451f890f561578eab1c4a007c49f86f30caa4aba05ecdb50ba217641ea80bd1fa92dee21481e12e650cae0ee946280ab35c41958055033610a47e2405583363f1446e902f00aa077c7fb83ab16f501561c4819b1f8a53bc1ec805520352dee1c4819b1f8a23748178db500fe044c0408d59205653bc0ea8fcf2ad2554c735840128962dea735c24b04a208cc11a833d02ea39126b8c3b1202935661ec80a32035351636182112011350684d922c91bb23741d9901491bb195c9ee83b51d3a520c81588dd1a7f0ed461dc037131523761a890172c260e2c94090232a5e34da3b3cfcf0ece4a7c46e821d202923762a9839b2e051d9eb0490310853084c804432bac1240c2175c65f29aa4c1c214425da4a2102a12dc6312e3107ce3cd86f68363356432b81b1065a0c9c12e825b06520cac9ed40c78ece1dd437a80c7105210041d18c3b2d0e24920d8d2d30361000e46c88dd242a1f240f9800300f506c673591210656176c0d8942f04164b446b88d3f05d65c0c6a0827b1a8939ae0bc8775007e044473593c70b8a262a890c32d064e448437892cd049e1dd4058954f06c54b3689086f1007e057cb438e6aa24300fc966815f2d0e448473552cda5be448619585db036206cc3ba83271ac939ae193832d049e4e3400c876f0eea00fc0639223003a426c047954f08024b44b348d710362249427c8aaf03a239aa59ccb39224e448439391248fff076c3ff8dfea53f5cd480b513385c244ca558cab126a9463e10c96c0a26702ec127511593ea4d644e551138f36093a887c5db274d40e681c96aaa21b094c2b6510b8cc20d0a0bac67702e94426a3c902ca20f525493a50fd8cae159c69c442b886210ac9109483280943ae3648de8a17f0b0cb27505f8ed21d848d4958485671d841598cb89fd3439c0e990ba9ed30eec9808ed3a0924bc2495c78b05ae24aa52ad579061a0bf452a4e87815a394e3c4849300f23b4a728d269232a44ca3fcc22d043202622c8c45b259915962c481cb00264a7a106c0b10b99057e1d6898a8137066c82f809b217e057c0e98f6903a243f4088944482bf057c3fd8857041a44240cd905f2c1244542ac8565007e3fa401b942d1ed1159610691090336417cb0491150ab2057c3fc92130ff6215c3fa921b253243ac1078803221a0f64ae68dd528b218ec1c483e7080d0836106910b043b0e8c9ab420da3f2444c2b2819b20be4f7cb9a8f6882bf0834889819b20be47e4884815f2b95083610e815fa20e066c82f8213041a44540af90ea8acb082c0cd905f074a43ac10793af2229)) (q (ReplayFast.packedGroup 6 0x36ce063966a9b5b031cb3e4d33818e34ca6bfc0c72cb101a606380688003031c000458b818e162a6a9c0c7277d34de06393ac82b3031c0ac4d2d818e4c7a436c0c710d932e606392f68cdb031c3364c0d818e4a2a5c3c0c7247d2e060638dbc9067031c4194875818e21d255bc0c71b6519de0638676936b031c918498b818e47d202fc0c700bd1be606386f8926f031c784492b818e3be2400c0c71001002606380088ef7031c3bd417d818e05f22d7c96d152a2a242d78a9090a3031cb3d419f818e067cb8e4455926e0302104c45708a9024606380910411036e06d929488d7031c13594b10e2e007c3bd926f08d5206e40d82df0d76541c9cb481b8ada206c33988509037367c40d485190a21a8a44ec03923e121462b18d9f05be1aec78f825090371aec16f81f304a1026604c90049017061c6f647f9a6d249e456647c984fa09fc02a46f3a7ce44a457d4565818e159234ec81b0b4a539a2fdc1810306271a2d9cb2d15c2016c578457b8cfe389a2bcc077239514b605a802687ab4cfc6064289889e114402a420f80b62ada067c0c7019d077686281dd07260e2c7be41dda29a0e647bf40c580b23fe404c91f92009026604c8fb3018a3cbc0168597216a01647fc9609200e010c94c8fd3041e514c9ab87fb0f9202647d980c51e5e00b42cb90b500b23fe41d18288818b01649ef8ff8813326d402cc19b01323cbc02c80612c12401c7d981dd041e03147e941dd81323cbc02c8061018a07748028fb307aa3fec1c6852d0af253bc0ef8feb2c12401c2ab803506b2213c90a85430a6e15f404c8f2f00b20d047e985d91c361c8c5c3868700aa1a744e182df1ffa505c11288e48af30264797805900c25824803801907b234b47fe452d83ba40141ea8ffb071a02647978059006a58248039329044a08b47e9837513863ff21bac55707b2202c47241dd81323cbc02c81c380c222f202cc0590f8a02647978059007640140e18389071a22720e1cfc9200a15fc0e180991e5e01641a8821f27c2027cb30921d1fd6076478e41c380b2582480383d91a6d01667e480991e5e0d04b0490071f6607741ea8ffb00b21604296900503aa00dc0e183dd07b24a648018ffd1fa6083cae592cf0fea483c5c380bd06ea10447ff41c383aa160402c8035032a155c1a08dd52d4a35fca77884f0bf6083c90791eb0fe6203c1ba8eb50386348c164825901e6535c6ce452d9f920f547fd81dd1f660264797852d109e483c2c0805906ea11941da865729063a7480092810af63ffa296c0352c12401c2ab835927da0f741ec90031ffa400405e970687ab02642e38f2e83bb0f540ee8ffa87ab0e2c80041dd81323cbc1c48c3a813302640cd8fb281d718fc05593388133077480280991b9e21443de839b034601c485a9609200e03ac1078fd3041600bc1ea8fc9045a00a4125863b0a5a16cc39186c90d1a09e402a4099ac12401c075820f1fa6082c0ee90050736155c1ec86051ffa1fe404c8f4f1f9103ae0ee81a300e242d4075900083bb0774050445588aa01520eec20b034601c480080eb03ba2e042bc8fea81d7582480380eb1b5a0f741ec8fff200602f47fe45798b1215e42c48e45055e3aac0e4801f1b26090c11a8cb90de64aba46bc0c72e6d22764c58ffa8513354c7fd4273850e09cc1448fae8fff16ac49547ed98b231ec3008c76865b136c9c443278afe1ffa0d8c7ed113905e631695d082d72c4458e8adf15de538c50c40c782d6031c23081b082d7010c0d840c783620ebc1d8817902d60cb4193942f25be045c127822111ae4b440634a7b8d5a29ea712c305137935fe2a893b2836350bc10f81b11afd378e2ec86c29b8b1e3ca284d8b80a236d43688d8a9b6b0e7491e4d8ba4fa35f60ed91e89ae30fb47324d69891254e2307c5570c1d35662d38b1c887f10fc58e4b8397064a8a6a6c24f047e085c1284d478306374230bc4592b6a403422b91b4813f50bc01d809e8bcf179c30b4a15942a5bc452e4d3781463ff24dad2591ff120662eb83428f5f45ec40c46c7a406209c3d745e38f0e5852150c2a305420b0c9b745738e9a3fc2217c57d072216c2052c549014a178c3a34083803e005c1d580828657086405042919a6e0f641958291097e40441499156865750e414885590bea10bc9ef8fa70d8e4d5c1c483a3233a014c19594632292471429b85728d8f082c1d290f68ae750e47d381d321ca45dca238e2904f6026a217c291053210bc1488295200910be0219206883f010c90285370a764a146db944703990a4669b83d907b60a448c8925921610a4669b83d90522066c8484291852249649ef8f4c852350e42fa8071052220a40d8925906ce0e8c85c90ab213208e43679021083e37849e38dbf0a01107e942945b214d0a4614892591f810a468e285730522087484c4291a87247142b98291214e42e41b492710d8210ba148d0ab2172114c0658661136a0a44837836900e242ac3638467083e2244294857b1b2640fa69bc19b097e427c80c829322c533de1c58d368e3f33dc6bb9317040612c46a281690a46102c202862b0e3e0fe26a2c0fb25ee57fa67bc5210e7a14025bdc64d081512fe6bb91c282e705cc25f467b8ee219ea55dc1b12d511dd66b496648edf006488344d789ae4bca3a0c0bb15750b063ba8f46857f1dbc160416782ce) (q (ReplayFast.packedGroup 6 0x1fd490d83bf1dd61fec42b8dd527da0f7478b80bd1462247a2c0c50b0a12014c1c78370877f0f64ac34213877e3c8415f8eb700c200b42ac85070cae084c0d581d31c4633bc7198f0d1d260e64149808700aa28c477543bf80c2084c1b642bf80c200b42ac91f91e42078415f87f5042606aa15fd1f91e42142c9078e31043a3b42030cd6f00c24f7c75b406180c23bac04792231d260a4c02a4061806e142c28385090bae0f641df886f243614a44278dd50712552c6c08ed1009601841bb85811c45084e1098e92857b1da415f82bc8d6b468c8bf918c8c9746848c445d3910622b41f587570951171693393c7031e1e7469995708a5b1ebc487425984b21c049e2450d9af208d449b4447818a45a4223442d9a5a3ad41fb84070c5a1de497a842c899b0ffc127447b802600747dd4431830e27ca213d251049d0c2e762830b072e3e6a185c30b07260e447c9430b9f1a45f2155d18f04a107ce08c80f71b0106de62c8c450906316a0d3c0fb0b8a44fa0cec3fb07520eaca1141739c4a25a205ac67f1d79029eab6877a80df01bc4d180b505860b845d18187014e0cc4185817316bd029e0538bb113462b5403c8dca81e3211c47888451056201c03c85a90f1e190c72c864703d2079c2ac815b01521d642e981a7055603c412c81b682e7268c03780b505c22e8c0c38ad50586029c5d88a3b061a0cc442487d526322f0c0b986190c5654345e7417380de02d41708ba303e628ec18680a71762268c56a8079003205cc7c195b10c96457ca538e552bf505ce0538bb1134601bc05a82e117462b540c382c303e628ec186833110921f5498c8bc305be520c088819d02e61d843b486eb0dd20ca410b8eb8833b0b840ce8f4e82e701bc05a82e1174607cc51d830d022203140859113026e2f2c0b8806f147602d44d182e11746061c161830d0662210c474884510560b7c5c9877b02e61c5c78c8bd31792575c14293c283e7029c5d889a300de02d456a807905c22e8c0c382df17260b0c5cd96d904aa0cc4422884910561f549e1931917922f0c7ec86b924563d9cad895f90f3618ac0b98f4e816b01bc6cf8249284e02d20a5ce9d0d6a07ca05acba302962f4c3c289a3030e2b540538bb100de109c35d8b9305960ce412788490faa4c645e183ff179a02d45dd442780de3c7c127414b974601bc00c87930492052c8ca939729e649a436786bb0d6e1a6400d8b93025e253c5cd81fd0651052e124806f0f26268c5d18187014e2ec456a801914760b44186833110921f5498c8bc302961bdcab688012a8e093a0a5c06f0f261da435b86b50dce052a1f8c0372d19029e0378e73134610045e68189014e2f4c3c183fd17762f0c2729502816b268c0c4878309ca1474465884b00de1e6c1238ba3217e1bec35d8ad50f6a2e4a053c401179a01bc00c8bbb01262e8ca348ae3014d024e12380a080df268c1f8806f0126062405a409381262e8c03783f117a2268c2008bcd0f120ff43298bbb17864fd43e988c50a3a132426684e5179658645e940b9a38a0eda049c06f07e2024c05ac4011799024e0498bbb014f180c2738a3a81270b0c03780932c0e2e8a037c06f049d024e7d98bd080df2f3c5e883f100de2eec1fd8bc324a2187c4d1818d05860b6c5c98ad50d5a169c7b48641179614945e9406f979e0fc45e889a3179a062456a85a701260b0c7348bc9014e2f0c9db877100dd029e2d392e480df0b6c95381c901f6029c05c807f00dd029e1bc8def0d7a03ec5e6818d179e006405a811700e20204053852d0861029e4d189b5084e029c5e592d909a228ea05ac0192442035405a803f004d024e5e88bcf15aa169c4d18189031a0fc400c82d51cd22f2407d913f023201c403f92e717864edc1bc87711bde11ec049815087e3268c1f88bc3015e2ec45e8850d179a268c0c48e5315a9181e0c387fe8a1b3f145e883f11762268c56a80790b56101c1238de90ca62eec5af80bf0f9e475c7e78bd30c0e14347d24fcf89ee13240c789a30a4a28ecb168bca9f8b0fc45e88ba30f16268c5e180af17623ecc72c807915a911ee07d847b2be20fe21f8cbd117623f142498bcd07fe122c5e483f117762f445d88bcf0b4a268c56a85cd00f20a44a6e951687e303ec0c783ed07e258f40be4fc59f8a2f344d18bd10f124fcc46287d315aa268c5d88fc980f202fa7e2cfc507fe2f3a7e2cbb11f8a2e8c31d85cd17a216949288bb113462b5403c85651f3d3f164d18bb117a259247d9c2d715a934de1dc864890c71e04999406980d2218a450cecb1a3903fe35c863724d60de436580ff1a6e22822cac6570de21732052d3810b2a029271dd4f71c760a0c7eb4b11824a0bb23b2cb3d16021d9458845d1ad5640e42e84d459a8a07440ef90e29a8b42dc0ec9040818f031c6a2471f818e1c7a7d3c0c72c45029606380a49e9f031cafb4093818e024a1bfc0c706fd39460638e509e8f031cae34175818e05d211cc0c704713ce60639724923b031c48e4f2f818e528278ec0c72cb53c2606394189df3031c8a14eb9818e43ca597c0c7165d2dc60638b709d6b031cb4e4b13818e2c4a0b3c0c702cd11d606384749d57031c99140d7818e035a736c0c72cf117a606385e89cd7031ca4b4635818e18d2732c0c71cd9144606385109bdb031caaa4dbd818e59fa431c0c710c5) (ReplayFast.packedGroup 6 0x14242ab83d9077e0f0490d8371109e3c42066d6091ded00e6a1c8052801b014ca1c800d03863a8a006c1c300a6003421d836f0072033496892371c7900360e185090a0a0034448852911522d7c20e8e0d06ee125a20ec00d112214a4029856f23f20d7ca18838906a900e644885290386014c9688b5f1c1a0ddca1f80391d590dde1c483931b123522006c1c300a6142c28385092b02107420d800d0a5e0ddc43088ab136a0e241c983910a4e0d8c0838d488a4f36348fc8daa86df014ca1c8d8c8387142c2838509038610dc1c5836f083a106c002854a86df142c2848891112a14a442a836f06e2149c68241c3838611142a7c4bf1b41070e2a7884f241e070a2a7c5070a12153cac0841d08360014295835b071e36840838d5c8a9f224429481c38b022d7c1098d5d1c32070c781454b801a14acae483708a7b11442248da48a630de46f745118cb21dea153c2a7019913ce35c85c488730064288401b8dda58ec3378ab70035108e2268a3a87af0e8c1b1435da5a23a5a01cc50b0a12107c1b88d49009600e429e4355a87e107c6b341938a4e56fc453416d8b0e0ea4a218052819b19a40668422820315441cb946d06b501ae1c6853102d901862df85210ef5014e035960900c2142c02191f902020d749ef846124b248141c483a30a96566cacf95af06aa0f5c2298db11b3635cc6c880bd032615f40298d950d1220621aec10100d647e4021806127be118492c83a306aa10e41ae8d6715aa353a21ccdab15aa36421aeca3b0532374a1aacda105323792080c06b23f201840808bbb052a3a2a080c06b23f24f7c080835500c219840cd96090a16153c1ae83d71e0e3794761819300a615f41ca83430bae2e6a1ebc40d08720e743ff435d86ba01aa1aac06100d6359c6ae843915aa0d746a7410180d64f7c8fc8101241e20a41c483a306aa568c6b3435580d6040490783d71052010c902853b250a598c1d18389033647e4030841f06aa3b2220fc50b0a1255ea1aad43f06aa374a1ebc06b27be47e42848d5b1de6380475f835d874620a2080c19b00c204046ef82951cf9040646c88a700d64f7c8fc804300c220a490283890a764a14b31810106ba0d54035882907460e240cd91f900c22eec3688d7d083e36ea1aec5090a0a359c368849a86ab0a5435282831c7104060cd80611bca0a54740406b80c201ac08083550d7a3a9a1aac10100d61de4030410186aa58240308101005e1ebc27987b514623b941eb835c89e701ac0808355005e066c45c8061052a3a121aec0610ab60d7442a88bb2c12141c28287b509e61cac74847af80d604041aa802f00c222dc5d1960900c21ebc77f48b9ac1201846f587b51bed22deb0480611b4a1ed46d8410180c25824758806b1d4e22e474d808f146202746c6804102010d56035960900c20d547588ea71a9222dc45c89c31d3522e61ed957e916f0d540358ea700c21af62258ea286ab01ac030877900d658241aa8f131ac21af46d2819b1bd600d45c98a311db91af6b04806b1e2600cc5c989c31db90d56b04806106aa00cc3da8d6b006e1af478d8f0713e62f2235ec06100661ed4b0486bd1e0d0d561aa88b7006a066c6f248b7ac1201843d7c7b51e0d0d56b04806106aa36c46b5819b1bee04441478e6e86ab01842ad83dd11721ed43d788b7117600d490d8855077e0d541c58bbb1796066c69d4bcb833637640cb8dd29777066c6f847b58ab61ed245cc3dd2b1d1ed61ee88b92b1d1646047808d0f6901ae030806b1cea0a540cd8dcc82030a646e640979a6a36c46ca858107b20f02035c061020201ac6ae802f179636845dd809725c21644776884f095e483c908858107da3b0a04bc389071e0e6c76180971e052f2e6ae802f2c123c1c0308d5f1dda110c5c98b9b94623b62227c02f006634d204bc3ed1962025c2028523000101ae030844f020258245cd8d6b00d60f645c987af006a15066b387c51a7501ae030855b089e1b9c0808b9b1a9e142c2828d5514620fb46b8854100d65c7c67e4b9b889e2e6a373c50b0a1214141c58497114e22ac90788550dcd040603080370202041c4e18bbb089e0e5c1c58bcb1dc2057c75d4bcb820e58245e58db11b5636445c983ad006a35ca5e5c0372c1200cc5c98f1b1793057c7664bbbac1201847838da11db200cc22d8b92820301840808bbb08b62f0e0838da0977758240808f0700c2041c6d0803325c22e4c7768bb1817a3b62080c1071762018422796091b6204046ca83bf23ee352a080c061089e006401b808f277602f46c88d9b02022b5467b83b51b552ec6030844f0a121414a3685909747116c5cdc5090a0a370c1cc946c97270efc8fb914e96bf142c284916095ab142428283910da25624a1f4a3b8a161424282839300a639341b849f380c2113c2848505071651b4af647ff8a1614244f9886114761ffc7644a3b8a121414368943f092a568475f49f38a12141444a88ab2b2612543688ef2936b142428284969347141443783fb19bd21be2858cd28d7b113c35e47ff86e2014c6b347b59c56566474d47af8a1214143688397092a51ac8b74779889e5692373cd0506e11af628485050d7914c6298943e8d7b0e5cacb95ec857f1e74b224213871a50fa030c0612c123c9a030c061033637f2030c2bf1d6e018410983991e19084e15f8eb70426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb401c854e80a700140298d5f1b41014e1cd800500a6040422b8eff0726054c6eb8f0682030014488884f050247ac723865f27f60a946ff8e18812f00146ae85c7001b00140068ec280d70a1c740400b800a014c751856f0015015ea0e805280731114ac18910801700140068ec3019a3a8a002c0390202001400584510066142428280570732125c455885506b6155c0358f1b044637c2035c00b000a00cc2288057073214242828497115621541ad855700721f14b048df680af00e4080806b0a8100e603580050072015c1468d4280af015c01cc005001611441cc803880af0404035805700a6359c1d4859480d7025c0358053020250746f84101800a002c22880330a121414080409780ae025c04793ba812f01ac002800b08a200cc01c83971dc22e4cb048f1a80d734fc02bc00d00d6396c04b838900ae353c00583971d92362470880530ac6001407185090a0a1efc45e8de91ba603dcb0981d10232063c5a1406b812e0e24006800b072e01ac7644097801a00140058451006614242828497115621541ad85572c123b3202bc00d000a002c22885090a0a0e6401c84971ba622ac42a89110f8a3b22005c00d00a6002ca1c8e968017015c00585c71a91002e02b800500a6002c75681611b9a025c378828d1cad025e0298657012d058602b800b0f8a3ab2020c18d2809002e02b8053073a064c6e680410ae2058400588031d35064e02b8005052639d20b0c053000a563474f86710a1214140c988728017002cb048eb080175664715816100a60014ac68e9f0ce2142c28385090a0a175c1e3800b1b6a1f1c0c9c8ab09361b24350416183c2485c6e6405782c2014a002c00d00a6001402b8d8d1b2205862b780cd87460d7a02bc00500a6015c0b09223011e0234087819b019a16446e68e571d3638ac43b88130142082c92f82e504ea344c71e4161800a488c0298089011651dc41985db271a50e42c88e9f054e38f2066c3d700a5015e006835d00a500160028d5f000a015c69a83992c1236c406684c902a6067a066c0cd02c258246d883fb0a7a36941ee886e82c303340b096091b610586002850b0a0a0584ad48449033e0f6466a4161801a3644284850507da0de46ca83d919d1033602b8d35073200346c8800500a6142c28280cd195a0fb465a871f0a79033602b8d35073203340068d91000a142c28381611956329c29e85230a4234ca0b0c00d1b220fb46ca96091b62054e75791f7077d03360068d910eb6142c0a981610ea614242828cbd195227741f683ff1b2a32fc64e962107b22dac1108db080d716540294057801a171c6c840058a0e142428284bf1b3610dc02b80cd1b560e5c0358497000a1b8445340cd801a36441d58587075a065c38c8d731b2a3f6401a8b93258236c202bc4bf1b3610dc0068d910a1214142278d35019a0e646d58057075243ac24a40cd897e113c6cd839700d5025e2b185871b5d00e62848505007101ae2848505086e125c02bc5070a12229c455888f10aa106c295835a807351b49f6400d80a614240068097019a015c01c8eed1ab63bcc0c985331b3607849698dde8073357c0358057012e00e41b483b7078101ae02b80cd089e025c01c836906160d54907884f00d615441ad853d1b42115c77f406b80ae025c7818dab1ace108c7874057812e01ac02b81071b5501ae02b800d00d6041c6cd406b80ae014c0358107283a35ca035c0530ce20334109920f11b2213c2be806b0716015c9f68449069e086c7d381111b4a067c2b481c3244636c21b7c20b11ad0d3e36c81df2805086e02b81071b0501ae5e18057819a025c00681931dda3c0c1c6821300d6217c22b88710726070cacc8f0700ae38b20c9c0cd0a161424282838b08a2125c0c986e6819b025c01c800d1d3e3ab47518391287e217c4388591019a488c05e8d8d1d365664715821b1cea0a4c6e640cd80723a8c04b8ead0722014c0068e9f0ce20da42828ea7019a0edc6a484232c12363494294250d8236dc07d940b29a611fcadc93811c09033601c8ea3012e3ab41c8943f10be21c42c8920c812f033404b960900a6528c0cd8e6f1bee0a1c74840cd812e003406640978072003404b834f1d3e3bb41c581c313863b521a7c0530ce2025c00c85f50ac60da46bb89c31aa24a042c293c6833f365405e8da4812f0dbc0298563007200341b880971d3e3524338841f10be21c41a78ea7017a3a6cacc8e2b033e1a821a7c039083e217c43885911d46003474f85f509920ddc21183db1b1a3a6c20c80530ce2158c1b4803f250a509425d8801286e00649c0834e86ef268c22692231b19025e1b8836f001a070c04b8d5d0a5211241ee89a2812f0dbc0e185570bea00342c0920f109e23cc1ee85270b02483c427836f0726371c20e80bd1abe025a1b8c36f0b2e0dc41bb83d907ba155c006843b0a53356c6b080bd1aa910ee2c0920f109e003421d85279dda3b546e38a311b3510ee2c0920f109e0e4c6e383c1083b3b745188da48783014c05e871e87272ec477f437786de014c2b180390a1214147518d49083e2184455837709361b2495b437780720dbc6a480391c1a107c43287fd0f8a37342ac8d0f005a074c0d543718eb6142c0a981610ea614146508c9907fe328c4ec93450c8d0dbe01c836f1d460e4c6a4436f871e0e2c6ae41c38a16) (ReplayFast.packedGroup 6 0x211c168896d030e02bc19c84230ea24bec546449787fe2a242008a77143625b424b8a652a9a091c546881b2bc2292c446881f2aad125e312896d00f25584954850f14951256244955088fb115c53b8a9326d625b451c80ad140e08ac47781b3120a27b454693cb1496205c50d445794ee115cadd8a9088af25b422d84571525116e0c4824514363a1c51c44578f1225b424993f3118a23c42d288e126d628e221dc2c3084a0b4c54a4425865e05ec00c80fb0d72584c7ec83eb0f361bdc78f86710b6e5a242de86270df21df40a8877b14aa063cad58a91079a4d620bdca65084a299421d8a950d723f641f5879b2a9e10040bd82c315220354301864d11fa51743bd443b94ca115c21d444d831a031a225c18d01f60b84ad996c90f3d109650d842505860b5c54a85c307d510964b6807101f6108c54483fb2b662a4454a94f929d105ee2008a9101f624cc08d811724c60b0c0c68a6529d2180c2648a8b11fa05ec225844d091e1c543a4842500aa2a54b5c8db288771e2c4b6818706722124410806d152253e49f9406d92da10ec1ff8401151229dc036842300f2286a036c2c3059a01b4525443b8876115e16b8a1a887710ec6f08071152625b42118457151110ee549896d058610ec22bc3fb14ee59242488a8a887725b454982c32c1e211c4788a8925e2286a1f5c96d15261ae4b098369014e063c22d8a3908ae18840568a89080e11f41f540a7ac260da44b680fb126a2a4424a8a892b6629dc05382c305be583c50d80f11495029e548843b1196212c4b6961306d2125454489330d721e3c1978a0514aa125c3c98717014e591224bc32f0f1e57f4502443b81f625b4b0983691522125454495b3087629da24ac1870f1e02bc30f85032e3643c4444888d0b2e212cb078a0505861cb4b638a9688b7584c1b486b912da2a4c0c7845b1512101c281847d834e223416192ee88b71e740c78fd907f613cc3ed445787f629dc549845712d9113e1fd8a77152625b422784579472095c50d444f95261e741fd8a770c6e113c91d8457149511660fa825088af25b4b07893501e2286a227c0bb031e113c52582df01f20af2227c0bb0c6e25b4b0788451056228c1fd9571151a4fc40d996c1089e0fe425a8592889f29dc54683692682120c545444581f656cc53b83ff152210eea65848d1515108e0c380af228e494c81d87510f9a2a5444193832c25107e548840114ed10760b2958a883733b4b988ceb090233c220cc419250e3e3c2288f9c88333cc479a84371e650efe0c680f91b1d08760ed8d8a82a3006407d913f24ce0464031909b02a1072ea45964283933494780416b9b7e1282006c00d0832028410f86571aee08e43cd82df1d71003620c8657043a00342b283da801b195c00687df281a106432b800d058602841238243043a05ac1ff81c9288e360418583be83930b7c0e4416b8142090c0e58657043a1064a0683c106161934202879b0cda00340508247043e086470e82c3031e52ec11c901f24c65444179816a8833195c3678419080250341e080b08833028410c86571e3e49a435d864d0f360ca435b865304860724367800d0d72091c10f821d08320f5c1db89c30b1a2e2469785010f71106632b86cf0c9a0874a06840501622b3c90643db876e02e62b780b887af010c8fc966e8783426c906439187f21b2c86f43878d760e0e32b8f1e8397511c0e5417f8cb2066c1d180a10c9a08741d583a907fa10041c19609288e35dc123817f05860b8c07c916b056621b41d6877b0e2e1c841e684fd1eb25cac38e87b887070e8c1d580b085eb08e4058421d843a00fc17a83fd288e027489b80890116033caa742f58cae1e6c10e82f504723c7a17ad447072108766bb8657288e0cac10e879b01420bd41c886f51e3e066c0bf8247187600343ef82c3070a0e0ca3d83ff29620efcb69951b294d0bd6050944706560874329879b07560ff42009137075a512c00687df0a020e1c123819b02fe499c17a858d2a221ee48ae43bf8336407ca888e48875b17a46b84393a9d63d121c8c7690d723d1a1c6c1031e750e067de845b215d0dde7ee8fe686e35c14831435d805a53fa1aac18f28ed075e10581d7011a48ba1a7d4c52c550a9e1538a17060a2bb2153c30d2d9909d61868b6284b331f46258c80844746a40e5421ba3ba5542109c019256908260009136838700649374005800a09620cfc00511a9065e00285ce8327001490f416d800a1f020b1c00511a50586002816282a700143db4101800a2342052c73b0ef5025e80684590c2e0824812406b80d6332c54084ef196901aeb7f906d1975015e23e8380801b00340504053821e2aea006c69900321a5c95a800d1b66277c37486530f36090c16f8053006e552ca0b80a480a7277cab882df0f36194c00c82470486087c38a92b512561bf4161805307fa4a9c05c80b7235a03346bb8aaf23863d64598900b2919014e10f8715058600641af80531caa01aca5380572dae1824ae294e9060a285a035d0dd2909015ea5396d7091a01bcb5e961f27c9014e38a8b13014a019420240398d6a192a006d2690ca61e6c34c80190d2e4ad43bd94c9001a17cc10c808d074a48bc058400da58a270c058400b82ea5112002c00d02da015c0028de500160014733800500d5002e005809700ae00147818de500a6)) (q (ReplayFast.packedGroup 6 0x149e18b91d28a434ea4b6242ef85de4f7c20096c485df0bbc04983d716562c9c590848f15fa5b9ca7442efa3f24f7c92c83d705de425c050841b0486040a287c021011a02ca1dfc60110c50ece04c92ce810f483484d83b100b302849068089011621d42b2808700b102660ca8451042101661108099051a0164809409984220a4c8924087a41a028484d83890112022c43a808d041615944e181a3013243bc108803105260a64287806d223643b48938277222e021c1df8e1b07661b0a287c099014208842b289c329b1142ea2388bc8133511c45e920d0112022c43a828d050e02621d9c5fb0f023d8a02cc28d050e01621b0cc53061a2a12064d6772cea032200dc01b0cae1e7420540d9acda40a480984532331006e32b8e9d2e02520c00c92f906c255c400d80d902220b7c136944481b3006432b8e9d2e020d84ab8801b031e426ca4185e10ec6591491d80d902e2262cb4740d98cae3a740c780d92ae2063c0ac94831d3a09b400c970100364be41d984970bca38ecab5951315c51426ab8840a8a0f18b431592f484ab1c1c12a830705d914167a48b0e897704949e644a180ee17c45b84277818a5334146827720a911ce3b8847307f1125e928960708150fc600a83f0807700ec022811a88fb03ec0a8847e88b72bec56f894f15dd115e969941f023508761ce821c809f364c957404d809a013c0b643bf831a0efcb479670872b01fc0409494871f5374321436d96de57cc537435f8d3e1a4c02a42b99dea4b220cad11f032a0ae43df41efa90635b2051c0a322761f1488f8195a0d609ec14990fb246e0842051c59701460e24050820b2c1244f4038845b225a06541ec83dd043e44d489c909703de5b720cac0a307120284105859700e2066c84b96da814701c41c7819b0142082cb04913d0146431c2cb807120d6425c1b687fb10ae0d7c89685471d5e44c473f913482bb05fc1db40a381460574b04913c814744d415c80a3227a08842f340a3a26a06540ed859700e2028c0508457041644b4b6d96dd07ba44e40f7c0bd1462193a0aec5d702b906561ca839b226207bc896415d9a1e12841a2854d0afe06540ae87ef10ae373c24b415d894215340ed847d0c7a183447388e310ae1ef46e7815d225a0e5425d913088fb398c23e84968977076c2cb80711e4612ea23ec57f03b60e6c763847d230d12ee1c784572db512861ec849788b644b223ec6a90e021a043bf81011c69116e15c91c488af44ec050820b1ee641ac1af83a32e6a44c21c7c3891ee6115c896839b071e44ec006820c88af0e241afc2b906bd0e3e15c838f073644c4b8a913a80c30fec030444f830e02bc9be9338889b00d4aa1443b806600c474c442588963a3202bc3f500ad108e22994548017002c816431385260a5402a42678626099a20fce431c810e7ea238e2885df02c492c8f3a859b36dc42e8d33298a59343ed969883f309440fc824e842308447f682cd24b23ec2166c2111fda068ca1c82cd00a9084610896091fe9084608d821107b2270c7f74211806e4a647f58fd10bb20844a23819b1b023ec41c480351c360c6c03641a183421afa166c67f205907b62d69051085d079e353810082f706d448787590559041639d873d0ef5029e09281ed05dd01b60f3806d14ca0b34548810529d101b60bd82cd03ce286c05386c9073e16ac53b806d08450b6605681b527e25414417406d814e286c1cf85a30b3a16ac0bd824514720b3454881e712da04140368a8d0d5624c403981db0f46292c07993f10a5a20bc41386250c46229448092bf2682442c16c439f92da0b345488189014e04140368e6915190b360f3817b12da286c053806d151a1aac2008a770b5601e43038a65048a28e4166839f15110b361ff817a83cf05ec0368a8d014e122c244841e82f701b454680a702f6029c3648a1b2dea2a4c082806d151a1aac9a3890b121a2424410884b11e2079c532896d092a2a4423e83fb25e22a220f3c1052c1e25b20bdc4851515041605382d5143501b60828a650876029c0bd8a7700da2a44082937114c901b6053810500da2992082c96d02f6029c22b817b14ee029c0828a9103121a7422d8a92820b06440f38a4b0d8a04140bd80a705b64f1c23e913f048a4f520f3c17b14ee029c4b68425059a299450d82450b563b7c03c82cf14722a440da83ff03ce2a244028445a406555a166c17b14ee029c03682cd26e22a42212c17b014e1ab453b8a9308fa1694532806d059a3a54548442387fa16ba0bdc44d02f5029e2228a6514360b4454a84251526108c28a844514ca029c546896d092e216a222cd9f1529109654a8d9f0142111453b842514ca25b42118243143628e403c9170888b113c1fe8a88884b113c5448a65088a10941fe8a76884b108c54a8487084a2a32222c44f151229942118a9505861ec4424882107fa29dc24384451519113e4b6842314ca2a5450d844f14ee05ec54684a1092e53a2250c2c30596553c35d8a4a892f1204545444f815e1e4403c8ee32c02121c21d8a8c88472a5454883eb87d6367c53243eb8846286c1f5849715120b44227449788460fac5468a930f1e25b40c38a1b07ce187c20383c514960b2ca78944d228e21140ed8ea4878b0b7c1e283b50eb9108e50d896d08020ffc53b8a8900f2125c51c824514ca4c643e687d31106) (q (ReplayFast.packedGroup 6 0x1545a691730212472cadc81370e4212849b2460f967a263c1108b2926da10d45a683bb024e2ccc99e83fb0fce2c6444d83530922118a306c0a7131e06049cc8ae71d822cf2303cd1905ae2cea2f9cb2105ae338a188c78f030e380c18889c12d06212403881570fd605042f4c0e30235141e16b8b1c871709a42838f0886df124cae741d9a2a252fa0cfc2bb282d057e0928707033d027e2f4809f0bd646fa04fc09f2176057c2f481d51b12439a0afd3df013e42ec2f49199006e057c083805503b20a34967836f2295057e8dd8397071646fc0af919e8bd7195c2be41d9a6ae036204fd2f90bd255bc87381d9043e027a0ecd1bf05821b3c8a581d9014d17a62f4819b217517a62f4914b022201540d185ea8bd30b0c1da91bf03be17a22f5c111052645e22f4c2c10bcf1b3c05345598ab23d4a2f2c0191afd0c0638383008baf063c29245cfa3ca3be22e4d72f06610546b09844b05c205422a3c0190a8d11b618d846c8b8f19fc2e2cdbf276d170e0f181db0559032647e80c90b9116feb4590428b7b06041df4039962600e22dbc2d70b4e583419c87591b8110d62db8435143e13c45a045b7ad6216f427685b7167516f6b588a250b6f132494b4355a4b63fcc1aa446d8f06237c9ec41b18362050a0a7c8a50faa11b40ad814e8b5f413466845ad89e2423c18a93948b4712249f192b31ad111ee00c847a8b2b52d440441e9817e44ac0f44591a96a242a2c2cdcb06610b9e7e18fad018a3ebc7dc82e70c1d029633d80a484ff161402a80c504fe3f922c2c585220a0a5c04d458584fa57522c0c243081515f62be85cc87a30edca3983d08317062c0c489d485834fa455a8194847b0b0411e44bb860a12ea2bec3b50035143e00a850e86bb00d41ae45718ace4aba12dc61104b5059e33a81668ad318d42a4455babd6102a2a8d19304a1153e33b947e88eb0cbc49f423d847a11d22a5c3d92a6d0eee26d83ba8a5f3514865437f8ac60dfa15dc0f905750fde78e939e877b0e4cb33433784220cdc0ef81d91f550cde7e081d11f99029e59583f7158e0cdc5ac8605014e2c6c5148b3f077a13b498e83172432052222ec91b265d0cde1fb8ac7145226440c08b2b066e091456c93670f9e475c59f83bd09da48d2053ca290a5e0fdc0538b55066e117456c824513222d645638b5d03021ddc2a7452f814e2d5419b81910a4a029c5aa83371656117456c824516b226441fb8ac70c0a28a45a7854f0c3e02bc196874d24f511760538b5508ba10045ac445d844a482c1fbc45d16ba029c5aa83370f4a091c4c88a2916b206043c0831b167e1a7c82780e92a7e015499d8af7169e0904adc813724a24e648f880cf0eea0fdca49445d877a0cdc0538b55145226440c08b2b04822b6405680c10f9e475c59f822109da4db499e8127169d0ef651480e9167d0cde59583bd0a5e029c5aa8a2916160cdc1888ac708ba0ef45ac899104424db45a7854b0fc6220ca3e854f87f62cd22a5c0a716aa28a419b8b0b06222b1c22e822126da2d3c09382ff15ee4dfc26489910e2e0ef45ac933d01c60fec2a896c316690cde5858a2903060ef45ac878f066e21244c888fb09da2cfa22ecb0b077a2d643c78a290306117419b88491656152c26488fb1321152e22e854b14522c6c59f84ed06a64554990940d037d11760538b550a9628a4585831105fe2b1c57b845d04424dfa22ec54b014e2d545148b0b06222b1c17f8af716561c5c58d83bd16b2132427a8b3f169e0d4c09389910a9e4cf407185510fa21f3c3e9889b10f2211c98e960f0bea0b0cb56941b0cfe2d1ca84840f08b9154670580bf15b201c493193d68a9f029c5aa854b14522c2c1888ac705fe2bdc59584c9167e13d45a7899116360d4c1de8b590fc61fa48eb88830fa621f4421947d1c1602fc1ef960f166a2b6403883b9058607d46f087408a970ef4297444fa6be23da1deca29077a2b1c121844f16ba2c2c18a87851322385456c444f96562c2c1de8ac7089e2cd44c88613014e2d541218ad91c161f344418e1326da2d3a227c0a707fe2d521decb0b16562cfc276854b16ba26440538b55077a0ffc59a43bd8622029c5aa9635089e0ef45a783b915ee13d4324454b93222cac0c385eb10920c44299c4f111f5029e2998ac70a2a029c82e8b5d1452264429ed3d927a6055caad88c08a6714cc4c88ad9014e2d7461f8a288a67029c12082430a5d029e5148515014e478c29e8533158e26442a58b0b0a9e4e3c6cb812102ca05bc5a790d91e16180c46088c50586475c3e980bf267a01c4944454f8a96029c127454b932214cc56380a716b228a41208ad92c7e2caa299ca290a66029c5ac8a290a4e264229eca29030a2cfc2718af7014e2d644c892d71182475c92a40a7814e091c5858a29167e138c29e830d109914f605382470a2a14f449282c315d221741d3918b1f6d14f60538247161628a459f84e3257a23143e9853c8a8f0e5492d453d814e091c58589910486382c56c40a794522b1c18b853d169e26445958ac71452139cb178b0b11f6207441d824515b202b40538af7067e592a29ec99116562b1c51484e72c5e2c2c093854706e602b429e454794520c5c563454189ca4c9a29ec24515b114ce2718b3e836306c422f452f96ba28a45ac8b0b132249e4595452b80ee56da294c7872309) (ReplayFast.packedGroup 6 0x17d43f691d70b9a5c0412795710c6e132427a837f18e65ab409396bd281d0cfe07f8657081631d42048389075231dc3c68949128a165c1278b010d9629a41dc84e725ae1f7493f88c1118a17fc039807510f21f4c1ef957d06b6055c054884f124203943d342d98cae0af4624807916010af607f8c7707f6319c30f80af057a29a40c080c10f9a220c1f4947d077231ccb7c8524857b02bc63b861f18f61fb43c0927b14d10aae3a687570c8d09765f686b318f90916049824883d355b4a1a41a58e460d7a0a2c4592d8103fe59080ff193606944f48079028a0b0c1558c5924a2337c078824500de422c3e988c50f9a480c0c480ad1ca6338c212881b19b62ffc24381b527e61d4448741a581fe102c0a282c30556494462c4145855631640788b7501fe326c59089e900f2051404982e12de606940f4414581fe0aac62c825d164203fc64d89e900f20aac62c80f1048a49440378cdf015a06247298ce3084a206c0a242ab964203fc64d80f113d201e45ba82ab19c61e2c16c42ab855603c459080ff193627a403c8b75057a337c3c882d9938201b215ec9e9030e0cbc5ba957107d654ac26485c8855703c459085f30596206c5ff40f185b2316407f89e901e2337c2c08b2101fe326c03c806f22e202b445a84872c02520466d82c3074e2ffa078c2d918b227a40c380ff19362c840788ce30be6374442487d52632334c26689e905b2316407f8c9b164203c42f9818719c6374442487d52632334c2d580790f1654d40d98243055503c603682d918b227a459080ff1936256c19f83c519c2093c203863701760af45ff82cb01e2371215ec79d031e03e416f82bd24750f1659080ff193601e416c8c5907fe195c1218cd300de451cab082c30eba2ffa19fc79d13d20b6462c80ff19362c843c78ce107fe090c669806f2ca655845ff42d981fe326c5908247048227a4670806f00f201b40c094110fb21e045ff833f19c9051666d82d917fd03fe07f8c59078a051467280a119be1e0c12382410835051607f8c59028a338c0bcc2e112e505161e28cdf01fe31644f4817919ca12f4120814516e912f60bc8ce5078a337c3c480ff18b2106c1238b7519ca337c4f48145828a01b220dc06f13d2337c0c48b2119c24d849e9806c82f31b2407f8c5902f2091c4b9824105b644ba0bcc0ff18b205e4049824a82f32c8407f8c5905aa1e6436489e9078a337c0c4818d048a05e4b7984091cd202ec66d883306f237bc36584bd1cc90f1607f8c5913d22c842008ce100da0fec0c08cd3015e187c6cf8ce3268a178a07fc9e901fe17cc1e2840119c25bcca2783fb19a50f161e280ff0be60cbc0649690878b337c07f8ce313d2061c2f98dd1109220843c5832f16420f1467082510e7216dc42d92d70442334c33f841b09924aac9db43c599be03fc67189e9030e17cc6e888490faa183207fc32f16420b4407f82df0d760f1470e954f049e5a4411a8aaf01921c54a0340ff96420b441978bff0a421e4c3078cdf0f622114415853d0afa0ff4128824f2d8203fc0fa8cdb291e30ca2becb2105a2183c66f87b110921f542be89e88c1f0b444f4840107f60fac6708e2f19a514865ff8b2105a227a40c38ce50f0a0ce442288491056222c307840107f63384669944f0a06451c0ed83690a41183e672851119bd18361fe857da7ea334a29ecbff036633e4290d3f12c26336a288d34300d9015e9128b8101da035402b44c385c237a2225d43b24b636f21c5c40b16f6144219ac3b50af90c6618c915a82a30e2c6a94055944e2cf44c781810896029c2618af500aa2d4c27189171182475c9a7405580aa2c2422580a705a6112c053805516121e2c261950b15ea05445a286ab167a12144c78181066a50840dc884916b619fc41f93512c162d32261c151168a112c05386ab167a12144c781810d22130c02a8b09061a0b4c0dc44c38896029c59e869101d205445a28485131e06045a991e309c6245c73d85a311862c24164889b15ce117c19f840d081e130c5a6444b967a05445a2844b16a612042718d9f0a79112e0a88b4508960b0c02a8b090f3a18343078b5b062a2cf458c8483165214841a991528c1f2d1459e8b190906063c2928b290a422d3421691808c1b112c02a8b09078a0b14573444baae205445a28b3d08960654241860d1631112eab884c900aa2c240c78151168a2cf416f8ae701e6183458c848308962d6c2928b4d024e1d3ca4e444b861a03a4225460d80aa2c241868b3d01d213244c783fb16662ca41dd8b4d029213d48eb8b5b1086423a250c1a708f9112e84788490fd605220a8c151018f063c0634151931e060459e8b5309c612845ad844b02a2029c8f189170d2239ec4618b09120a1e640c6833f12ba2b9c1618e8282a3263c0c08b3d16a6138c2508b5b08961ae4306818d02a1183659e84e30a7b2c24186929c88972d4c07d8b3d131e0064246848f1632029cad9844b06f61e4c35c961316662c243bd8369015e1e4430c888889432d4c3c18b3d09c603ec4c78181063612840538fd92c2610341b4853d091a2c64ad98b33015e22249e98757118223a4b13453da48620e49d844a1967a03a418d84e3131e060448b88c123ae05220a2c4e90a7901560508d9f2732183457a80a724a206444c78181167a1a44074860f16b61a7c18d814509de)))) (q (q (ReplayFast.packedGroup 6 0xc840c080e908a90c86b04936d0636333a180c24117690986170925083ab0b0c3c5830f06662114482868b26ba1d5436f84852e2e1bfc2d383010f160c3c1998845120a1a2c9ae87550dbe210c47488250e0a1b2419781d505460a7407482530afa028453f8a7d06c659320eac68b0f160c3c1998845120a4d743aa97170dbe210490187570dfe1b240ea81e1121e0e9c130430193c627743d086292649098655e8a7d146e1b1419040e78d22061c1618dd1108623a44228905104a0a944ac8957162e0c3c03592730e6e0c042b987030e0215342ce85350bbe039c0f083a71501039e151829d01ce0982159c7071dcd09de247806e84e70f041aa426d89ea58da124c181030e298a0b4c0ad015e2eba068c277008f09cc108829304fa414a01ec26d26a634f2010c01f021e008200fc0172ae200f400f80470b0a1022004c0cf001204e200fc01f002e55c41d78169254a5894068416987620ebc1d183da807b007c010811b08f638fa010c01f075e4b44367401f8a12005e0108249002e05a401e401787ae00848fc82df0032005c87a96710a8a14eca7996850a01005e00f801707ae05940c782b30a01007e00b83d7004209248fc819b05be0b84b0482c3099209a41358e211e12007c2a194f30226063c714858d2a2212748bc42b385c256c49c78250802f118400b82b288c31e6c01083d705be533a159d3df0f360f5c010824905be197c8fc91e708c2481437a926307fa100429c82b31cf2597a010c01907ae16041e8800d00410f4637486ef0ade04143368d630fbe1522076c55d0ab100861eb91f9235600848cb403d82e24cb41d8803d170d0346b2b840b07624cb2010d6090032011c088810f021220a4961885301da48941d18539004203442d283fb07a259a4b4a84fe8b4b10245b8965e8b0b44cc5c04581a3f250e495241f7a44a498a00ac021002a02cc0fb82508afb298c5428a5328022a1a2b3c76d0329158e85490a28ac32e0c06243e987d23e5c79884531f210fa61448a8e87030fa41c0908c83a307447af453da51a531a290c58d01890ac61589670899b138c07f44998732371ca35849886970d2c32144bda95a325a24ecf5d00aa1804aba8603161911662d285a9014d10ee1859269181910960248f3a88371d7435d800727fd092602391f0840f023410c94910492081c19e877a84e30abc19d833d04e10fae259817c87d30a247da845321290e462c695d286c707d477e409ba1fe1f2404d82971fb50d7e8648f04864f195c911840b08120ea456742e98be24fda0a0c60109ca1f72033d56d1255001e17482e5000e17ac08d400780ce0d7c174836300320b942b19465041a001c0a0832686bf0ba42f5406785d2195c033856328ca3a74193c40b07ee55c217dd0d3219e10dc86842ed8b720f3a174c4bf20e60b9637886571b910aa63d09292853f1e2436e92b30a3909be0c3818312ed095e057861f215a4c6a12ac43b1f6907c69c086f8837b18843c38646812f3dac149827b042248dc7b24025a3b2009406a8096805306f429d802903e235dc13741f18ac236fc99f94472abd06f62b38d9304725112014c5890e2e158429c8d8522b21734a1a96ad075214e401484092e160e420a0c0192a8e2002072d22b1ac9001e2a185450a7635fc2e5400382f2367c0018c3715465b8463a8da7108220d442487eb024a27d40c38147099206f468d8007181212ec0f887570bea23da003cda7108220d442487eb024a061c0a080e50faa257c4b0881b0ada082c12982ed05d21c3400341f18f26586c25d41bd824a379c12a82530379001e3c794131c2a02fc05480ab03e2001c3d941bd8ada30220d4c25305f5028e38d9268800705e46cf89f5154631d40c3830d262221243ea80bf04ae27d400c8d9f02f2000c03781a9015e33f419f8d0718ea061c551830d2622211441588250146302416293f1037706cc0a241a998ea05e4551830d2825028e038830d0712257c4b086c928d215b416f8d1b04a6046c59d80e305a20a6c051829f0352078424e868725fe5c4c453400395460e241728c750f1e27d40c386c90c4202b4b41830d1c2e4c447258849108215343ea9203000622d4193890e8007061c725854d015a18843c782c5270e39645c585d903b606f40dd80030b61095e65a81791b3e31d43c789f5030e2cec12b85a9270a01e40378cfd028a06cc168953482f30d7c6cf80a11a3a0d7c1548d1f11421a7c1208aa506360d7c0c6805505aa05e416d912682f301bc552831b02f20154605805b036a30e409b8dad21ad0aa668e817906be27dc38a82412c1201bc9b6924f015a345c26488c882f30d7c02a89f7154a0604688812707d205e468e82d5014203fc4b984db04820b6c0378c0b015a06d435680c106e61f443e7882b23ae0aa413e933c82f30fa40bc835e87d334441af83e909f6367c5528d1f09ba0c6c450869f22e50fa61af87a509fe4a4a1e2c4ff2ae10e9e0c0858486bf27dc552818118ee0c3402a82d1066221243f583c51a3e0e9c0c7835e874f2a9468b83a718ee345caf28054878b015463b83c513ee2a940c0830d05a217221e2caa509e203fa1d3c4e701fd0dfe27391d486bf2a944fb92970a4a1324ab18d10867f03ecad942d984a607ac94a42bd9396195c63b89470b2e0cfc15e82d9080e29a405f838f0f9e) (ReplayFast.packedGroup 6 0x234083876f023a067ca8a886c823b194c31d953b066e1744297803308a2182a078c15d01cf511c6c0935705ea02840738247001a511c6c093030235039ea238795001a360407380f10e2a4d5c1c580b1023a1b147a3830a81e30284123821f001a039c12180b9099203c40b9836d02fe072416a8b07037226020e4cc8f037227520b9c2d105a6029a078c0a1048e00345bd80e7048602e426480f106da05fc0e48981139e27444ea85ab092635d473881730d4e1bf20e4c0e7001a028412380b90992090c078817f06da087c5bd81b9174a2c1c6428c8f015a01e409385ab06e63ddc7a696d7023a08e4aac96d4837306e4053836f159906e603c80bf0f9a1f4c45688c50a32147424984870e9a322412c812709520e34206867882ff29cc50b8a6f12d2124c0b4c079039103c630180f1144a28fc4ba8ab300f25772078c6032be60c3419888490fd623ec0a381271405039ea238d810142090c05c84c901ce00340e3824717ce549408e81b88173194c1e7871503e2231c0df879529f619b49c08d77288e028410f820d02fe02e471f8087020e4f1c7308433214a03c205cc653288e0754106817f037e02e40b480b0841b194ca238169037e50346c080b083ab05a432981bf079e00641769547281a360410641698ca653ec0df80a10486511c6bb800d079e1c5c3ca866d270204742af9650823b024c17140e781ce05a408e41b9884a02c20b4c3ff012627146228c470126092453193930f9e475c0b48c4909da03a41dd8149189a237451641698126298c62a901f09e205240748c48823b024c0738c4f14c604743e988c5037219540b441b98d760b7c1c14169a8e2440208ec0e714c6313c4e28c452afa055c0568b9f023a195497e824314590476121881a81cf047416182df01ce1e840b4898312d627644f28183061a06e44f384f103aa276a0dcc27313b6277434881b882d3039c1ff87a1023a0b7c161832f030e05a413983670f160c041b095e884e7063c166929682d3039c197811d203e0b0c0c3833110920ffc3ea80a1048605a2073c11d05be0e1c4f08cc904e6039c6654273823a0b7c1c38cb50f2a0e1c4f08cc9023a0b0c540832f0caa459476b8cbd19861b1438a877b0c560e7c65640e781ce32d208ec32f023a1b24759878b075e0e1c493933f080a06cc12981871ba22104901883504e62a042188cad015e4ba4b4183a28863061c3158ca10862055c2d68ccb0f2a1bf43bd8c2f0dfe0bfc58843a387462db208ec3af070e0e0c07c811d1991101607c811d13c10ebe19786bb1d661b141d783ff0acd0ebe07c8405023b063c1aa811c870f0e1c30184c9075e0cbc329845329f61e5428a86fd0ef6437438a96a72949114e1c3860309920ebc3299380870f0cbc16183871d650ebe0068515065e3acc0358602873f0cbc75980af030e0ce458b8a812d062db41cf83a384862eca1cfc8412406212444590a12aae0da46db8bf686cf061c1978eb3067221243ea83672726329a1b3c187065e3acc19c88490faa0c041b3939319510d9e0c38339109220fc329848529a219fc23b951f09a60d9c6158915193d0d9e41f87d506ce29e453f8e0f14a50d9e0c393931b0e30b2180d393195d06e63558485037105a60b480c085b3001c34d42238446367c1118a8313c6314416c8ccf06ce21a4424853319450b6662882d9044655c427a8cc5150605e402a82d11dad0b661118d9f06023142111ca8304460b646284223999a088c16a80548447088c1cf8973199d0e7e1119251199a05e45418cc7091e4d6a16cc2d91945088e541839f061a314419d830518620c6c66796091c4e088c113c67305b652c4a4194ba84470e7c1868c5101420c6c6679609060a30c471382e502f256e494a82170446339c8748d9f199a089c2478b8c844701541cf830d18a20c6c6679609060a30c471382e50e2e0284120879902f2044491282231b3e1824666822727f90e7e0bc80e908a90d9e6cf969e843b5bf43b241ed8c0a3a3a044c0892c12420a044d357075e003c2a683a320ee50e4842800f20fa4f7c7a191c50a6e0224062902d043a0a1481b839f20a902261b3943914c24214007907d27be3d0c911808b0112033c83090c10da607b4232928520f5003e229962522da12748918453146203148ab8451033642042848f872956003c86a96d5288e35dc6fd4453893a448c229845584720312229d60922ea11548ab829122da50e48bb845301fd1156b049175052203fc26d84550189136e24e82392245127629a849d0586046c26d941f22ed14d624e80c5051a420224ec509058658248ba819b2182420494d89b70a6a455cae587fb10ae12742304535a5a21182284c19b27be016484044db818a066c14c9080893b50e48ab8a31020e458c7c394a71d5d1186b3085e6840f08b482f820688ab11448b643d7962e2beca9692d526b10e9e88480d086ab10041e043338032476a190c98126b22632180ca83198e0c349ac84e302f10b6602a89e32912333416b82d902ae10c216cc17909da5272113cccd13c6331458c8321199e2a0c65192510482060418084db05862ed4056939902f22fe40749363036a4cf461887e70fc620ac90194ed05b2089a190ccc5150633344f1830103021c143bf933702f10c060938cc506020494ade8c3086030c044f180ad02f2)) (q (ReplayFast.packedGroup 6 0x162c727866300cd00666cf8018808f0b9419a811a80770dec4e740198d2e1a6400c821306bd00666cf873b0f261dec35b8db324761a5c34c80a1025e006401d804680331cec6d987930d3202840fe877b0d6e1a5c35c8119002e0724400873f250a48940868019228a0ca200cc73b0f261dec35c86b7100236cc39f90dd003210ea086c10d02b24c34911411982ca05bc0b8811902b2496a068c6990f26367c0bf812101a2051c53496bd062e07f413a40d1835e07fc34c817f0f2604843bd8d9f1df61adc4008db324761a5c571832f0992046c01d80d103ae04bc5be432f8d722b8c8928195001e132436480e3072a4a14912801721f2447415f926d2232304489b83fd02f2000c31f884d222a0d9c5344329869a597a15fc3891e8e574a0d7cd9f02fe3bec1ae403b807606ba0ffc7930d3205fc0908d9f1df61dec0e48db3031e0afc0ff4147880607f40504121ac1205fc3c995231b3e1a5c34c821302f20ca419781210006474c88a4121865e0ca46cf86970d32070c109817900de067c09089cb18ce060405680c106e61f34092812711063084639930109ea34da090c32f06521a5c34c81c3042605e4037819f2626212442087eb24060fc44f78d2303d6060c0a38421024249d44df43f1865e0ca434b8699042605e4b979312865f0ca46cf86970d32084c0bc819f12de29a44188a9886531a5c34c821302f2070c037819f1b3e0ca44b78a691532061c3c7924b1546202c162839714990ca66cf86970d32070c109817900de067cb04830d1396319c194832f00050ca64e5936d01fe31ccb61830883fb48ec3bd832903fa0722197d24d2c3905fe38b8d9f02fe100cb5e417f9b3e05fc197883b0e2a0fc44e58c752a4e23ec53443f19b3e05fc41a8841065e0c84985851306610cbe39d957082ff367c38a87170dfe0fc4197817e87e35af46108c7307e21ea48868bea865f0cbc39d957106421c5438b86ff05860b7c02c8179000653c44248841104220d4197832107ee100e17e8ddc87ef1e3428e878d07ee0fc460384d114990fde52b8f0b18690fc625d93cf154105fe3b4879302fd0f4616183cfac8202fa1d7c7890b450eb604496f6874b58cc1b0430983024e4a159c3090565019e34c8066874758243d5439fac12493a04fc09f1f510e5e16f841a800b1abc002439581a6443a1c6c3091db50e2eb0496d082a30544597414b8296172a1c3c38908050e0e007839b0061036e93080da86db0ee4252421b843655f2190d5f316de0c841b6437b881e27321b7d141145e46f436a91b086cf24840ab91d486c3022483a435f8386093a1aec7930e8d0d66346890b12360cde2b9927284d7046c01083b684d309a467d826a80331a5c34c801900ce0fdc608830a8657021c558837101fd023e04788c7162602749d286e9057d00068a28001076d0c860c38974860301642a842ff95620bfc20c4255889a0d7412a42ff83c2074c50742f584f63f6a107cee9119d07a65278ab9041e297200cc01903d10bb600c972085b300641e840678032019a051c01901450b4e00c8568857f00641f842b580320e52147c019292903f600c80fc851b0064b7642838032342a139c0191ead096600c9330841b006438d4207803258e20f8c0192b55075600c959c83a300641bd41c9803253220dcc0192ad9067e00c8632804f0064013417f800e1bea0aecd390053001c014412b825615542218f3b000e41a4a70402380462e9a095cf3b000e04ac7bd81d11ea104ae866835e81e30b6415f40b98cbe022c3b586312ce613fc1b18520811736cc08284b109fd00d602291f0806302e401a8f7d00863e0c045800f0062029c36891e71f1502e601a8f7d03363d0c04590c1287208e47c58299018900d67c196091f12028410c8f610bb2082c045800f03363d0c2a9803106a200d41cb80f11f0202e47c283dd0d860d6470d863b0e4e19447c583b7025635c2078c00f072e00d41a885d907b203c41ba86c32a22089431d86511caa0eda05cc08b001e3e0c1cb80a10432082c0cd8f431462023c1e980c501ce02e42288f6b1f164b3c14095111ece19cc15795ac81730a647a14031833602e404580191e8600c4a888239018a0a641408f8b1ece1bbc3748673055e364c23586a280633d0cb048031018a0cac58a8a311f0258247c4800d0116003c7c180f100423df2078c3d9072e53ba018cf43017258247c486c90116003c018815d041603c458a8f55074a15fc7be8f83294e114470f86051a2905760458f8302fe022c00796091f1215343648f4320961fdc3de842f1efe00c415a85b11eaa0574ad38f6082ff0e249ab94a682bb022c00780b92c123e242a686c91e86412c3fb87bd085e3dfc3fa92150afe3d5414c8e5519f23e2c11286bb0dde23940ae40b981161b3c05c8f43043e02e43dd8f4281733dac25f80e6811702e43e28f4305ca3e2c14c80c5050600fc04540b98f8a3d0c7b5828f017105761d68f80823b0a0406240f1840e3cf2073c28d018902e60038f8a811747c47b340598cae016420080e680b3194c3ca80b900b250e4b4d405981ce0ff40508243017213240788059241a0d54046808b048e49d400680a72d5e2dbc3c4851d118a1f4c975896312fe260417f832080b303c401b819b0f2a039c1c480a10486082c3918d77288e15944e1920d00b2) (q (ReplayFast.packedGroup 6 0x16ac06ac40f085a37a48d340cf8012022c13680cf18c201fc622806d0bf62bf44e3842928222e846cb8250819f04dc39089c715fa01fc62280790116063c0048c5b0f4237b40db83ff18ae0dac1aa8f9880ff022c1fd800918b6033c63186ab00fe5bbc57e808b080231842d3842901fe121436d890911e24bc462b40cf80fe3194045839717d20c8c4e383fb18ae02bc0048c5b01e601b42fd840118c2187c359842902be3074ab884ff0a56472a03fc00918b6022c03f80fe81731dfc38284dd0e6624644898905020218f436e400981720024045818f019e1e8416682a8819f002405c86c50116063c23e8c4515fa0e5c63182c324ce271c03c806d0bf631843c392e72822315c5d080cf0366165433340cf828a039205cc0090116271c1fd8db718ae0da405c8c630802318457e8ed30a0502e600483970115026e3e887cd1056480c0bd4009811603fc0c7809b0f3a55c4b098fd9001234cc06a409b95fa03fc05c82e3011637840388355066a1a6c63184910136311205cc0ff15fa2fa404582c7032a0b8cab8800909e6035204dc08b00da17ec4e3840107f631849738c568117271c62f80e101160ff462b809b18c64224a7a80dc81370034045c40901c2022c631833f18b6317c4e38c610f1a062404d851f118620ac05c8ba1019e0b7c5f480f30241033e03680b9174204ac36583b90116318c31b8c5f138e0384630878d0312026c28f88c511e2033c08d826b01c6165c2e085bb055612ac62e83c90bca2f8c1b3412b81c2022c631833f18b6317c4e38c610f1a062404d851f1186228c067836926822fa416f856d023600d457e83a9212d022e364809b18c2271c62f80ff15fa169caa4808b2ddd026eb72840901c2026c62f412195fa1acc163948f055a06ec60e40e1988a271c070801918ca317c03693d3118a1f4c7e48afc81c3317c4e38c4518c6124c0b48afc81bb271c62f81892412473c630805918c902e663089c7015a317c3c680b923a9026e19f809a819f317c6308071138e49fc05cc06d099a317a04dcc5b090203fa045c9c71e0223144788afd0e4625044a18c610b4e178ca8c95490c36187434786832bce197203fc06d031e149462e8127252e13242fd840f001203a463184850d2206c2004c79d0802063cab88009013601fcb098fd90d72069c0978ef90966033c11b824e80ff022cab8807f0171022e0c7922508f501feab8809b09ea005c1cb840101ba1f7c6ab824f00fe465400a920c80ff01fc04081d5072e55c40888f4f0dd208dc117806101160bac07040dd8aca1b3a04dc0d52ae1002600484010f3a0fecab88017072e58241d485c10b76584c1279441000e026c06ac01909fd026e04d818f09ea07c406e80d501d2048453840dd93ae26c406e89d281ab132406a8a71192a31ac18d92e30611035609080d518de0c6c3c086010a661172090ca75148e03763498601058e46bc04f914b0336037411e8fe881ab060418480d10fa2320c5f9882b058e523c6cb8c288137260457f8055142e02bc30f818101d224f41dd8c131609002604d879d0802063cab8824f0012584c07d8fd90d720ea477c80d50dea08dc1f593168013026c912879d15fa0e5c5f482c72ae2005c11c812101721b3c7288e37001257f45c44121a44a0e5c1da92ad000e557c964812b02ce4ffa05cc0170f3a0fec1db9145226e14dc2a193f90b15026e1fd840115fa0e5c5f482c718ae3184ab8801700da03a44e38211025e316c0909441025e005c1cb879d07f6100412781470136002417286e90172148427f83b703ea4c1c15a872124ca04cc735409bad6e0a2404d414788020fec097818f08f60eaca5980b7265a1542090c0f3024104beb0983ab2e21048603680e9058e084423286b30242001cb5b8c42824301b40c090270242221c446882b0fae170c92941218a060da42b283b6823319ac90487591ee90436057832c81a302bc8e0406389121aac9d1815b043500e69598a7a803300640049609074605aa00cc0090f260e2c00496092cba1c4c3889351031e367c21591ab051a094412784071fb20cd40ae96c10b261b2c6dc81f71d5500260038d9f003255c4004805908110026b0480190f261d1c93487150ed21e4c16f800916260192004c1b90072002499683008013016400c87932c12018c08782e105be53ec3a380d10e2e1c54ad88015021a02ec004410d80b20064ab8840881a348940e38233157500e6b04801929f600e2033c113003d00e6a198793000e018c16f8db30e2e354c38a8111283e1ba4b04801901a2019ca4182e128ba40cc805803914a9019e00c80d103a246b4819900b19cd018eb0480190d2e1a649c096808033016434b86990032070cad880072329006603387930e76018c6d9877b0d721adc40080190812148c00b81190001019e031873b1b661a643c9877b03921ae400c869707f613e41e4806702321302033d2850235018e34c873b0f261dec0e486b91b6648ec00c86970756018c20484f90c5e0f24942816725420fe2031c4f524a2510412781f904b61994a3040198e76101c0dc8801281a1e4c3bd86b90032018c6d9923b0d2e1a646cf845700ce046c86080a10d4a07f422d40678e76101c0dc8d9f0d321e4c3bd81c90d6e36cc91d81ef00ce4a3cb4783f905d2093a031c2bf2ba6018ca5340678f26) (ReplayFast.packedGroup 6 0xf3c2838cd0879f10b462a89e70446583c42487d50866107c66580e5079d10ce21d84331bd210b480f800e887710cc6688d59044510ce2168c5513ce0b0c20f8ccb150e0604ab884c9203e1722218c225037510b61118b1d085a0b0c16d82e117fa33443b386ad0b4e4d2c36e843112021b1c5db443184462c7421682e119a2169c2618a870482003c18b8b72885b107c9288cca883f14540bd42cb85962c72188c9830b4e2792162c019058a32cc20f8b0d14560b14216805513260c44564878d064214749ac9541249a151c05193d715b50b1620f8055072e0fec00c8b0d13262cdc57582c5101510b600c8b56883f10b420f8a16885b10b49a18981085f11b403f442d885a2c1c20fc42d083e1444593441f885a0c843918055086a1804227841f2a8206ec2a380a327ad10b602a83fb085a2c7c50e898724f22bfa216c72300aa1e0430f824d2e4e10b41dd80af2671093602a861f0f02260450b807f015e0604126442d80aa3bbc99a89628857116402a442995de0c1450c409980da03a407f400d801a0262042c00d010907a600681e8870f00341c34427801a52da06ac00d01a9019e0068066884b00349634047801a011a135c00d04d5008e006802284470034111421d801a0872010c00d0041007e006801e802b003400a426f801a09ba0bcc00d02f1000e0068002828b00340a24055801a0152210c00d0b5d0b4e00682d288330034282440b801a56c2204c00d0fd9101e0068570880b003450a4401801a10fa1ffc00d1a990ff6006855087f3003436b43f7801a478a1f8c00d0c710fbe0068b8c87db003465b43eb801a2af21edc00d12390f66006892c8793003437943c3801a2b121ddc00d2ac90ec6006855a87570034686437b801a10f21b7c00d08e90dae006937a86bf0034b87435d801a3a721aac00d1bf10d360068cdc866f00346774335801a3102197c00d2a790cb60068d08865300342c14301801a5482177c00d29310ba6006919a859b003476542c1801a2e9a15fc00d18d50ad60068c028567003467f42a9801a30f214bc00d181d0a3600689d2851300345384275801a2fba139c00d192509b60068c8c84d30034612425b801a318212cc00d190d09460068bdc849f0034504424b801a282a123c00d135509160068be484870034693423d801a2f5a117c00d1481084e0068b9683ff003460a41fd801a31fa0fcc00d080d07de0068bbe83e3003467a41d7801a32520eac00d1a5107460068d008393003460b41c7801a2f7a0dcc00d1a61023e0dc852309ea1cf404741b9801a10241f6840b000e06e20ddc00d049d06e64e183da836f003412841b1801a0fbc8d2883c835f1ca400741a79c4e1e6416d8d52809f003402741a1801a39ca0bfc00d043e093c19d932d001505ee006840a82d70abc134415d801a1022083c557245223e207ec23301f9037613982590a8a0682058c0b11eb5030e088810681631ca48218f2b0b7d027606e811a81272a6c5338a9d1d9e2a6202cc4e723bd00de05580c2801b02c401b800d21360272006c00d012602c40ae80590762066c0588087138601c432980331cc25b9a02cc0b106aa01620aec5650161040e778885c80b3016428040c98062078400740b1801a057405880932606040c02c80a1019214040b596e32bde527c2478691236905ae06291730532087c83f415d847202c2081c059001a1a7a058c00d014202c4177815d0cae040c123821f04320164b12869f0ca605ac8609097293e0b0436c829082d7029c23084352a824eac1b7415d816210049ab41038cae05ac058821f048601649ab8401032a040c0ae892482d7046c058821f00b23cec053935725a21004659850106dd041e2b2902c81331734496800e810b09446cb824e8067025c01986530c7600dcaa5817b02d60d4404380a11386041c838906720ca082c04c854a806705ac1a8817b02fe58248498097081610241c483e7020e084404c803306b6213c90d920d010e270c6a8808520e2419c1b890ef078505fe04b83c12c120e240b58107010e02844e18d51042241c48339045041600cc1ba8225084d05ee285809682e30914125416b82ce025c0cd808720c505a606e941a82cf4f7c04bc1671eda025c92c8f4082cf059cb048f7882cf05a45188f6f07b20d440b34169842205a47bd82970061059e07f8f6d02ce3dc421b819482cf357c0b34169842250747a082930061059e04c8f6c82bb03242808f4a828f1dfc2d381470eb21d5caae86dc82b316cc0978b24828f1dfc32388ef11da241447483368287489c0184133822200c2095c18f0ebe17b40959292825f0bacadc412b89462dc4ae0817c82431fac0a140e584720372070d5710f3a534c2e78f1881bb063c0838ff3157503560a2824e819f112c2c3858f0df500264e3808b0012316c57e806d0bf601fc6228079019e307406a8019072e31945f480f301fe06dc44f8c5707fe10a4a9f40d58012316c03f8c4518c6122c57e85ab0116063c06e87970a4a03fc06a8c5c81bb03fc0048c5b00fe3114631848b0d562bf42d580cf183a01b463296ef0efe240c15940cf80fe3114045806d15fa002462d80cf18ba037463280e12ae2318c2d586ab09161dfc07f96ef1c0e22c436d40e1819e13fc06ec0cf18ba2bf403f8c450116063c0048c5b0f2e0064631948701fe))))) (q (q (q (ReplayFast.packedGroup 6 0x26040418019085e2c32041cb0700022c3404183fb0405020e0418b03014e2c1c1cb8add0d6603ccab884c900022c344c08a17030201546878abf01aa2bf407286010ff20efc57681f5028a0dec0d983b907c621ec440882b0fae0f4415640d595f6260402a8aff079e0872041c0a70d7203ecb098fd904022c1c000818f072e007c250865f042a2bec27980e10866066c04180d51cbe4c5c9cd421580022c341bc8203849a2bfa100c0a72c260da44c080550a2a1e340c4820106f22bfc057861f11120064659420184022bec2468b008403029cb0983691fb21ae44c080550402225c44d88831186140caa88aff160e0fec9dc80010f3a063cab88afb08fa3be406a94048403029c7ec840d04022c1c50b8001161a4ec45804201814e584c1b4898100aa554445f88830a062bfc19f841e83e74c14aa841cf800205ea0e4c6c903e506e6a8783130ac106c629988f512364c3a0bfc3fb0595056697688f4828f07d4b5f412f8636003a077c4f709920b6c0c0826100020b0c07783fb01a2015405380b9165a2cdc18481470f9a220ca3e930116a20ee409740b980aa0b6c0c88ae1163e02bc30f93c100b62b0c16d805503222b8435683230d1a0c6c161824102fe2b440d880b9164a15e40ac41b18f0e36a4922941483230c6c47d8601123636a20bfc05515964da4578414780022bac57c8ec11681034627b84c901a2067427b84c901a200040aa814702fe052447d88f52a3218140c8417f828e000466c92f111f623d20aac4f70992034427b84c9000223ec417817f03a20ad41ac86ad0b86056c0aa837282ff13dc264817e833b000418d819d03920744050830904821f3422281c6833b0c5c18d8149032330145bc881704822f1a0a4c30924ee4bc2068c2610002034418d83171a0630640dc8b8f048202bc184953317c103460c082610002034468193930f9e475c0a480e91a41034613080d1056605fe18487cf23ae0524074817881a309840688cd7180202bc30f93c116ee09045e088db11f62072068c78103020984300936911f603445e288151236090410a932f16fd03be27b84c905b606441308001058601c40728117008203bc0bf8223085a0c6c0ce8147194a2fec660860111f61acc41788f50b86190a0a3c68d028d067618d8419014e36a447d891a82ff01c42618261000201e4053869f26e64d5c7d04175a4d2001c2f0403780e600da0a8c5990c3a51ba094c6ad059e169c9a340b38baa1c14384865c814b103c2344011868a02941e38011243647bc42787ef082e0d6a052c347109e0d6c20a84132521025600c96e2810327f44f640618066025a028c5db254a1dd2000c4bf0001011e0e080510f85009e6cf8de880034a5c291809500024f7c08b80f701f250e4b049435238a04a429b81cd0a1d000604a8019252e13d42918797000207e431b80bb0fb6009c08d9405022e03e405280191bd21e5c94b852302ea247c1ec827e804f025494b85230f2e00040fc80bb0c6e350400581f90c6e023c08283cb0279000604a8019252e582427a85230f2e11ec0cd804700c2376c000819d0102009c0a880a1048235dc6a88565027a4c5c059947906561dc41ea40b39d5202ca013c73b00320d3c3b78201051e0bdc6f781f50666009c0be826304763ce20a8c0c7252e13d40cd8061003200044f8808715610186b04819b0f2e5ab4a1a8d7710da5112023d297011e06c46df806080034a5c9318523280a376c0238000812b066c00c8797012a0544a0693a51bb615bc1fd82d282a302543cb9609286a4f7c08d817f0141025694b96090a461e5c04a80470a165ab408b80f902a10256b048797039e0ac404a80c707824a5c39d80190f2e0fec1f882031e710ac694b96090f2e00646ed96ad0a460544101d399037505460a89444839f006494b8523265a498ca3b81cf0a86376ca5d9444839f4a5c291811701ee501427a932d1a5a498ca3b811b2c1200643cb80950002073c0a6838525060c2c101842904cf003c21380c48407088c17f8bf483e716ac215419f868611ba0a6c177056104f665c920c8117037c647808b192e29cc09e87e5184d04f60a6808b027905361398ba90116325c4ea80df191e29cc27486cc826f21440a6408b81be323c4ea8273011629ccb1f84e71752067c09b938f0a4e2d9a0cfc2730f1a275461394b92c21037e5398c6301be309c13989d50b7a175c64b40df84e6037c64b8c63026e1c844ea813d17521884056964711d6480c9d0822881bf04dc39095c30f2e13d426280a126fe4a0c93a86110c2a19f406f80770e8a067c21c8202827b318c13984bd1b2e2d9c1398c970f022754539826709e214cc47a891b276a15aa09dc6212bbd04e61a88a3106e100ce0cd8071006501f636480190b1a367c52f407b841606da026c8f310b21f2c09e813b00fa013403d412b859610042d58420802b0b2c0f9801503f2035608582e1031e007c3ce83970a1603541c8840b028a1b2c095892281ab426ca4182e12ae21e741cb83f319f2198c1fa877b1e9e12e406a8138802b07cc170818f003e55c41cb82cb086603940fc8117265a03dc2058637002a3c941fe40158c6e0c2c365955f126e00541e9443381f60384b8841f3813a520c6b6818f03e50f3e24189968597107c665842d18aa0f3c219839705962ff2219c42d18aa) (ReplayFast.packedGroup 6 0x22c63e82e90b4e02ca05dc2e90b4e23bc48280b385aa37ca049c9d1029231a2045c063003a323c4e880ab00ee00ac04588ef11ea2414445812917da54c46db94a918d1022e03b8063003a323c01580ab2c124bc4a8c852918d22e949db83790d9601fc3b087690c0232441c5808f0e8d018e055878d00ee00ac031808b13aa062c63c8c8909964b5c45f9361110622b45d4809301663204207848108d20da405a8c6d0d960ee42538a72816b132ca7a92d681672754a988db7295231b2049c02b015601dc0318c7903161e344ea808b1912132c96b93611752024c2cd85a1118a23c445f88ad1106230c451895312a201ec5f8832301c2320407d80b518da187c281947d06d211fc9f580b303cd02d60458c8900ee02ec9db8531016a1d8423987db0e0a1c3c2c98165192e49d4613409393aa022c64484cb25ae231447888bf115a230c4518441055631b405d809317e202d464080e18902551205ad3b70a6211cc206836c8127022c64495311902135c5394063815600ac2d380631396123c0498517118624140e5848f0b4e1e343ac82d50dc5024e271896880c7002403184df09ce29a2031c189015600ac2d392410fba23142ff85f90fa600dc01580ab0b4e1f74220818900ee58240318e690232037c247867f0812319c2e28c7080c702ac015927f00e21e3403b801d0586018c247811b016a29a2031c5a72a920b3c161927f00e21e3407085a72892187422081890712024c4978a69148e1a0ca98834300c629aa070c5e906cd00a601488cc81bf169ca248759053d02d6071836680b3062402c40ab851200ac00e826d04e60ba40bc84e3051a123c78088c3120a226c0c482d501d21a4472e845f0dbe07f420686a724cd020e247813f256101de0bd801d8056000400e8077010602ac2d4807913ae272c05a8de913aa124473b40d99b2e06ea05ac0770002020c01580ab00f2275c4e5818f00e200743ce801f016a06ea055c18f010601c403b801d000227141658a63189202ac3ce801f001202d49b48b9e816b063c00480e503f21804b88932d2c1218dc09b40ab800200741658c4914c613bc4e2807718a606440044083805601dc05585a9003a002400082cb0c0227143c0808304924c24623807b16c2165c62484eb14c602fc9b485bd0f9e1f545cf8c1b10f223a447a81f507c619141dc87570e8202d439740ab803a01dc00480010156271406a82ca815701dc00480ab00020d4c06c80d518f50366055800906a6272a06ac601071d020e04180e5003a0f246f48f9f031e5014a4340ab815600749ab40ab810601dc00e8001005602ac7c985a9059658247ca80cb8c020022055c08301ca001c1f482bc810b06dc78a81ba810700741e040778106096c00e822302f20d4c03b8259051a00ac03c818f09e6007c0fe848307823e42041c00103ae096c0bc84eb003a088c1a9828d005601e413983c90efe1a2c24883a110ce21ac44c890908c64274a0480e30586506c0fe407782f2127c00083c50002075c26a849f003a088c13983c9092237a40008df4803b0074004405f8c3e140c82491fe803b017c00e8001005613641fd808500ee02ac64b8c8913aa020c63640ab81961804a8c88ed11d236a2042c28d0512075c15f825924ba22cc3e9830880ef0a2453a8a6701aa29b202fc001003a0f12011c5c1040e070c9a4401d818e000404280e101be0e5c1fd801d13ae27344e489b10f02180430f83230d66065c38381b7015606ea00ec0e101be0fec1cb8085000200ac00e81ed0c0229d46418c6f17e606040578309064603cc0b687cd024a480c61496b31b2e008a00ec0e101be063c3ce960900560074086807701b2066c285805f0aca394429740d9872e063c00f80d902ee03dc49483fc821b05bc098813505da0366b8f8239259101deb0480e1037608dc3b5877101be063c00f84c702fa39b407b813d0a7619c41a483f9057a08e406c401dac1203840dd80df0f3a0fecab88397031e007c25b84af096a01dc034810d0ee208dc95c817d003a04f41a48007235e0af209ec50b02163e8a086c01f0ef608fc1048177027a0edc3758ff281c3021400083fb0f0e00ac2d381b703760384065860109e2190c47688e90e6a365c4de8149183d03863c385a714ea29ac5338a690d564bc4242868b29f9032e4eb814918dd021600081d7051213c4146818103fa05e4065808b0efe1a2c1c6808504d1032e1468289030200ac1cb83fb04ea0afc19180f3015e0c240b687cd024a480c13496b30582365c0db40ab9b2e26f2015c02b160e000458681b702b201544c08a1715fa16f43fc8aed1b2e2c14382810d01c1020e382810c805700ac21a80088057285c0158aed060a07ca015c05513024b5c46288f11182475c0ac838901061e1c49c893b039e472c5828151024e2bf4b84837f267a00ac05580a9040235ec065853e840300ac384870b0556167c3f841f380aa26040f98aed010a2c1410092d71182475cab18a16840307cc5768085160a134450b41f380aa020c3c38981142e049497e8008839f07ac0db8083130201540fa8acd2e4607ca0acc159039e2c320acd60902b2015457d80830d920f246f48afd0c0246dc24580c716050566583805501061b241e48afb09262604b51954881c30fec57f40d582b25402041c0d5083e020a06aca17014e)) (q (ReplayFast.packedGroup 6 0x202015c1c9071237a40974023800a00440e48001071237a40118b41209e1a7c24891b88047008c0e4812e8047072400080a112c628ac1208a11037a1a3405688ef134e08ac4828a2103664f2c50986ad0592536a008c1c9000a00041c48de90376000c011802b002200dc4b18a2b2e4e061c1a5860100d900de00883891bd2001401181c9001e000c0dd802b061e000c16b800112f259242488aa88023004418680028057000c3c581c90002015413782d7067254d44228849036624143ea80372632017c01581d080bf000c0a28335001d00de16b80010056092a011c0030f160724002800100460154137807905ae0ce41258845120a00ae84e81788047000c0028023058600ac03881c900020394b88803711fe351c4bc8971007701b43559182806f122c500897113d60c540c18601069500ae0388003031e000403c964909160394a028b49144249e4591402380e2027400240118392004200ec00f0336063408890e9044e0c4c8884011871237a40074009840a0e7a002c38902f5000e001801100c6001405d801d0012127c0c4832f06be05e42468481044607f47ec9613067e10341b482bf0a3a02bc45f85d3024e0a2200ec0030022062405d800500c6002405081d704b205e424684e10902088c0fe9613067e0da415f80af2986189416082890fca0182004c009000600440c480bb000a018cb659241118a1f4c00e86010b6a14f43ab85410d2657ba00eca7518f60c242408c6f083e0cfc6414011800a000c00889cd0902272a008c0630006001400889c5003a0cfc0ae4011891a272a002c0bb0022000c197801d06420014372851b117e22b444180630056008c0eb895514ea01dc6458c7b006e320c7ec9613081a53141b4812d0ada140c6148cf9028a31ba01bc8c50fa600dc47888bf115a135c25380a505561c242ee85a10b3616a405a83428047001400e84fb00061b94b04802304b2032c8d940238022000c197801d06420014372851b118a1f4c45f88ad00c600ac0118a6900be0ee401d93f514cd017e267840d081e3f64535403b8642146c1449361146a1b2c1b480a514d60de40bd40238e0a000c197801d06420014372851b118223a4744801d0006001437284fb2c1210248d9401180060cbc00e8321000a1b9428d88bf115a018c4eb89cf12d2539420689cb1fb200ea002c01d02f600144b48023005601cc03a80030312022c002838900c60a2449795510436230c460815b015202bc451887914ce0cfc03f96eb14d618042da91fb0a7a0f8c1f287590c3618742d0805f002211c2045ca75000b000c1978063005601ec00281d713ae2da403b821b02ae01fc97e8d9700f90016001842f000901de19781d713ae2eac881955080c3365c13440238006008c03b806103ae01fc692937880c3000c0118d252aa1017e4078343241e1a14b74402393ae06ec015800300f626540118d97137a1c1c146807f0c020c1c96e4023851a27142d480090c0213948fd40058012275c03d8995051a000c91c80d9106d000e00e817b003a018c05980930116007403d8b65005601840018bed058e0012001c06101c2022c18d801d012631a4af9807b16ca2744031802b0d76017c49380f9016e008c2cb81e303be1b3c929867f0fa2209415080e90005008e35d892703664cfc129826d0f02187caf989d12c12095c8ff83b911ea23ac3ea9203106a494c9748de700e22e94611826b01460994011405f8d7631f4136878118d2187c4e88033032a249c08d925b01f202dc13585970b8216ec12b805f23fe0ee423388f501ba20fca728c8480c30384045831b003a024c63495f304da2744031802b00c236dc7db836904a6017c28188230b2e078c0f088870d9e209433f829c80c311940708063003a2744136808b063602ac0498c6907121b240158bed058e01840198195093622acb09811b10aa0da467c802100be373c86140e1803a09b43c0809318d2022caf9807b16ca2744031802b05860b7c0028fd92c26103432f83690a0622140dd88af29ca32141b180032a7e308a002cbed06462744136831b01561e0463480af0c3e57cc4a6894b18fa0974079815f000a308c07080f7105e20b4415888b02c223c40b1812702464fac32387030bfa204207bc0f3064609b43c08c690c3e519c9e185c3174a094c0c9836321c10386079832313a231a4057826d0c3e494c3ec87d10f9a2e944158153020207d40d493c2817700640314093803a018c04980b380323242049c063003a0254045807b01262d92055c7810c0213c40d8409384da1e0419f95f3000654fc34980e918464cec642872304da274403f850126d2051c5d2408b803a29ba031c01d00c62744045818114dd022e00e806314de00740318c8f05d202ac01585a718ea2744b04808b2576024c63492f111de23d4482888b0a060da46db93c7207a1a9c3b087690dba19fc34587431921024e00e806318ea323c04592bb05d202ac01585a713a201dc9db83792a6201fc353876117da40f440b8ba50d960ee404988f51216546436e86010cfe0e2c648409389da1fac3ea887f01820f7c0ab84512679022e031801d015600ac6478c751296274403b8389011631f4355809307ce02ec2f195190c361874059890b114a1f5401b807f0bfe053c060841102b6067a059c01d00c600ac0558c8f18ea) (q (ReplayFast.packedGroup 6 0x1b44b181891966492a036c059001200e4008818500aa188403689930b6a2612036d24d00aa32cc96b40398022263402a8b57144a4da4593400980b258240088799003225cc05382db00122b944c68a25030200e45a58715262a493c59d808f05d656e47608af280732cec093849f131a060457280552c125474074936315e6389c06d81eb2492048440e400992e60b6c161805900320fdc0538799002201543109609064a00e44b1897d030a1ab4004806d118622fc48281010dfe1d0c4c4867f091e47b2004c4c909a20022036d24100a900e64b982db05860064053801100da015407f96b115c2123c348803925ad01b602a84350d99016602c87a504c20004008929307f6132402a80a715a601b44b18a2b143a02b4b2386010d1a23ac4769629240623a451182290e6e07ac8e5961680db015413080a70f0e0004036899307761a3418d924680db015400080ad03024da459b80c10f9a1f3c901888323ae08a4a3e81eb16a22d0492a91cb15f101663d2929307f6132403682610002029c596898501724942008c07f0376367c02c808b002209444d68a43063602aa02cc01100de01640d08be100022f62037c011135a00644d74059802206ec02c897305c2290c00882510f1a022c273836701d201ba02cc0110376367c5f040118116016403c85a7010205040c480110f0e01c40dd8083148a139c1bf92d706ce056c46180e3105604545cc82cf1b3a0a1406f4083837601e402c85a70102062404f40818d92022c0029609037602c44ce40798d9201e4040800513390206045805900f226a400089af0376169c008807107f61eb44d0899b0c3e1ab4167864080f301e451f80590b4e022c00880710376000452286010c861eb44778a33120a1ab416794da80f3022c02c801100f201c40dd81490f5a020405180830155028e00080a8810706ec000801100f2067418d83fb176d02060dd801100e2022c02c82d50f5a169cb048b950d5a02040418305173a1f84713867f000e023c148939c81071e64b04800f000e5b42040cbdb014602aa02cc01100e206ec1238079044608bc02c823d07f61eb40ce82d502a901660458247037608bc00880710f120624273837f0a3a0d9c0ad88c301c620ac08a82130d5a0b3c2e1808300dd0046040808b0022091c11e878900b208ba008c0810b4e1e1c008808b2c1206ec05789a9147e035405f8bdb0fa21f343ea8973120a20d447a82c305b6191c1558b950eb212ec36e857b173902be0dd808b015e02c64b281852aee139c3ac861f2482268446288f10c8618044d78973058639a414f85c7134902be04581bb03125c240a08a45013f25cc16182770231004604586c90022088c4ce8bb32e1228da040c0810d92027c117806f01d212fc0d2409f8002022cb0480810d1a1b24300869f013d020600081c7135e020452282cb02920fec5e340a982fe2f1a052cfc11f9a074c79b40a397b60c6c51f4091ada611243918ab11f563efcb1581db011e3ca4173810b01210276223819b0626158a04dd4450cbe06e2049c973012604540cd809b2652367c965902c81370634ac840938f5a227415d408b8376367c03f899f00da06040458bbd178201bc0fb85a7133e123c16a81188117267c036818103ee06ec03f8261178202045d683fb17724b9c03887ad17220b1c068408183760984002407f942201fc56b800115b60204277806e810301fc56b808100060984053897b00022b6c02a819115a102064bd805500fe2b5c0008adb24f22b4203fc06f12f601543c68a1109c603a41b3407780ee0ed483985bb0572001c3b1832680ef001c3b18d9f076a3fcc1fe407580420012039c0070e4601cc6cf80032d2e58241688b3880e7001cb048b3900e6000c3039343143e0b5c5534073800e582459c818d12ba1d8403a892700e62cec68c82cf181101d69b591c680e7001cb048b3902f2165c050824100de0eac09d898913660b3c4fc406382f2346c39889fa80c309046d6405f8652085c87e823e807702c4a8840378446003c01883eb01de0c42015cd9f0009008e6f4835d1c3a1a9200ec031073a003a002c005018e007400880050002527c00e8003002200141c48de9001e0e24000845902560d341ec824f10d213bcb97401d800a00041c4801d0256008c1ec84270349008e002801d069a0e24000812b063600440538459049e01e40999250803b00149cc8011014e00140008d0f003a30045bb81f119d6008c1208bc0803b004405380050002007401b803b00464dac4d6802b17c100ee4ff8d2b15560604300938a806f26e460c802b80f20352011c621058e03cca3381b50d6620b429688f123fe283200ec011014e093c050824303fe3f2412082c701e6026c1284011800a00041c48de903920044011801d059a0cb4ab94023800a00440e483891bd2008c01580a10482007416a8001006e017c51e848b0075017e34682d5153e17ba01bca45155a1884040402b80461e1c00881c9000a00041c48de9005601e40c0941100be090409782d5003a00dc5ea405f8056008c03c8011039200141c48de91a1e0b54097805f003b05a4072801d2e21017e0008b85006f16444f6402b839200141c48de91a1e00ac000812f133100ae0118787002207240028001048200ac4d780371402238447586c72d4226ea01bc62105aa) (ReplayFast.packedGroup 6 0x4c0248089203e28b486e9263271e06ea01dc01307da42aa01cc01300de211441282cb00d65c34301869329be2a0200eccf907fd003e001901f0596003c1f7934307d5005e000818f203e007c002400b8aca066c25f803f05c200fc19e833b002e0e2499682db0082498c0059671007201641128241003a0c6494183028017045c07a9263265a5114679800b0cbe4ef4a1a809d046201641ed803b07f6196a01fc19b0472005c1c4803f037608949969263003a008c03e403f83760894001801707120b0c1719303265a498c190836f1092208400e802305fa0c3408182ef29365b5c4b3849514b100e6009951121d23cfc13e803e803b004ca888361006200bc00e4023836e06ec0fa82f90ed6021200bc2390336011c01184250072005ca2282d9008500e600981bb045a089421280231a1e0e246bc82e32606511493182b700520bcc08283b704aa4cac2c682791ae2013200bc1ad002e0eda011c19b007213dc01182dd19f20edc0ae962500c9008e01c84f7067a008c0234039884a012c01c404d8026420c823837520f1012eab882df19f200a41db4039837608cc21283371af2014c0098003063e343c1c493032da643a493182f30052424c12a932b0096420c018907f018a00e41ee804d2039012e17e830d080900e6009908320fe411c1d683dd0bb2378c08385a727a1008e01187ad19f20edc429847900724e4434f4039802602247f09059037e416c1e696fb2c2e297c52d85a7091207a401c81d4808f0cec93182db26d636b2021c2df216500fe79481db1f5500ae00990b7035e42e2014cd77008658941d8401d8026003c0188047206d004eb048013010e12fc08d4013802608e401f40138472004c172804a802701440d1808704aa004c0158171036e08946cf8115003a5b54002805b008e42cc014402b8346424c04382550026082c0d587fb10ae01e400e802b2daa5b4c6cc8dc71b9e112421b8fe306ee02f47ef4051802650e4722404b8026391201fc0131c8a007417281e12da900b627f800109f100ae13d811c8053004c01482931f8d00a60098070803b004c0438031052609ec79640138026010c00e80a1041600a42b791f1005500a6009801d0086068c014401d8026010c8f8801d0676021c009804305b6498c996857501ae02349de401d802600742b780b0805747e403f816704220a4c0079735019a446200ec013275e010c8fc807b000647c4076808703460c4c6798031001e01448bc801d28c647340758054805347c48164023867a0abc13882350ee9004e687802b000e004c04381a3004600b41aa803f045a013c2c494570142472c01482b909fa0f34145403f8056012c011402d8056004c6cf8081005a00ac00981a3045a001c043902d00ee05d401f814b2b5a515c92d81c4810300ac025c007246e021c0d18313016a0312011c02b0046001c0029237010202b496740238056004c6cf804b004600b66c9816b0a1a08342564023802600ac02582df0cbe001c00c8d9f0e3a076404380310346582408f80230712029a011c0190056367c009804b0e3a0b7c003808706ba008c01e81dd0059012e6cf81b7000e021c0d182c502ea496c0a593d728ad00ae687802b014100b60d1809b259e0202015c02b0026021c1208003005a012c0d68d7900320144186830f076e0c2c5434051810e0322025c02d010e068ca888293246e021c0d180a4805b004c12081a300565824849808700a20b8c32f86c900321c74018800f294e00b4b81946326ea012c2bb81cd05f602ca028c0130482068c015960921260a9415782df000a014491b80870026498c04f918b0d3e02bc9c782a6813f068c043825503561fd48f592cf015602ca028d2370026068c054918b037100ae91b809e8027028c01581bb0026001c91b80b68027028c0dd80130ce6576c05181bb0676004c0a68087022d004e02880a303760cf419d81a30056004cb048087017248043d6854f00122864a1a831b163902e6015808703b21eb432f40b783460b6c04d40518146102c002402b810e06ec015805103420d543d686a480a3028c01581bb04e20cf40b8820b2c12068c8498051000a02cc05b86732bb502de14a808724024b3c7cb970321b501463b980508057028c0dd827102e2082c04381a30056001c0d083130102001406292cf016b0a64b02402b814606ec13881710416582404381a3212600ac0598293016a4b3c052c0a503c2294205ac0871f965c0c79840b3810e068c0189511014f4b3c053402b805606ea054c087034602a418980812a224b3a009d3fb055e097c05881b901a647c4009820e8163368c00c9376815f0314aec80e922a6495c8b340ad86264872055c29320223f2c6ff8f308153021c0d1831307060c72051c0a3037602a46cf835501261a92054c1a3010e125cb498008814f5c0c86740a3810e046a04fc08700fe025c1088293222e003c1cd81a321820eca047c35500ee0d7203cc1a300f1022e16282410011020e17080048103068c9f7405b800a016a038c071018901fe14380e680f301e4149900e80f30bd40624071850242f2037c331285209ba02ec1bb1b12360402e83fd0c6e07e2036c2410021016e6878ac080b300240dd403989d2061434680390552091416483ae80731a3402d92db09120a5a004c0590022015400480390f1a)))) (q (q (ReplayFast.packedGroup 5 0xd5419d82db2975002e00483b50472066c00482e500160e8c00191f904420e2400ad44504a633cc02e8255023e1b2416182df0cbe05e4af7803b285200c4062802b005a00a4330884509321a5441593c30c021c9c4d98e092bc5002e00482e301f25c7c99692630016101c18083fe80170b948fc944500ba33cc027825306420b8c00182c30b2e0e24011836f2456040c4228925100e209420180430072010401d8423075200da004c0151b3e005c005801512e600cc0cd822100da017c004805b05aa0b1c2978c1903fe180460040178016005c00a806d2e5a002200bc00b002a063492d87ad00c1002e110800a802b005c110800d002a005c032802104420072032c0170442003408d80150065005e110801680130894004405f844a024a008c05f0021004e009813880bb004c1c0405b844a505a02cc013210d015e9eb801080ab004c7504053920e0042028c23f0021013600990628097004c837404980264182023c01320e1011600990448087004c0f2404180260a6a01fc1f5002100ee009907a8073004c14e4037802641da01ac01320a900b600990848057004c841402980260d8200bc00f002e007610f801303760894006803304160e24838906304320df4822837520ce28c408d4017802e496400981bb044a0034019809704164184837801d25365894822906711ca20348fe81c1206a08d4014401d80020a0c1b581fb28be00b49494017801a00cc08d401580060b44045400f82e6000a006c0130016003c0cd800d000a019c61d9086801b004c007800b0222044c687819b002a0b8416d800d0002005c11390e92da60f0c120941706ca4cac21383d9274a0244a3a400d8016005416d82e1085a4744009800f001604440cd94450056197c1f585630636003200ac00f00160172007c0150106003a00bd435034e511200ac015001605ea00ac00f00160004216826104460b6c01b9631063602844b58a191492090440b8010801f004c005800f0212043c00a8075077a0c2c0228056802b003c00582c301ca0104007810f07c2038c0058015002e4b4c02280351e5e06ec1718dbf01f9005e00782c30016039401d876d1abe19e200ac013203e0b0c9a582a3104a000c422806e801f002c1618017001e0054002840b05be000c01c932d06160e1c00e403980260e941c994e9012900560008005002a000c18794a6801f002c161803f0006003c00c8038801f06dc931800e808300640018039a03e00e2007c1bb001e4e3c86e8266807f002c000901f018a066c009800b0002407c16582232106180404c401780260b0c0248089002e00fc0028019012a000ca8d94e8807f) (ReplayFast.packedGroup 3 0x582400680091bd20b7c0138003063e1b24003835d23f20b0c08f801920ae002c352814305e20d041cc802f0446407c16594290f1e00ac01680350e4a1a1c34988410c0217dcaf6819906ae213cb8987f30d620402005c01905be47e4b049445002a00f402a400980120ed40048007001e01b4004800b24a225cc0c6913f011e01dc8fc85970a020094039865b00c5003e00483b50012002c03b800f080e4ab410b830108624d34028400f8016046c0058009000e472403b91f904420e241058003001e023c218804700920134449830f06fa004c01f8e1b0bb20112005c009076a002c6cf819b0472002c00482e5288a)) (q (ReplayFast.packedGroup 2 0xf5c1688048801b00140038009001a1e740c780f1019e007c02c801b00a90036004817a801700240028d9f0862520c00381750016107402b83a6801700240f74005800a00246f48007092e3acc001804b00920c341f54007ac120034003800b0336030a005d609001a0024013843100164ab499680108017) (q (ReplayFast.packedGroup 1 0x87c0038009000a0034005800300021e740c7841b04c205d492d811b203e10c4034839500a61d2c22d4003800a367c0068005000e00240018019203e) (ReplayFast.packedGroup 0 0x142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31811 : (runProg 6 (evenMask 217) (s31811,get4 s31811 0) p31811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h70 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z7123 u94 94) u108 108),(R u1 Z3 1)⟩,⟨Z1063,(R Z4893 u72 72),Z1063,Z1063⟩,⟨(R u104 Z2073 104),(R Z5623 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2767,Z6242,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z182 76),Z3679,(R Z7245 u94 94),(R u76 Z182 76)⟩,⟨(R u26 Z1296 26),(R Z5153 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨Z2966,(R (R Z6515 u94 94) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z555 79),Z3858,(R (R Z7583 u94 94) u108 108),(R u79 Z555 79)⟩,⟨Z1504,(R (R Z5261 u84 84) u106 106),Z1504,Z1504⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z5836,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u63 Z3125 63),(R Z6676 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4773 u72 72) u84 84),(R Z7754 u108 108),(R u15 Z760 15)⟩,⟨Z1813,Z5404,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),(R Z6831 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,Z7161,(R u65 Z28 65)⟩,⟨(R u88 (R u70 Z1118 70) 88),(R (R Z5067 u78 78) u84 84),(R u88 (R u70 Z1118 70) 88),(R u88 (R u70 Z1118 70) 88)⟩,⟨Z2108,(R Z5656 u106 106),Z2108,Z2108⟩,⟨(R u63 Z2815 63),Z6290,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),Z3718,Z7270,(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1313 26),(R (R Z5173 u78 78) u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2300,(R Z5757 u102 102),Z2300,Z2300⟩,⟨(R (R Z3015 u90 90) u106 106),Z6548,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z618,Z3881,(R Z7639 u94 94),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2494 104),(R Z5852 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4805 u72 72),(R Z7808 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1844 u40 40),(R Z5455 u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2660,(R Z6151 u108 108),Z2660,Z2660⟩,⟨(R u127 Z3298 127),(R Z6877 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3614,Z7186,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1210 88),(R Z5099 u78 78),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2143,Z5706,Z2143,Z2143⟩,⟨(R Z2880 u40 40),Z6416,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3759,(R Z7332 u94 94),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1393,(R Z5198 u84 84),Z1393,Z1393⟩,⟨Z2343,Z5777,Z2343,Z2343⟩,⟨(R u127 Z3061 127),Z6580,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4517 u102 102),Z7682,(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5297 u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z5978,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,Z6752,Z3224,Z3224⟩⟩,⟨⟨Z940,(R Z4844 u72 72),Z940,Z940⟩,⟨Z1893,(R Z5479 u102 102),Z1893,Z1893⟩,⟨Z2687,Z6182,Z2687,Z2687⟩,⟨Z3345,Z7050,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7227 u94 94),(R u65 Z117 65)⟩,⟨Z1261,(R Z5137 u78 78),Z1261,Z1261⟩,⟨Z2160,(R Z5722 u102 102),Z2160,Z2160⟩,⟨(R u49 Z2920 49),Z6472,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3810,Z7392,Z455⟩,⟨(R u76 Z1439 76),(R (R Z5238 u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2360,(R (R Z5799 u102 102) u106 106),Z2360,Z2360⟩,⟨Z3095,Z6619,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z739 15),(R Z4659 u106 106),(R Z7708 u94 94),(R u15 Z739 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5363,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2568 113),Z6015,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R Z6782 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z986,(R Z4864 u72 72),Z986,Z986⟩,⟨(R (R Z1947 u6 6) u40 40),Z5508,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3420,(R Z7102 u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3514,(R Z7127 u94 94),(R u1 Z7 1)⟩,⟨Z1075,(R Z4901 u72 72),Z1075,Z1075⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z5634 u106 106),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨Z2774,(R Z6250 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3684,Z7249,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1300 26),(R (R Z5157 u78 78) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨(R u26 Z2975 26),(R Z6522 u94 94),(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u76 Z594 76),Z3862,Z7596,(R u76 Z594 76)⟩,⟨Z1510,(R Z5265 u84 84),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3136 63),(R Z6684 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4777 u72 72) u84 84) u106 106),(R Z7759 u108 108),(R u15 Z767 15)⟩,⟨Z1818,Z5413,Z1818,Z1818⟩,⟨(R u113 Z2624 113),(R Z6128 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3270 63),(R Z6837 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R Z7165 u108 108),Z35⟩,⟨(R Z1153 u24 24),(R (R Z5071 u78 78) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,Z5662,Z2128,Z2128⟩,⟨(R u127 Z2837 127),(R Z6306 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3726,Z7282,(R u15 Z302 15)⟩,⟨Z1363,(R (R Z5177 u78 78) u106 106),Z1363,Z1363⟩,⟨Z2318,Z5762,Z2318,Z2318⟩,⟨(R u63 Z3019 63),Z6556,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3886,Z7643,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5282 u84 84) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z5861,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3195,Z6731,Z3195,Z3195⟩⟩,⟨⟨(R u26 Z879 26),(R Z4809 u72 72),(R Z7835 u108 108),(R u26 Z879 26)⟩,⟨(R u104 Z1850 104),Z5462,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2666,Z6158,Z2666,Z2666⟩,⟨Z3318,Z6883,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7192,(R u65 Z71 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5117 u78 78),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2147,(R Z5710 u106 106),Z2147,Z2147⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6432 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7340,(R u1 Z414 1)⟩,⟨(R u26 Z1398 26),(R Z5207 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2348,Z5784,Z2348,Z2348⟩,⟨Z3071,Z6591,Z3071,Z3071⟩⟩,⟨⟨(R Z696 u6 6),(R Z4527 u106 106),Z7686,(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5302 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3228 u94 94),(R Z6759 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4851 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,(R Z5488 u106 106),Z1911,Z1911⟩,⟨(R Z2696 u84 84),(R Z6190 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3357,(R Z7057 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7232,(R u65 Z128 65)⟩,⟨(R Z1282 u90 90),(R (R Z5141 u78 78) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,Z5728,Z2210,Z2210⟩,⟨(R u49 Z2932 49),(R Z6476 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z478 26),Z3823,(R Z7412 u94 94),(R u26 Z478 26)⟩,⟨Z1468,(R Z5245 u84 84),Z1468,Z1468⟩,⟨Z2364,(R Z5803 u102 102),Z2364,Z2364⟩,⟨Z3101,Z6626,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4757 u72 72) u78 78),(R Z7722 u94 94),(R u79 Z744 79)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6022,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),Z6817,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z996 u24 24),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2001 u40 40),(R Z5599 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2738 113),Z6218,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,Z7106,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,Z7134,(R u1 Z18 1)⟩,⟨Z1085,(R (R Z5058 u78 78) u84 84),Z1085,Z1085⟩,⟨Z2086,Z5641,Z2086,Z2086⟩,⟨Z2788,Z6259,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7254,(R u65 Z232 65)⟩,⟨(R u26 Z1304 26),(R (R Z5161 u78 78) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2256,Z5749,Z2256,Z2256⟩,⟨(R u26 Z2981 26),(R Z6527 u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z605 76),Z3868,Z7629,(R u76 Z605 76)⟩,⟨Z1514,(R (R Z5270 u84 84) u106 106),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3151 127),Z6692,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4782 u72 72) u84 84),Z7763,(R u79 Z794 79)⟩,⟨Z1826,(R Z5434 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3274 63),(R Z6843 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7172,(R u1 Z43 1)⟩,⟨(R u88 Z1159 88),(R Z5087 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),Z5669,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2847 127),Z6346,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3737,Z7287,(R u15 Z320 15)⟩,⟨Z1370,(R Z5186 u78 78),Z1370,Z1370⟩,⟨Z2327,(R Z5768 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3035 63),Z6563,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4153 u78 78) u102 102),(R Z7655 u108 108),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R Z5288 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z5872,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3199,Z6738,Z3199,Z3199⟩⟩,⟨⟨(R Z915 u90 90),(R Z4827 u72 72),(R Z7843 u108 108),(R Z915 u90 90)⟩,⟨(R u104 Z1857 104),(R Z5466 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2671,Z6163,Z2671,Z2671⟩,⟨Z3324,Z7041,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7200,(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R Z5127 u78 78),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨Z2151,Z5714,Z2151,Z2151⟩,⟨(R u88 Z2898 88),Z6442,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R Z7347 u94 94),(R u65 Z437 65)⟩,⟨(R u26 Z1405 26),(R (R Z5213 u84 84) u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2352,Z5788,Z2352,Z2352⟩,⟨Z3085,Z6599,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z728 15),Z4545,(R Z7691 u94 94),(R u15 Z728 15)⟩,⟨Z1712,(R Z5306 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z5996,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3234 63),Z6763,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z972,(R Z4855 u72 72),Z972,Z972⟩,⟨(R Z1920 u102 102),(R Z5492 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6198,Z2700,Z2700⟩,⟨Z3394,Z7070,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7236,Z141⟩,⟨Z1287,(R Z5145 u78 78),Z1287,Z1287⟩,⟨Z2215,(R Z5732 u106 106),Z2215,Z2215⟩,⟨(R u113 Z2946 113),Z6488,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3829,(R Z7429 u108 108),(R u15 Z524 15)⟩,⟨Z1492,(R (R Z5249 u84 84) u102 102),Z1492,Z1492⟩,⟨Z2368,(R Z5812 u102 102),Z2368,Z2368⟩,⟨Z3112,Z6660,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4762 u72 72) u78 78),(R Z7728 u94 94),(R u79 Z748 79)⟩,⟨Z1787,Z5380,Z1787,Z1787⟩,⟨(R u113 Z2576 113),Z6102,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),Z6823,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1046,(R Z4878 u72 72),Z1046,Z1046⟩,⟨(R u104 Z2007 104),Z5606,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2745 113),Z6223,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,Z7112,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7149,(R u65 Z22 65)⟩,⟨(R u88 (R u70 Z1105 70) 88),(R (R Z5063 u78 78) u84 84),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2102,Z5652,Z2102,Z2102⟩,⟨Z2806,(R Z6275 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3708,Z7262,(R u65 Z239 65)⟩,⟨(R u26 Z1308 26),(R (R Z5165 u78 78) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2266 u12 12),(R Z5753 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3002,Z6536,Z3002,Z3002⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3876,(R Z7634 u94 94),(R (R u76 Z614 76) u108 108)⟩,⟨(R u26 Z1518 26),(R Z5274 u84 84),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2476 u40 40),(R Z5848 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3162 127),Z6700,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4798 u72 72),Z7768,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,Z5442,Z1833,Z1833⟩,⟨Z2652,Z6146,Z2652,Z2652⟩,⟨(R u127 Z3294 127),(R Z6851 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7178,(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5093 u78 78) u102 102),Z1167,Z1167⟩,⟨Z2139,(R Z5690 u106 106),Z2139,Z2139⟩,⟨Z2855,(R Z6407 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3745,Z7291,(R u79 Z344 79)⟩,⟨Z1382,(R Z5191 u78 78),Z1382,Z1382⟩,⟨Z2331,(R Z5772 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3050 127),Z6568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4209 u84 84),(R Z7678 u108 108),(R Z669 u78 78)⟩,⟨(R Z1631 u24 24),(R (R Z5292 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),Z5962,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3203,Z6747,Z3203,Z3203⟩⟩,⟨⟨Z926,(R Z4836 u72 72),(R Z7847 u108 108),Z926⟩,⟨Z1871,(R Z5473 u102 102),Z1871,Z1871⟩,⟨Z2679,Z6170,Z2679,Z2679⟩,⟨Z3328,Z7045,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7222 u108 108),(R u1 Z104 1)⟩,⟨(R u26 Z1239 26),(R Z5132 u78 78),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2155,(R (R Z5718 u102 102) u106 106),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6456,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,Z7359,(R u65 Z447 65)⟩,⟨(R Z1419 u12 12),(R Z5220 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2356,(R Z5795 u102 102),Z2356,Z2356⟩,⟨Z3091,(R Z6611 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z734 15),Z4575,(R Z7695 u94 94),(R u15 Z734 15)⟩,⟨Z1735,(R Z5310 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2548 49),Z6006,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3241 63),Z6775,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z979,(R (R Z4859 u72 72) u102 102),Z979,Z979⟩,⟨Z1930,Z5504,Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z6203,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,(R Z7096 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R Z7240 u94 94),Z160⟩,⟨(R u26 Z1292 26),(R Z5149 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2236 u108 108),(R Z5736 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6498 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3841,(R Z7567 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1497 u94 94),(R Z5257 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z5816 u102 102),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R Z3121 u108 108),Z6668,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4767 u72 72) u78 78),(R Z7732 u94 94),(R u79 Z752 79)⟩,⟨Z1796,Z5396,Z1796,Z1796⟩,⟨(R u49 Z2595 49),Z6108,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1053,(R (R Z4887 u72 72) u106 106),Z1053,Z1053⟩,⟨Z2029,Z5614,Z2029,Z2029⟩,⟨Z2756,Z6228,Z2756,Z2756⟩,⟨Z3491,(R Z7118 u94 94),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7124 u94 94),(R u1 Z4 1)⟩,⟨Z1070,(R Z4894 u72 72),Z1070,Z1070⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5629,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2768,Z6244,Z2768,Z2768⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3680,(R Z7246 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u26 Z1297 26),(R Z5154 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2244,Z5742,Z2244,Z2244⟩,⟨Z2968,(R (R Z6516 u94 94) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z556 79),Z3859,(R Z7584 u94 94),(R u79 Z556 79)⟩,⟨(R u26 Z1505 26),(R Z5262 u84 84),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨(R u63 Z3126 63),(R Z6679 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4774 u72 72) u84 84),Z7755,(R u15 Z761 15)⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨(R u113 Z2621 113),Z6123,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7162,(R u65 Z29 65)⟩,⟨(R u70 Z1121 70),(R (R Z5068 u78 78) u84 84),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2109,Z5659,Z2109,Z2109⟩,⟨(R u63 Z2821 63),Z6291,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u102 102),Z3719,(R Z7278 u108 108),(R (R (R u70 Z298 70) u78 78) u102 102)⟩,⟨(R u26 Z1314 26),(R (R Z5174 u78 78) u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2313,(R Z5758 u102 102),Z2313,Z2313⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6551 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z620 15),Z3882,(R Z7640 u94 94),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5279 u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2495 104),Z5853,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3177,Z6708,Z3177,Z3177⟩⟩,⟨⟨Z864,(R (R Z4806 u72 72) u106 106),(R Z7810 u108 108),Z864⟩,⟨(R u104 Z1845 104),(R Z5457 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2662,(R Z6152 u108 108),Z2662,Z2662⟩,⟨(R u127 Z3299 127),Z6878,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,Z7187,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1212 88),(R Z5100 u78 78),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2144,Z5707,Z2144,Z2144⟩,⟨(R (R Z2882 u24 24) u40 40),Z6428,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3760,Z7333,(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5199 u84 84) u102 102),Z1394,Z1394⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨(R u127 Z3062 127),(R Z6583 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4519 u102 102),Z7683,(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z5983,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),(R Z6753 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z941,(R Z4848 u72 72),Z941,Z941⟩,⟨Z1894,(R Z5481 u106 106),Z1894,Z1894⟩,⟨Z2690,Z6184,Z2690,Z2690⟩,⟨Z3351,Z7051,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7228,(R u65 Z118 65)⟩,⟨Z1273,(R Z5138 u78 78),Z1273,Z1273⟩,⟨Z2162,(R Z5723 u102 102),Z2162,Z2162⟩,⟨(R u49 Z2921 49),(R Z6473 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3811,Z7395,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5240 u84 84) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2361,(R (R Z5800 u102 102) u106 106),Z2361,Z2361⟩,⟨Z3096,Z6620,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4751 u72 72) u78 78) u84 84),(R Z7709 u94 94),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),(R Z5366 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2569 113),Z6016,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),Z6791,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z990,(R Z4865 u72 72),Z990,Z990⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5589 u102 102),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u113 Z2727 113),(R Z6214 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,Z7103,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7131,(R u1 Z8 1)⟩,⟨Z1076,(R Z4902 u72 72),Z1076,Z1076⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5635 u106 106),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨Z2775,(R Z6252 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3686,Z7251,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1301 26),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2250,Z5746,Z2250,Z2250⟩,⟨Z2977,(R Z6523 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z599 76),Z3863,Z7604,(R u76 Z599 76)⟩,⟨(R u26 Z1511 26),(R Z5266 u84 84),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3138 63),(R Z6686 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4779 u72 72) u84 84),(R Z7760 u108 108),(R u15 Z768 15)⟩,⟨Z1820,Z5414,Z1820,Z1820⟩,⟨(R u113 Z2632 113),Z6130,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3271 63),(R Z6838 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7166 u108 108),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R Z5072 u78 78) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5663 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2840 127),Z6311,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,(R Z7284 u108 108),(R u15 Z305 15)⟩,⟨Z1364,(R Z5181 u78 78),Z1364,Z1364⟩,⟨Z2319,Z5763,Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z6558,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4030 u72 72),Z7646,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5283 u84 84) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z5862,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3196,Z6732,Z3196,Z3196⟩⟩,⟨⟨Z887,(R Z4810 u72 72),(R Z7836 u108 108),Z887⟩,⟨(R u104 Z1851 104),Z5463,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2667,Z6159,Z2667,Z2667⟩,⟨Z3319,Z7037,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7193,Z88⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5118 u78 78) u102 102),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2148,Z5711,Z2148,Z2148⟩,⟨(R u88 Z2892 88),Z6436,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3764,Z7341,(R u1 Z415 1)⟩,⟨Z1399,(R Z5210 u84 84),Z1399,Z1399⟩,⟨Z2349,Z5785,Z2349,Z2349⟩,⟨Z3073,Z6592,Z3073,Z3073⟩⟩,⟨⟨(R Z697 u6 6),Z4537,Z7687,(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5992,Z2541,Z2541⟩,⟨(R Z3229 u94 94),Z6760,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4852 u72 72) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,(R Z5489 u106 106),Z1912,Z1912⟩,⟨(R Z2697 u84 84),Z6194,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R Z7233 u108 108),(R u65 Z129 65)⟩,⟨(R Z1283 u90 90),(R Z5142 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2211,Z5729,Z2211,Z2211⟩,⟨Z2935,Z6478,Z2935,Z2935⟩⟩,⟨⟨(R Z481 u12 12),Z3826,Z7422,(R Z481 u12 12)⟩,⟨Z1469,(R Z5246 u84 84),Z1469,Z1469⟩,⟨Z2365,(R Z5805 u102 102),Z2365,Z2365⟩,⟨Z3106,Z6627,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4758 u72 72) u78 78),(R (R Z7723 u94 94) u108 108),(R u79 Z745 79)⟩,⟨Z1770,Z5376,Z1770,Z1770⟩,⟨(R u113 Z2573 113),Z6023,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R Z6818 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1023,(R (R Z4870 u72 72) u102 102),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R Z5601 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2739 113),Z6219,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R Z7107 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7135,(R u65 Z19 65)⟩,⟨Z1094,(R (R Z5060 u78 78) u84 84),Z1094,Z1094⟩,⟨Z2089,Z5648,Z2089,Z2089⟩,⟨Z2794,Z6260,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7255,(R u65 Z233 65)⟩,⟨(R u26 Z1305 26),(R (R Z5162 u78 78) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2259,Z5750,Z2259,Z2259⟩,⟨(R u26 Z2984 26),(R Z6531 u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z608 76),Z3873,Z7631,(R u76 Z608 76)⟩,⟨Z1515,(R Z5271 u84 84),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3152 127),Z6695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4783 u72 72) u84 84),Z7765,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1827,(R Z5436 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3291 127),Z6845,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3587,Z7175,(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),(R Z5089 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R (R Z5673 u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z2849 127),Z6347,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3738,Z7288,(R u79 Z340 79)⟩,⟨Z1371,(R Z5188 u78 78),Z1371,Z1371⟩,⟨Z2328,(R Z5769 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3037 63),Z6564,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4154 u78 78) u102 102),Z7657,(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R Z5289 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2521 49),Z5882,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3200,Z6742,Z3200,Z3200⟩⟩,⟨⟨Z917,(R (R Z4831 u72 72) u106 106),(R Z7844 u108 108),Z917⟩,⟨Z1860,Z5469,Z1860,Z1860⟩,⟨Z2672,Z6164,Z2672,Z2672⟩,⟨Z3325,(R Z7042 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7215,(R u1 Z92 1)⟩,⟨Z1235,(R Z5128 u78 78),Z1235,Z1235⟩,⟨Z2152,Z5715,Z2152,Z2152⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6446,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3771,(R (R Z7348 u94 94) u108 108),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),(R Z5214 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2353,(R (R Z5789 u102 102) u106 106),Z2353,Z2353⟩,⟨Z3086,Z6600,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z730 15),Z4547,(R (R Z7692 u94 94) u108 108),(R u15 Z730 15)⟩,⟨Z1723,(R Z5307 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2545 49),Z5998,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3235 63),Z6767,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z973,(R Z4856 u72 72),Z973,Z973⟩,⟨(R Z1922 u102 102),(R Z5493 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),Z6199,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3395,(R Z7071 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3666,Z7237,Z147⟩,⟨(R u26 Z1289 26),(R Z5146 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2229,(R Z5733 u106 106),Z2229,Z2229⟩,⟨(R u113 Z2947 113),(R Z6494 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,Z7432,(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),(R Z5254 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2369,(R Z5813 u102 102),Z2369,Z2369⟩,⟨Z3115,Z6663,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4763 u72 72) u78 78),(R Z7729 u94 94),(R u79 Z749 79)⟩,⟨Z1788,Z5381,Z1788,Z1788⟩,⟨(R u113 Z2577 113),Z6103,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3258 127),(R Z6824 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1048,(R (R Z4884 u72 72) u106 106),Z1048,Z1048⟩,⟨(R u104 Z2009 104),Z5607,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2750,Z6224,Z2750,Z2750⟩,⟨Z3465,(R Z7113 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7151,(R u65 Z23 65)⟩,⟨(R u70 Z1108 70),(R (R (R Z5064 u78 78) u84 84) u102 102),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2104,Z5653,Z2104,Z2104⟩,⟨(R u63 Z2808 63),(R Z6276 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u78 78),Z3710,Z7263,(R (R (R u70 Z294 70) u72 72) u78 78)⟩,⟨(R u26 Z1309 26),(R Z5168 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2267 u12 12),(R (R Z5754 u102 102) u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3012 u106 106),Z6539,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3878,(R Z7635 u94 94),(R (R u76 Z615 76) u108 108)⟩,⟨(R u26 Z1519 26),(R Z5275 u84 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2477,(R Z5849 u106 106),Z2477,Z2477⟩,⟨(R u127 Z3163 127),Z6703,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4800 u72 72),(R Z7788 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1834,(R Z5447 u106 106),Z1834,Z1834⟩,⟨Z2654,Z6147,Z2654,Z2654⟩,⟨(R u127 Z3295 127),Z6853,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7183 u108 108),(R u65 Z64 65)⟩,⟨Z1171,(R (R Z5095 u78 78) u106 106),Z1171,Z1171⟩,⟨Z2140,(R Z5692 u106 106),Z2140,Z2140⟩,⟨Z2859,Z6410,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3746,Z7292,(R u79 Z346 79)⟩,⟨Z1388,(R Z5192 u78 78),Z1388,Z1388⟩,⟨Z2338,(R Z5773 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z6571,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z678,(R Z4211 u84 84),(R Z7679 u108 108),Z678⟩,⟨(R u88 Z1649 88),(R (R Z5294 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2527 113),Z5963,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6748,Z3209,Z3209⟩⟩,⟨⟨Z934,(R Z4837 u72 72),(R Z7848 u108 108),Z934⟩,⟨Z1873,(R (R Z5474 u102 102) u106 106),Z1873,Z1873⟩,⟨Z2681,Z6171,Z2681,Z2681⟩,⟨Z3331,Z7047,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z113,Z3642,Z7223,Z113⟩,⟨(R u26 Z1242 26),(R Z5134 u78 78),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2156,(R Z5719 u102 102),Z2156,Z2156⟩,⟨Z2912,Z6459,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3794,Z7361,(R u65 Z449 65)⟩,⟨(R u76 Z1426 76),(R Z5221 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2357,(R (R Z5796 u102 102) u106 106),Z2357,Z2357⟩,⟨Z3092,(R Z6612 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4595 u102 102) u106 106),(R Z7696 u94 94),(R u15 Z735 15)⟩,⟨Z1736,(R Z5311 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z6007,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3244 63),Z6776,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z980,(R (R Z4861 u72 72) u106 106),Z980,Z980⟩,⟨Z1932,Z5505,Z1932,Z1932⟩,⟨(R u49 Z2713 49),Z6204,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3413,Z7097,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3674,(R Z7242 u94 94),(R Z165 u12 12)⟩,⟨(R u26 Z1293 26),(R (R Z5150 u78 78) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2237 u108 108),(R Z5737 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6500 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3847,(R Z7573 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,(R Z5258 u84 84),Z1499,Z1499⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5817 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3122 u108 108),Z6670,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4769 u72 72) u84 84),(R Z7736 u108 108),(R u79 Z753 79)⟩,⟨Z1799,(R Z5397 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2596 49),Z6110,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3263 127),Z6828,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1057,(R (R Z4888 u72 72) u106 106),Z1057,Z1057⟩,⟨(R u104 Z2061 104),Z5615,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2757,Z6230,Z2757,Z2757⟩,⟨Z3495,(R Z7119 u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R Z7125 u94 94),(R u1 Z5 1)⟩,⟨Z1071,(R Z4895 u72 72),Z1071,Z1071⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5631,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2769,Z6246,Z2769,Z2769⟩⟩,⟨⟨Z194,Z3682,(R Z7247 u94 94),Z194⟩,⟨(R u26 Z1298 26),(R Z5155 u78 78),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2245,Z5743,Z2245,Z2245⟩,⟨Z2971,(R Z6519 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z557 79),Z3860,(R Z7585 u94 94),(R u79 Z557 79)⟩,⟨(R u26 Z1506 26),(R Z5263 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3127 63),(R Z6680 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4775 u72 72) u84 84) u102 102),Z7757,(R u15 Z762 15)⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z6124,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),(R Z6835 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7163 u108 108),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5069 u78 78) u84 84),Z1129,Z1129⟩,⟨Z2121,Z5660,Z2121,Z2121⟩,⟨(R u63 Z2826 63),Z6292,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),Z3722,Z7279,(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102)⟩,⟨Z1341,(R (R Z5175 u78 78) u106 106),Z1341,Z1341⟩,⟨Z2316,(R Z5759 u102 102),Z2316,Z2316⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6552 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z621 15),Z3883,(R Z7641 u94 94),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5280 u84 84) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),Z5858,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3182,Z6710,Z3182,Z3182⟩⟩,⟨⟨(R u26 Z875 26),(R Z4807 u72 72),(R Z7833 u108 108),(R u26 Z875 26)⟩,⟨Z1847,Z5460,Z1847,Z1847⟩,⟨Z2664,Z6155,Z2664,Z2664⟩,⟨(R u127 Z3300 127),Z6881,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z7190,(R u65 Z69 65)⟩,⟨(R u88 Z1217 88),(R Z5101 u78 78),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2145,(R Z5708 u102 102),Z2145,Z2145⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6430 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3761,Z7337,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1395 26),(R Z5205 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2345,Z5780,Z2345,Z2345⟩,⟨(R u127 Z3063 127),(R Z6584 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R Z4525 u106 106),Z7684,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5300 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5986 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3226 u94 94),Z6754,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z960,(R Z4849 u72 72),Z960,Z960⟩,⟨Z1896,Z5486,Z1896,Z1896⟩,⟨Z2694,Z6186,Z2694,Z2694⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7229,(R u65 Z126 65)⟩,⟨Z1274,(R (R Z5139 u78 78) u102 102),Z1274,Z1274⟩,⟨Z2189,(R Z5724 u102 102),Z2189,Z2189⟩,⟨(R u49 Z2926 49),(R Z6474 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z465 26),Z3813,Z7396,(R u26 Z465 26)⟩,⟨Z1447,(R Z5243 u84 84),Z1447,Z1447⟩,⟨Z2362,(R (R Z5801 u102 102) u106 106),Z2362,Z2362⟩,⟨Z3097,Z6623,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4753 u72 72) u78 78),(R Z7710 u94 94),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),Z5369,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2570 113),Z6018,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),Z6806,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z992 u24 24),(R Z4866 u72 72),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z1950 u6 6) u40 40),Z5595,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u113 Z2731 113),(R Z6215 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,Z7104,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7132 u108 108),(R u1 Z9 1)⟩,⟨Z1081,(R Z4903 u72 72),Z1081,Z1081⟩,⟨Z2083,(R Z5636 u106 106),Z2083,Z2083⟩,⟨Z2776,Z6255,Z2776,Z2776⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3688,(R Z7252 u108 108),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1302 26),(R (R Z5159 u78 78) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2253,Z5747,Z2253,Z2253⟩,⟨(R u26 Z2978 26),(R Z6524 u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z602 76),Z3864,Z7611,(R u76 Z602 76)⟩,⟨(R u26 Z1512 26),(R Z5267 u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3139 63),(R Z6687 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4780 u72 72) u84 84),(R Z7761 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1821,Z5415,Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z6131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3272 63),Z6839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,Z7169,(R u1 Z38 1)⟩,⟨(R u88 Z1156 88),(R Z5078 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),Z5664,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2841 127),(R Z6331 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R Z7285 u108 108),(R u15 Z308 15)⟩,⟨Z1366,(R Z5182 u78 78),Z1366,Z1366⟩,⟨Z2321,Z5764,Z2321,Z2321⟩,⟨(R u63 Z3025 63),Z6559,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4032 u72 72),(R Z7647 u108 108),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5284 u84 84) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z5865,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,Z6735,Z3197,Z3197⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4811 u72 72),Z7839,(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,(R Z5464 u102 102),Z1854,Z1854⟩,⟨Z2668,Z6160,Z2668,Z2668⟩,⟨Z3320,Z7038,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7194,(R u1 Z89 1)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R (R Z5120 u78 78) u106 106),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨Z2149,Z5712,Z2149,Z2149⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6438,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,Z7342,(R u1 Z426 1)⟩,⟨Z1401,(R Z5211 u84 84),Z1401,Z1401⟩,⟨Z2350,Z5786,Z2350,Z2350⟩,⟨Z3079,Z6595,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z726 15),Z4539,(R Z7688 u94 94),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z5994,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3232 63),Z6761,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z967 u84 84),(R Z4853 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5490 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2698 u84 84),Z6195,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3392,Z7065,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7234,(R u65 Z130 65)⟩,⟨(R Z1285 u90 90),(R Z5143 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2212,Z5730,Z2212,Z2212⟩,⟨(R u113 Z2940 113),Z6480,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z3827,(R Z7423 u94 94),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1470,(R Z5247 u84 84),Z1470,Z1470⟩,⟨Z2366,(R Z5807 u102 102),Z2366,Z2366⟩,⟨Z3108,(R Z6655 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4759 u72 72) u78 78) u102 102),(R (R Z7724 u94 94) u108 108),(R u79 Z746 79)⟩,⟨Z1771,Z5378,Z1771,Z1771⟩,⟨(R u113 Z2574 113),Z6024,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1025,(R (R Z4871 u72 72) u102 102),Z1025,Z1025⟩,⟨(R u104 Z2004 104),Z5604,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2743 113),Z6220,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7136,(R u65 Z20 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5061 u78 78) u84 84),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2090,Z5650,Z2090,Z2090⟩,⟨Z2797,Z6264,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7256,(R u65 Z237 65)⟩,⟨(R u26 Z1306 26),(R (R Z5163 u78 78) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2263,Z5751,Z2263,Z2263⟩,⟨Z2986,(R Z6532 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z612 76),Z3874,Z7632,(R u76 Z612 76)⟩,⟨Z1516,(R Z5272 u84 84),Z1516,Z1516⟩,⟨Z2454,(R Z5846 u106 106),Z2454,Z2454⟩,⟨(R u127 Z3153 127),Z6696,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4788 u72 72),Z7766,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨Z2645,Z6139,Z2645,Z2645⟩,⟨(R u127 Z3292 127),Z6846,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7176,(R u1 Z45 1)⟩,⟨(R u88 Z1162 88),(R Z5091 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2137,(R Z5688 u106 106),Z2137,Z2137⟩,⟨(R u127 Z2850 127),Z6404,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3739,Z7289,(R u79 Z341 79)⟩,⟨Z1375,(R Z5189 u78 78),Z1375,Z1375⟩,⟨Z2329,(R Z5770 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3045 127),Z6566,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4155 u78 78) u102 102),(R Z7662 u108 108),(R u79 Z659 79)⟩,⟨Z1629,(R Z5290 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,(R Z6743 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z922,(R Z4832 u72 72),(R Z7845 u108 108),Z922⟩,⟨(R u104 Z1863 104),Z5470,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2673,Z6166,Z2673,Z2673⟩,⟨Z3326,Z7043,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7216 u94 94),(R u1 Z101 1)⟩,⟨(R u26 Z1236 26),(R (R Z5129 u78 78) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2153,Z5716,Z2153,Z2153⟩,⟨(R u88 Z2903 88),Z6448,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R Z7350 u94 94),(R u65 Z441 65)⟩,⟨(R u26 Z1409 26),(R (R Z5215 u84 84) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2354,(R Z5792 u102 102),Z2354,Z2354⟩,⟨Z3087,Z6607,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z731 15),Z4549,(R Z7693 u94 94),(R u15 Z731 15)⟩,⟨Z1733,(R Z5308 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2546 49),Z5999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3237 63),(R Z6768 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z974,(R Z4857 u72 72),Z974,Z974⟩,⟨Z1923,Z5498,Z1923,Z1923⟩,⟨(R u49 Z2705 49),Z6200,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3397,Z7081,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3668,(R Z7238 u94 94),Z153⟩,⟨(R u26 Z1290 26),(R Z5147 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2231,(R Z5734 u106 106),Z2231,Z2231⟩,⟨(R u113 Z2952 113),(R Z6495 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3831,(R Z7441 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1495 u94 94),(R Z5255 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2377,(R Z5814 u102 102),Z2377,Z2377⟩,⟨(R Z3118 u108 108),Z6664,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4764 u72 72) u78 78),(R Z7730 u94 94),(R u79 Z750 79)⟩,⟨Z1789,(R (R Z5383 u102 102) u106 106),Z1789,Z1789⟩,⟨Z2593,Z6104,Z2593,Z2593⟩,⟨(R u127 Z3259 127),Z6825,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z1051,(R (R Z4885 u72 72) u106 106),Z1051,Z1051⟩,⟨(R u104 Z2010 104),(R Z5610 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2753,Z6226,Z2753,Z2753⟩,⟨Z3488,Z7116,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7158 u108 108),(R u65 Z24 65)⟩,⟨(R u70 Z1112 70),(R (R Z5065 u78 78) u84 84),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2105,(R Z5654 u102 102),Z2105,Z2105⟩,⟨(R u63 Z2811 63),Z6280,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),Z3715,Z7268,(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1310 26),(R Z5170 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2268 u12 12),(R Z5755 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3013 u90 90),Z6540,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3879,(R Z7637 u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨Z1520,(R Z5276 u84 84),Z1520,Z1520⟩,⟨(R Z2478 u40 40),(R Z5850 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4803 u72 72),Z7795,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1838,Z5450,Z1838,Z1838⟩,⟨Z2656,Z6148,Z2656,Z2656⟩,⟨(R u127 Z3296 127),(R Z6869 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7184,(R u65 Z65 65)⟩,⟨Z1174,(R Z5096 u78 78),Z1174,Z1174⟩,⟨Z2141,Z5695,Z2141,Z2141⟩,⟨Z2860,Z6411,Z2860,Z2860⟩⟩,⟨⟨(R Z349 u72 72),Z3756,(R Z7321 u94 94),(R Z349 u72 72)⟩,⟨Z1390,(R Z5196 u84 84),Z1390,Z1390⟩,⟨Z2339,Z5775,Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z684,(R (R Z4217 u84 84) u102 102),(R Z7680 u108 108),Z684⟩,⟨(R u88 Z1650 88),(R (R Z5295 u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2528 113),Z5968,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,Z6749,Z3215,Z3215⟩⟩,⟨⟨Z935,(R Z4838 u72 72),Z7850,Z935⟩,⟨Z1874,(R Z5477 u102 102),Z1874,Z1874⟩,⟨Z2684,Z6172,Z2684,Z2684⟩,⟨Z3335,(R Z7048 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7224,(R u65 Z115 65)⟩,⟨Z1251,(R Z5135 u78 78),Z1251,Z1251⟩,⟨Z2157,(R Z5720 u102 102),Z2157,Z2157⟩,⟨(R u49 Z2914 49),Z6460,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z7385,(R u65 Z450 65)⟩,⟨Z1427,(R Z5236 u84 84),Z1427,Z1427⟩,⟨Z2358,(R (R Z5797 u102 102) u106 106),Z2358,Z2358⟩,⟨Z3093,Z6615,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z737 15),(R Z4613 u102 102),(R (R Z7700 u94 94) u108 108),(R u15 Z737 15)⟩,⟨Z1737,(R Z5312 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2550 49),(R Z6011 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3247 63),Z6777,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z984,(R Z4862 u72 72),Z984,Z984⟩,⟨Z1941,Z5506,Z1941,Z1941⟩,⟨(R u49 Z2717 49),Z6210,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3415,Z7099,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3675,(R (R Z7243 u94 94) u108 108),(R Z167 u12 12)⟩,⟨(R u26 Z1294 26),(R Z5151 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2238 u108 108),Z5739,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2958 113),(R Z6511 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,Z7577,(R u79 Z550 79)⟩,⟨(R u26 Z1501 26),(R (R Z5259 u84 84) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5819 u106 106),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3123 u108 108),Z6672,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4771 u72 72) u84 84),Z7738,(R u79 Z757 79)⟩,⟨Z1800,(R Z5399 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2597 49),Z6112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,(R Z6829 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z1058,(R Z4889 u72 72),Z1058,Z1058⟩,⟨(R u104 Z2062 104),Z5616,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2764,Z6231,Z2764,Z2764⟩,⟨Z3496,(R Z7120 u94 94),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z7126 u94 94),(R u1 Z6 1)⟩,⟨Z1072,(R Z4896 u72 72),Z1072,Z1072⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5633 u106 106),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2773,Z6248,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z213 1),Z3683,Z7248,(R u1 Z213 1)⟩,⟨(R u26 Z1299 26),(R Z5156 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2247,Z5744,Z2247,Z2247⟩,⟨(R u26 Z2972 26),(R Z6520 u94 94),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u76 Z593 76),Z3861,(R Z7587 u94 94),(R u76 Z593 76)⟩,⟨(R u26 Z1507 26),(R Z5264 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3128 63),(R Z6683 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4776 u72 72) u84 84),Z7758,(R u15 Z766 15)⟩,⟨Z1817,Z5411,Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6126 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),(R Z6836 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7164 u108 108),(R u65 Z34 65)⟩,⟨(R Z1150 u24 24),(R (R Z5070 u78 78) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,Z5661,Z2122,Z2122⟩,⟨(R u127 Z2834 127),Z6298,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3725,Z7280,Z300⟩,⟨Z1343,(R (R Z5176 u78 78) u106 106),Z1343,Z1343⟩,⟨Z2317,(R Z5761 u106 106),Z2317,Z2317⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),Z3885,(R Z7642 u94 94),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5281 u84 84) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z5860,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3194,Z6711,Z3194,Z3194⟩⟩,⟨⟨(R u26 Z878 26),(R Z4808 u72 72),(R Z7834 u108 108),(R u26 Z878 26)⟩,⟨Z1848,Z5461,Z1848,Z1848⟩,⟨Z2665,Z6156,Z2665,Z2665⟩,⟨Z3317,Z6882,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7191 u94 94),(R u65 Z70 65)⟩,⟨(R u88 Z1223 88),(R Z5116 u78 78),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2146,Z5709,Z2146,Z2146⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6431 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3762,(R Z7338 u108 108),Z406⟩,⟨(R u26 Z1396 26),(R Z5206 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2347,Z5783,Z2347,Z2347⟩,⟨Z3068,Z6588,Z3068,Z3068⟩⟩,⟨⟨(R Z695 u6 6),(R Z4526 u106 106),Z7685,(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z5990,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3227 u94 94),Z6755,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4850 u72 72) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5487,Z1897,Z1897⟩,⟨(R Z2695 u84 84),Z6188,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3355,Z7055,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,Z7230,(R u65 Z127 65)⟩,⟨Z1280,(R Z5140 u78 78),Z1280,Z1280⟩,⟨Z2191,(R Z5725 u106 106),Z2191,Z2191⟩,⟨(R u49 Z2929 49),(R Z6475 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3816,Z7397,(R u26 Z469 26)⟩,⟨Z1452,(R Z5244 u84 84),Z1452,Z1452⟩,⟨Z2363,(R Z5802 u102 102),Z2363,Z2363⟩,⟨Z3099,Z6624,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4756 u72 72) u78 78),(R (R Z7718 u94 94) u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5371,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2571 113),Z6019,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),(R Z6807 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z995 u24 24),(R Z4867 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,Z5598,Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R Z6216 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,Z7105,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7133,(R u1 Z12 1)⟩,⟨Z1083,(R (R Z5057 u78 78) u84 84),Z1083,Z1083⟩,⟨Z2084,Z5640,Z2084,Z2084⟩,⟨Z2778,Z6256,Z2778,Z2778⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3697,Z7253,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1303 26),(R (R Z5160 u78 78) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2254,Z5748,Z2254,Z2254⟩,⟨Z2979,(R Z6526 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z603 76),Z3866,(R Z7626 u108 108),(R u76 Z603 76)⟩,⟨(R u26 Z1513 26),(R (R Z5268 u84 84) u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4781 u72 72) u84 84),(R Z7762 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z6132,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3273 63),Z6842,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7171,(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),(R Z5086 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),Z5668,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2846 127),Z6336,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7286 u108 108),(R u15 Z309 15)⟩,⟨Z1369,(R Z5183 u78 78),Z1369,Z1369⟩,⟨Z2326,Z5766,Z2326,Z2326⟩,⟨(R u63 Z3031 63),Z6560,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4145 u78 78),Z7649,(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5285 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z5869,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,(R Z6737 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4812 u72 72),Z7842,(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1856 104),Z5465,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2670,Z6162,Z2670,Z2670⟩,⟨Z3322,Z7040,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7199,(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z5124 u78 78),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2150,Z5713,Z2150,Z2150⟩,⟨(R u104 Z2897 104),Z6440,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R Z7343 u94 94),(R u65 Z434 65)⟩,⟨Z1403,(R Z5212 u84 84),Z1403,Z1403⟩,⟨Z2351,Z5787,Z2351,Z2351⟩,⟨Z3082,Z6596,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z727 15),Z4543,(R Z7689 u94 94),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5305 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z5995,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),Z6762,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z969,(R Z4854 u72 72),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5491 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u84 84),Z6196,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3393,Z7067,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7235,Z139⟩,⟨(R Z1286 u90 90),(R Z5144 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2214,Z5731,Z2214,Z2214⟩,⟨(R u113 Z2943 113),Z6487,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z3828,Z7426,Z512⟩,⟨Z1471,(R Z5248 u84 84),Z1471,Z1471⟩,⟨Z2367,(R Z5810 u102 102),Z2367,Z2367⟩,⟨Z3110,(R Z6656 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4761 u72 72) u78 78) u106 106),(R (R Z7726 u94 94) u108 108),(R u79 Z747 79)⟩,⟨Z1786,Z5379,Z1786,Z1786⟩,⟨(R u113 Z2575 113),Z6027,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),Z6821,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1044,(R (R Z4876 u72 72) u106 106),Z1044,Z1044⟩,⟨(R u104 Z2006 104),Z5605,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2744 113),Z6222,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z7110,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7144,(R u65 Z21 65)⟩,⟨(R u88 Z1103 88),(R (R Z5062 u78 78) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2093,Z5651,Z2093,Z2093⟩,⟨(R Z2802 u102 102),Z6272,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3707,(R Z7260 u108 108),(R u65 Z238 65)⟩,⟨(R u26 Z1307 26),(R (R Z5164 u78 78) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2264 u12 12),Z5752,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2992,Z6535,Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3875,(R Z7633 u94 94),(R (R u76 Z613 76) u108 108)⟩,⟨(R u26 Z1517 26),(R Z5273 u84 84),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2475 u40 40),(R Z5847 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3154 127),Z6699,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4794 u72 72),Z7767,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1832,Z5440,Z1832,Z1832⟩,⟨Z2647,Z6140,Z2647,Z2647⟩,⟨(R u127 Z3293 127),Z6847,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3591,(R Z7177 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 Z1165 88),(R Z5092 u78 78),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2138,(R Z5689 u106 106),Z2138,Z2138⟩,⟨(R u127 Z2852 127),(R Z6406 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,Z7290,(R u79 Z343 79)⟩,⟨Z1376,(R Z5190 u78 78),Z1376,Z1376⟩,⟨Z2330,(R Z5771 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3049 127),Z6567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4175 u78 78),(R Z7673 u108 108),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R Z5291 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),Z5960,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3202,Z6745,Z3202,Z3202⟩⟩,⟨⟨Z925,(R Z4833 u72 72),(R Z7846 u108 108),Z925⟩,⟨(R Z1868 u108 108),Z5472,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2678,Z6168,Z2678,Z2678⟩,⟨Z3327,Z7044,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7217,(R u1 Z103 1)⟩,⟨(R u26 Z1238 26),(R (R Z5131 u78 78) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2154,(R Z5717 u102 102),Z2154,Z2154⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6455,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7352 u94 94),(R u65 Z446 65)⟩,⟨Z1412,(R Z5218 u84 84),Z1412,Z1412⟩,⟨Z2355,(R Z5794 u102 102),Z2355,Z2355⟩,⟨Z3088,Z6608,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z732 15),Z4573,(R Z7694 u94 94),(R u15 Z732 15)⟩,⟨Z1734,(R Z5309 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2547 49),Z6000,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3238 63),(R Z6774 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z978,(R Z4858 u72 72),Z978,Z978⟩,⟨Z1929,Z5503,Z1929,Z1929⟩,⟨(R u49 Z2706 49),Z6202,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,Z7095,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z154,Z3670,(R Z7239 u94 94),Z154⟩,⟨(R u26 Z1291 26),(R (R Z5148 u78 78) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2235,(R Z5735 u106 106),Z2235,Z2235⟩,⟨(R u113 Z2953 113),(R Z6496 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3832,Z7487,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1496 u94 94),(R Z5256 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5815 u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3120 u108 108),Z6667,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4765 u72 72) u78 78),(R Z7731 u94 94),(R u79 Z751 79)⟩,⟨Z1791,(R Z5388 u102 102),Z1791,Z1791⟩,⟨Z2594,Z6106,Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z6826,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1052,(R (R Z4886 u72 72) u106 106),Z1052,Z1052⟩,⟨(R u104 Z2013 104),Z5613,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2755,Z6227,Z2755,Z2755⟩,⟨Z3489,Z7117,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,Z7159,(R u65 Z25 65)⟩,⟨(R u88 (R u70 Z1114 70) 88),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2107,Z5655,Z2107,Z2107⟩,⟨(R u63 Z2814 63),Z6288,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3716,Z7269,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u26 Z1311 26),(R (R Z5172 u78 78) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2295,(R Z5756 u102 102),Z2295,Z2295⟩,⟨(R (R Z3014 u90 90) u106 106),Z6547,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3880,(R (R Z7638 u94 94) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5277 u84 84) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),(R Z5851 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3165 127),Z6706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4804 u72 72) u102 102),Z7796,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u40 40),Z5454,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2658,(R Z6150 u108 108),Z2658,Z2658⟩,⟨(R u127 Z3297 127),(R Z6875 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,Z7185,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1181,(R Z5098 u78 78),Z1181,Z1181⟩,⟨Z2142,Z5704,Z2142,Z2142⟩,⟨Z2870,Z6414,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3758,Z7331,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1392,(R Z5197 u84 84),Z1392,Z1392⟩,⟨Z2340,Z5776,Z2340,Z2340⟩,⟨(R u127 Z3057 127),Z6579,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4515,(R Z7681 u108 108),Z690⟩,⟨(R Z1655 u94 94),(R (R Z5296 u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2529 113),Z5970,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,Z6751,Z3220,Z3220⟩⟩,⟨⟨Z938,(R (R Z4842 u72 72) u106 106),Z7852,Z938⟩,⟨Z1892,(R Z5478 u102 102),Z1892,Z1892⟩,⟨Z2685,Z6174,Z2685,Z2685⟩,⟨Z3341,Z7049,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z7226,(R u65 Z116 65)⟩,⟨Z1254,(R Z5136 u78 78),Z1254,Z1254⟩,⟨Z2159,(R Z5721 u102 102),Z2159,Z2159⟩,⟨(R u49 Z2917 49),Z6464,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,(R Z7389 u108 108),(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),(R Z5237 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2359,(R (R Z5798 u102 102) u106 106),Z2359,Z2359⟩,⟨Z3094,Z6616,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z738 15),(R Z4657 u106 106),(R Z7702 u94 94),(R u15 Z738 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5320 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2551 49),Z6014,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),Z6778,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z985,(R Z4863 u72 72),Z985,Z985⟩,⟨(R (R Z1946 u6 6) u40 40),Z5507,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u49 Z2718 49),Z6211,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3677,(R Z7244 u94 94),(R u76 Z176 76)⟩,⟨(R u26 Z1295 26),(R Z5152 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2240 u108 108),Z5740,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,(R (R Z6514 u94 94) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z3854,(R Z7578 u94 94),(R u79 Z551 79)⟩,⟨Z1503,(R Z5260 u84 84),Z1503,Z1503⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z5835,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3124,(R Z6675 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z758,(R (R Z4772 u72 72) u84 84),(R Z7743 u108 108),Z758⟩,⟨Z1812,(R Z5401 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),(R Z6830 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1059,(R Z4892 u72 72),Z1059,Z1059⟩,⟨(R u104 Z2064 104),(R (R Z5618 u102 102) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2765,Z6232,Z2765,Z2765⟩,⟨Z3498,(R Z7122 u94 94),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31811 ok31811)
