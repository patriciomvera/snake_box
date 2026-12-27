import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861864464) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 12214337590) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713357) (lf 6789149491433807593480) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011597586640) (lf 129757942218856) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 92368171745412) (lf 14362894422) (lf 92368171745412) (lf 92368171745412)) (node (lf 25841409253391) (lf 12818907144) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777813) (lf 8707908114877520871436) (lf 1777813) (lf 1777813)) (lf 9445854497302812360920)) (node (node (lf 88520417976457) (lf 92367298560024) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 105015977410596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 828760191729549348) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 10477894764999764770828) (lf 6862963506918730334248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723839311901) (lf 860290894866645042) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 10939760664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237606) (lf 737344) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139655) (lf 7969822176946659196936) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 8707709980683172020280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 136350381604984) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 1062972116733624328) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415315) (lf 103364025614356) (lf 135804250415315) (lf 135804250415315)) (lf 70926889558125)) (node (node (lf 10134659219) (lf 1080963973643681816) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1004406082137194534) (lf 8120639529) (lf 8120639529)) (node (lf 6778560549) (lf 972880879511109668) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 1564827) (lf 1116985074618204200) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 1004418177973239864) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 103366441533496) (lf 68727060930667) (lf 68727060930667)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 92369916215336) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 13825441870) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412305) (lf 828739301008506892) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 7969876248729490063420) (lf 16577880279) (lf 16577880279))) (node (node (lf 11610988677) (lf 774698307187736592) (lf 11610988677) (lf 11610988677)) (node (lf 7852236851) (lf 1004421473555382284) (lf 7852236851) (lf 7852236851)) (node (lf 16711885015) (lf 7674692292762348781588) (lf 16711885015) (lf 16711885015)) (lf 2105583)) (node (node (lf 1237015) (lf 117654187327512) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 891817740988891178) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1098993765584617508) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 6509830161) (lf 9150404810258172526636) (lf 6509830161) (lf 6509830161)) (node (lf 178125514752004) (lf 1062972120760156228) (lf 178125514752004) (lf 178125514752004)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1080963977066709046) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 9150666037728258162766) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 108861046964236) (lf 14430134419) (lf 14430134419)) (lf 136905775554793)) (node (node (lf 13892706439) (lf 963849491537641488) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 1004417076045676564) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450662432) (lf 11408850980) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658034801)) (node (node (lf 48930482233353) (lf 102258876825628) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227824150619963546) (lf 14966898758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196222757368004648) (lf 134151559610406) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)) (node (node (lf 88858040197222780681601030) (lf 8855401020266358947884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 1099000919121363032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722695761) (lf 114362765934666) (lf 62129722695761) (lf 62129722695761)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 89619862126608) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 12214599734) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712325) (lf 97865662087176) (lf 1712325) (lf 1712325)) (node (lf 7986896979) (lf 7231952437086679138354) (lf 7986896979) (lf 7986896979))) (node (node (lf 1812045835) (lf 16107462768) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 860288693024784392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007237) (lf 846758097832935444) (lf 2007237) (lf 2007237)) (lf 9445854497302006923448)) (node (node (lf 720655664502898824) (lf 963864884028997656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655849) (lf 122609103093796) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 1098976173398310948) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 270359) (lf 7895981175048344272936) (lf 270359) (lf 270359)) (node (lf 12685099180) (lf 936853737799548978) (lf 12685099180) (lf 12685099180)) (node (lf 7181262891) (lf 7969822195638356869162) (lf 7181262891) (lf 7181262891)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 102265520603164) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1015872) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 8560136001704948105224) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 7969876246530466807864) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944059559941) (lf 79169132363792) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 122604942032908) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 114359142055956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020102025499227553852)) (node (node (lf 12013723795) (lf 117653516058648) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1004417077253636134) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 1044942872669356068) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 1564815) (lf 131952670539816) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 1098983324787834936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144620) (lf 114361557975096) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 136353804124246) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948559) (lf 972854491231846412) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 9002947960054632546364) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 9150404794865009737744) (lf 5301739535) (lf 5301739535)) (node (lf 4094107685) (lf 1004393986301149204) (lf 4094107685) (lf 4094107685)) (node (lf 12765570287405265141786) (lf 8707745989688981749780) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2056383)) (node (node (lf 5838921751) (lf 8322285592) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1062972119015325738) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257831) (lf 1099005860212703268) (lf 15638257831) (lf 15638257831)) (lf 3457327)) (node (node (lf 319523) (lf 11543248940) (lf 319523) (lf 319523)) (node (lf 1876165) (lf 1099000917913403462) (lf 1876165) (lf 1876165)) (node (lf 16175194347) (lf 111063828348996) (lf 16175194347) (lf 16175194347)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 102265520914490) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865973856059404) (lf 14965792804) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1777875) (lf 118756651761676) (lf 1777875) (lf 1777875)) (lf 136905775456441)) (node (node (lf 9346855575561) (lf 94560953008152) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1062972117538930708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 11945787428) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 84628054252196339615170568) (lf 6442975260) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026797) (lf 14966980688) (lf 35738222026797) (lf 35738222026797)) (node (lf 132506789404841) (lf 7674674288259443916838) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 96218610196615) (lf 1116987273641672748) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328513094792527882) (lf 666607514057605128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323209296) (lf 129755928952906) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 107213926793240) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 1116992771199860790) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712269) (lf 114358336749576) (lf 1712269) (lf 1712269)) (node (lf 16846332147) (lf 7674692309255023198258) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1004410478170505224) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070428668052) (lf 945837291111481364) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8389615675)) (node (node (lf 936836693155233928) (lf 819750793317302296) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 129757338239012) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 909828284765110308) (lf 7852597349) (lf 7852597349)) (lf 3490065)) (node (node (lf 86441664369572614215221262) (lf 95668786282536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12685099180) (lf 1044940128856637490) (lf 12685099180) (lf 12685099180)) (node (lf 15906726059) (lf 103366038880306) (lf 15906726059) (lf 15906726059)) (lf 3277139))) (node (node (node (lf 4630618117) (lf 10939760668) (lf 4630618117) (lf 4630618117)) (node (lf 58827026554891) (lf 136347495694400) (lf 58827026554891) (lf 58827026554891)) (node (lf 131405532684431) (lf 666609713080860684) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355885498596) (lf 9002920936257845018680) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9887652997286160605194) (lf 1116971880478343184) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089973376418857106) (lf 14966423564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 129752305074196) (lf 1777753) (lf 1777753)) (lf 1056887)) (node (node (lf 14161436819) (lf 13825064984) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 1098983323579875366) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 1062958370958917668) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 2214830105) (lf 1080956277062631464) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1004418178241675324) (lf 581699) (lf 581699)) (node (lf 16175177963) (lf 129754720993336) (lf 16175177963) (lf 16175177963)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 16643981402) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 91268860657676) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528306077753) (lf 9002983993249698086980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 113259361976336) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 860285395295158292) (lf 7852204053) (lf 7852204053)) (node (lf 794719) (lf 11140382756) (lf 794719) (lf 794719)) (lf 1958111)) (node (node (lf 14429642887) (lf 11274616860) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 12348809272) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 1400995) (lf 113261241024556) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 1004421478118785104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 127556503011396) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 9740061028098481635332) (lf 1335360) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 122609640030271) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728709) (lf 6936804511016068513804) (lf 1728709) (lf 1728709)) (lf 141303956283577)) (node (node (lf 10035172900632860393480) (lf 117653515763736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 122606686879780) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 13288128548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 1946378259) (lf 14362001436) (lf 1946378259) (lf 1946378259)) (node (lf 8389107771) (lf 15570821224) (lf 8389107771) (lf 8389107771)) (node (lf 136904835899561) (lf 101166478721066) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 100617059360903) (lf 1080958476891324460) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 747672307484622856) (lf 15772246155) (lf 15772246155)) (node (lf 141303419347177) (lf 127557308317776) (lf 141303419347177) (lf 141303419347177)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1335320) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 136351925076026) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906414733) (lf 134149546344456) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 8707809056576439468082) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 1080977171206242382) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 936853734980976648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 6936723450620822208532) (lf 65426781003847) (lf 65426781003847)) (lf 16846250171)) (node (node (lf 5570207763) (lf 1116988373152940056) (lf 5570207763) (lf 5570207763)) (node (lf 4362543145) (lf 14966636582) (lf 4362543145) (lf 4362543145)) (node (lf 7315693637) (lf 1062950674377408548) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 1564833) (lf 102265856147496) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 1099000916571226162) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 118759201898546) (lf 16846250155) (lf 16846250155)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 819747502097350696) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 13825163342) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 7969660049559096819724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 9002947957855609290808) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940491) (lf 6715389541134645952528) (lf 9731940491) (lf 9731940491)) (node (lf 3825623061) (lf 882810539720867852) (lf 3825623061) (lf 3825623061)) (node (lf 66526963769369) (lf 9002812830075578630164) (lf 66526963769369) (lf 66526963769369)) (lf 974959)) (node (node (lf 15944596496389) (lf 16107044888) (lf 15944596496389) (lf 15944596496389)) (node (lf 16644513960) (lf 860285396771553322) (lf 16644513960) (lf 16644513960)) (node (lf 7047274535) (lf 945870276460675108) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 2214797329) (lf 95669054717996) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 891820491177246788) (lf 1663171) (lf 1663171)) (node (lf 132507057823917) (lf 111063291478076) (lf 132507057823917) (lf 132507057823917)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 100066497396790) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 136355548954736) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470404365078690807826) (lf 97865930522636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950812216) (lf 8560262142076933308496) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 131951059927056) (lf 13892722831) (lf 13892722831)) (node (lf 7852040213) (lf 882810540257738772) (lf 7852040213) (lf 7852040213)) (node (lf 1827031) (lf 936839987327189028) (lf 1827031) (lf 1827031)) (lf 8658067577)) (node (node (lf 48929945346057) (lf 94566321848348) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001260044443) (lf 14966816828) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 114360350015526) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 6778331173) (lf 131952938975276) (lf 6778331173) (lf 6778331173)) (node (lf 127008023109831) (lf 1004421478253002834) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 115462009143366) (lf 16040714415) (lf 16040714415)) (lf 3309941))) (node (node (node (lf 92918464454789) (lf 136350381572160) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674252) (lf 105012487553032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14161584277) (lf 8707691942095406694412) (lf 14161584277) (lf 14161584277)) (lf 141303956185305)) (node (node (lf 10035389081661512712200) (lf 92363272028184) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 1826852) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 14496235556) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 12550627475) (lf 1015836) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 15839518828) (lf 4362575901) (lf 4362575901)) (node (lf 1080992019110461608) (lf 114360618450986) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712331) (lf 882780298319003656) (lf 1712331) (lf 1712331)) (node (lf 1153054011731837160) (lf 134154512400466) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 89619861569552))))) (node (node (node (node (node (lf 90117) (lf 10939924496) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1116992771199598646) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941707) (lf 6936723444023752441864) (lf 1941707) (lf 1941707)) (node (lf 1990771) (lf 134155988795496) (lf 1990771) (lf 1990771))) (node (node (lf 92368641532038) (lf 1335386) (lf 92368641532038) (lf 92368641532038)) (node (lf 61026049810471) (lf 14966390792) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443449541) (lf 9932406804) (lf 16443449541) (lf 16443449541)) (lf 9445854497302812360888)) (node (node (lf 114908697043081) (lf 819749693805658136) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 107764957872164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 846774590507466788) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 10478020867438799962132) (lf 774711499179786280) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107757) (lf 882810542271004722) (lf 8389107757) (lf 8389107757)) (node (lf 8255283307) (lf 6936777505910978658346) (lf 8255283307) (lf 8255283307)) (lf 3244363))) (node (node (node (lf 1089541) (lf 92369915805724) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 786496) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806791) (lf 8560117987306438590472) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 9002857885863061717048) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 79166716444688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 1098983321566609416) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 107762072190996) (lf 135804250415303) (lf 135804250415303)) (lf 68727329366077)) (node (node (lf 10403094675) (lf 1116992771199516696) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1004410480183771174) (lf 8120639513) (lf 8120639513)) (node (lf 15906709733) (lf 1044938474622779428) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 1237135) (lf 113260972589096) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 1004421476508172344) (lf 1564847) (lf 1564847)) (node (lf 62129722712109) (lf 107764488110136) (lf 62129722712109) (lf 62129722712109)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 92369916264488) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649227) (lf 14362034262) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 891789696731217932) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 9002893916859104002108) (lf 16577880247) (lf 16577880247))) (node (node (lf 774698310208405636) (lf 9150359758868735950864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 105013292859412) (lf 3422855189) (lf 3422855189)) (node (lf 16644776150) (lf 7969840197942238478356) (lf 16644776150) (lf 16644776150)) (lf 2105567)) (node (node (lf 1677910023) (lf 6443188248) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 1004411579963850794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 1062968266563715108) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 6510092321) (lf 837764092986343468) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 1098986074036666436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 129754989428796) (lf 7584211023) (lf 7584211023)) (lf 3244397))) (node (node (node (lf 1122313) (lf 100066497888310) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 117656066457686) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 111060070252556) (lf 16309182611) (lf 16309182611)) (lf 136905775554777)) (node (node (lf 13892968591) (lf 9150548910053085855760) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258007) (lf 1004418175557320724) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450596896) (lf 846770192460890148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034785)) (node (node (lf 48932092846089) (lf 12482723868) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 13557555274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044840) (lf 6936777503711955402790) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 9150548925446248644652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 5460866824533992112136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 115462277578826) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080953530431176720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 131953610063926) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513093) (lf 101164197019656) (lf 15906513093) (lf 15906513093)) (node (lf 8255332435) (lf 7674674294856513683506) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885787659) (lf 16643981347) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 860290892048072712) (lf 96218744414351) (lf 96218744414351)) (node (lf 1613973) (lf 882786895388770324) (lf 1613973) (lf 1613973)) (lf 9445854496202495295672)) (node (node (lf 7674566190327676371080) (lf 94564442800152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 122609505796132) (lf 3825655833) (lf 3825655833)) (node (lf 8929278100447367282850) (lf 846777889042399268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453)) (node (node (lf 270351) (lf 774711501327269928) (lf 270351) (lf 270351)) (node (lf 12685099180) (lf 1004418177570586674) (lf 12685099180) (lf 12685099180)) (node (lf 16040960235) (lf 9002857878166480322602) (lf 16040960235) (lf 16040960235)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 10939269148) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 117654187327552) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 9002893888271801679880) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250681444) (lf 8560172056890246201400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957921293) (lf 9663873040) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598262853778) (lf 1004393985764278284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 115458653700116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 6442975256) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 1004418176765280294) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906676933) (lf 1062957271447273508) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 1826959) (lf 136350717116456) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705601568) (lf 882810542942093372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314407980) (lf 115461069619256) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 837764099630121004) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 14362312790) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448465) (lf 1044912086343516172) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 8707836083671761879100) (lf 2039929) (lf 2039929))) (node (node (lf 3154239499) (lf 9664200720) (lf 3154239499) (lf 3154239499)) (node (lf 7852236857) (lf 860280997248581652) (lf 7852236857) (lf 7852236857)) (node (lf 12765696389844703002650) (lf 9002893894868871446548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2023663)) (node (node (lf 12282159251) (lf 1117024657037197336) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 12819251250) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 1099008059235991588) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 352291) (lf 94564442964012) (lf 352291) (lf 352291)) (node (lf 1613957) (lf 1004421477716131914) (lf 1613957) (lf 1613957)) (node (lf 16175194343) (lf 114362363281476) (lf 16175194343) (lf 16175194343)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 1080966176089964602) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 122606687084582) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564352197) (lf 127552744914956) (lf 14564352197) (lf 14564352197)) (lf 136905775325369)) (node (node (lf 44531361898509) (lf 100059182235672) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1098983322371915796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 12348489764) (lf 876647) (lf 876647)) (lf 8657838145)) (node (node (lf 84628054252200188107210760) (lf 131948912050204) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 14966997074) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835915945) (lf 8560118003799113007142) (lf 136904835915945) (lf 136904835915945)) (lf 3227973)) (node (node (lf 127005338443943) (lf 1116987273641721900) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519691862294538) (lf 81372987424776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132188991568) (lf 134153975529546) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 100066497314840) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 9150666024534118629430) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513037) (lf 118756383326216) (lf 15906513037) (lf 15906513037)) (node (lf 16443662547) (lf 7969840214434912895026) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 1335420) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 891817738707189768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 972858889278357524) (lf 1761367) (lf 1761367)) (lf 8255332443)) (node (node (lf 936836693155217544) (lf 11677319192) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023607) (lf 134153237332004) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 936849882931986468) (lf 7047258181) (lf 7047258181)) (lf 3522833)) (node (node (lf 1319067) (lf 819747495453573160) (lf 1319067) (lf 1319067)) (node (lf 1548460) (lf 1062954527366152242) (lf 1548460) (lf 1548460)) (node (lf 16040943819) (lf 107764085456946) (lf 16040943819) (lf 16040943819)) (lf 3342675))) (node (node (node (lf 2483200005) (lf 774711497837576227) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1117024657037197376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 81373255860236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 7748569360841078079544) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 9663905808) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 860285394758287372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 134150351650836) (lf 66526963769431) (lf 66526963769431)) (lf 1056879)) (node (node (lf 7748434236364146507923) (lf 14362001432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1099000915765919782) (lf 16644513974) (lf 16644513974)) (node (lf 7449944167) (lf 945866977925742628) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 2214830097) (lf 1116985074618466344) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1004421476776607804) (lf 614467) (lf 614467)) (node (lf 132507057873069) (lf 134152767569976) (lf 132507057873069) (lf 132507057873069)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 1080958479508570156) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 16107044960) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 6789149493632830849036) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 8707908145663846449220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 4093943829) (lf 1004400583371014164) (lf 4093943829) (lf 4093943829)) (node (lf 778331) (lf 828753594659684388) (lf 778331) (lf 778331)) (lf 1958079)) (node (node (lf 14429905047) (lf 94562295316508) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 14966784056) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 103365233573926) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 1062972121565462608) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 129755526299716) (lf 16040943791) (lf 16040943791)) (lf 3506545))) (node (node (node (lf 9740061028098951421958) (lf 548928) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 103365704237196) (lf 122610042732607) (lf 103365704237196) (lf 103365704237196)) (node (lf 2007251) (lf 7674674273965792755724) (lf 2007251) (lf 2007251)) (lf 136905641238745)) (node (node (lf 10035389073414974177288) (lf 6442680344) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 122606955348004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 13556596772) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 3959660571) (lf 786460) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 15571083368) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803241) (lf 103365502009386) (lf 136905372803241) (lf 136905372803241)) (lf 3162439)) (node (node (lf 127005875364007) (lf 1116987273910353964) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 9127100424) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057856721) (lf 129756331606096) (lf 132507057856721) (lf 132507057856721)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 1597464) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 12483264570) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941645) (lf 6789203534629336137736) (lf 1941645) (lf 1941645)) (node (lf 16846315731) (lf 9002983983354093436978) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 10939760730) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1004418174752014344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 93468420816916) (lf 47834326425623) (lf 47834326425623)) (lf 138004951548090)) (node (node (lf 3422773267) (lf 100059853537304) (lf 3422773267) (lf 3422773267)) (node (lf 4362543129) (lf 860285396503117862) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 1098979471933243428) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 1826977) (lf 11274813480) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 860290895269298232) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 127555295051826) (lf 15772246187) (lf 15772246187)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 837761900606865448) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 13825212494) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 747674506507878412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 8707836081472738623544) (lf 16712130791) (lf 16712130791))) (node (node (lf 95117487743109) (lf 774698305040252944) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852204083) (lf 1004410478438940684) (lf 7852204083) (lf 7852204083)) (node (lf 1549304248956297302) (lf 6936804515414115024916) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 115457138689183988937637950)) (node (node (lf 1946361877) (lf 16643981336) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 1004400584847409194) (lf 1531963) (lf 1531963)) (node (lf 7449927751) (lf 1062963868517138468) (lf 7449927751) (lf 7449927751)) (lf 3309863)) (node (node (lf 4362346521) (lf 819749694476828716) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 1004411581708681284) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 114361826410556) (lf 16175177901) (lf 16175177901)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 16107143280) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512451469747699730) (lf 101164465455116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643491687329514818043960) (lf 9003074085033454960744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222795) (lf 136349106503696) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1004410478975811604) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 945847186716147748) (lf 1827023) (lf 1827023)) (lf 8658067569)) (node (node (lf 31337759285257) (lf 11677319196) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 13154902084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860044900) (lf 118758396592166) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 1062972121699680338) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 118760544075846) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 10939760704) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062952877763674252) (lf 122604673597448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443400341) (lf 9002839847275296391180) (lf 16443400341) (lf 16443400341)) (lf 141303956185273)) (node (node (lf 79724190736521) (lf 11274616856) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 105015306240036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 15570108452) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 12550627467) (lf 131949717749788) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 16376127604) (lf 8389140541) (lf 8389140541)) (node (lf 1117020816129425576) (lf 118758665027626) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293511)) (node (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906513099) (lf 972852292208590856) (lf 15906513099) (lf 15906513099)) (node (lf 1085498367919587536) (lf 127557845188696) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 756694357259911184))))) (node (node (node (node (node (lf 90119) (lf 9664225296) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 113261912113206) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663117) (lf 8560036922513145774088) (lf 1663117) (lf 1663117)) (node (lf 7852679251) (lf 134156257230956) (lf 7852679251) (lf 7852679251))) (node (node (lf 92368641532036) (lf 1335392) (lf 92368641532036) (lf 92368641532036)) (node (lf 11142112669538808283150) (lf 860285394489851912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14564237461) (lf 801722100888141844) (lf 14564237461) (lf 14564237461)) (lf 9445854497302812229816)) (node (node (lf 114909770817677) (lf 94562295316504) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 122608700391460) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 936846584397053988) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 10478020867438799962124) (lf 94569274638376) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 1004410480989077554) (lf 8389107741) (lf 8389107741)) (node (lf 7315742795) (lf 6936804527508742930474) (lf 7315742795) (lf 7315742795)) (lf 3293515))) (node (node (node (lf 872488965) (lf 94568939094044) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 16107044928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 9002839845076273135624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131123) (lf 7305793459875714990136) (lf 8121131123) (lf 8121131123))) (node (node (lf 1155085) (lf 774698303697911824) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 1099000913752653832) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 108861583835156) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658419772)) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 1004411579695415334) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443580645) (lf 1098981670956531748) (lf 16443580645) (lf 16443580645)) (lf 3408159)) (node (node (lf 1564823) (lf 117659019165736) (lf 1564823) (lf 1564823)) (node (lf 11806208975238779568160) (lf 1044940129259290680) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930605) (lf 108863999754296) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))) (node (node (node (lf 882786900221427845) (lf 1080956280485314600) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129205167022219) (lf 14362083414) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192721) (lf 936825693676011532) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 7674737350748855124028) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (node (lf 7852154917) (lf 122605478903828) (lf 7852154917) (lf 7852154917)) (node (lf 50033349713947) (lf 9002857866071852417044) (lf 50033349713947) (lf 50033349713947)) (lf 2056439)) (node (node (lf 3691192343) (lf 131948912312344) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1004418177033715754) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 1098997064119549988) (lf 16577798375) (lf 16577798375)) (lf 3391789)) (node (node (lf 1319056) (lf 102266124582956) (lf 1319056) (lf 1319056)) (node (lf 1459221259480481796) (lf 1099000917779185732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 134153036005436) (lf 7584210991) (lf 7584210991)) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 102265520652346) (lf 13745036271623) (lf 13745036271623)) (node (lf 59927477723149) (lf 1117024657037197408) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 114358605185036) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554745)) (node (node (lf 7600842263877932630150) (lf 1116971880478933008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 1004421474092253204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471083827036192) (lf 891806189405683748) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658034753)) (node (node (lf 84626873552489231146975240) (lf 102262903357468) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 14966931530) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860028456) (lf 6936804525309719674918) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 94564443177004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 630578717038575624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577312605488510992464) (lf 118760812511306) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10938974232) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 136351656640566) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027366541) (lf 103363220307976) (lf 14027366541) (lf 14027366541)) (node (lf 7718199347) (lf 7969822200036403380274) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 16644333688) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 1004406080123928584) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007189) (lf 891794094777729044) (lf 2007189) (lf 2007189)) (lf 2056315)) (node (node (lf 936828446616682632) (lf 1116987273641295896) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120639543) (lf 122609640030244) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 882806686598234148) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 221207) (lf 9150359772062875484200) (lf 221207) (lf 221207)) (node (lf 1548474) (lf 972882534818578482) (lf 1548474) (lf 1548474)) (node (lf 16846266603) (lf 8707755008982864412714) (lf 16846266603) (lf 16846266603)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 1335324) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 1117010363385823296) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532717255) (lf 7969930263337716285448) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 7674737348549831868472) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887580933094851559428) (lf 963849490866044944) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 860280996711710732) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025498824900668)) (node (node (lf 12013756563) (lf 131948912050200) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 1004421475300212774) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 1098986069003108388) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 8191210140627507527822) (lf 11275305000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 1004410481660166204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788191944845590572) (lf 118759604551736) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539297))) (node (node (node (lf 4764917767) (lf 94568939257900) (lf 4764917767) (lf 4764917767)) (node (lf 8633913990596238000266) (lf 786522) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595473) (lf 1062926485121433612) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926621122649) (lf 9002983988851651575868) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5301723147) (lf 79171280175120) (lf 5301723147) (lf 5301723147)) (node (lf 3825508373) (lf 12819005460) (lf 3825508373) (lf 3825508373)) (node (lf 12765696389844702937114) (lf 9002947938064399990804) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2023647)) (node (node (lf 14429642899) (lf 774711497837576220) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 14966734898) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 6936741474914936373286) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 417827) (lf 1116987273641459756) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1099000918181838922) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 115461874925636) (lf 16175194319) (lf 16175194319)) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 102265521143866) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304812884139) (lf 122607492390962) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443449555) (lf 129751768203276) (lf 16443449555) (lf 16443449555)) (lf 141303956283625)) (node (node (lf 18143082815497) (lf 4295196696) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957927) (lf 1099000914557960212) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 12616957988) (lf 942183) (lf 942183)) (lf 17249018097)) (node (node (lf 84628054252200188107194376) (lf 8322023452) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 14497079384) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803301) (lf 8560136018197622521894) (lf 136905372803301) (lf 136905372803301)) (lf 3260741)) (node (node (lf 100616656707719) (lf 94566322274348) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 6789068426640514777096) (lf 15772278987) (lf 15772278987)) (node (lf 132507192107241) (lf 115462680232016) (lf 132507192107241) (lf 132507192107241)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 10939269144) (lf 1138823) (lf 1138823)) (node (lf 10920724715757726105608) (lf 12482773050) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1941701) (lf 127552476479496) (lf 1941701) (lf 1941701)) (node (lf 16443662515) (lf 9002857882564526833714) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 1597564) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1004411577682149384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 1098959680723779604) (lf 48934106587207) (lf 48934106587207)) (lf 8255135803)) (node (node (lf 1204243) (lf 927837185984806936) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 134155384815652) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 972878680487821348) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 1319063) (lf 100066832859176) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1062972119552196658) (lf 1564735) (lf 1564735)) (node (lf 16040943787) (lf 111062620389426) (lf 16040943787) (lf 16040943787)) (lf 3539287))) (node (node (node (lf 4630683653) (lf 774711505823563816) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 131949717749824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 6567707499954620760076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 7969930289725995352120) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997286160605188) (lf 1080943082922541072) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094107699) (lf 1004400582834143244) (lf 4094107699) (lf 4094107699)) (node (lf 53332287348761) (lf 6936777493816350752788) (lf 53332287348761) (lf 53332287348761)) (lf 1007735)) (node (node (lf 1220629) (lf 737304) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 12819185706) (lf 136351858475176) (lf 136351858475176)) (node (lf 7986815079) (lf 972888576092618788) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 4362346525) (lf 92367299018792) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1044940129527726140) (lf 680003) (lf 680003)) (node (lf 15906726061) (lf 107764756545596) (lf 15906726061) (lf 15906726061)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 94568939749420) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 16643981408) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026216531) (lf 93467883945996) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024345) (lf 9003056050843736145988) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9731956871) (lf 9664413712) (lf 9731956871) (lf 9731956871)) (node (lf 7852236837) (lf 860288693830090772) (lf 7852236837) (lf 7852236837)) (node (lf 778327) (lf 846767993437601828) (lf 778327) (lf 778327)) (lf 9445859000902036996286)) (node (node (lf 963870385950048390) (lf 11543085084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 12819333180) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 3020234789) (lf 11543461932) (lf 3020234789) (lf 3020234789)) (node (lf 12027736546106338197510) (lf 1098992671106433104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 134153572876356) (lf 16040911055) (lf 16040911055)) (lf 3539313))) (node (node (node (lf 9740061028098951421956) (lf 1597504) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 129754989961386) (lf 860268901815189512) (lf 129754989961386) (lf 129754989961386)) (node (lf 1728661) (lf 7748461250260765179916) (lf 1728661) (lf 1728661)) (lf 136905641238713)) (node (node (lf 10035389081661512728588) (lf 136347495137304) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 516132) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 13959299108) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 6107144219) (lf 16107044892) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 15838576703) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465828) (lf 107763548586026) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 9150404811357684154414) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 828737101985251336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419314385) (lf 134154378182736) (lf 141303419314385) (lf 141303419314385)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 10939531288) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 13825065024) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062963874826322060) (lf 7231925392399170682888) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16846315699) (lf 7231970454783723536440) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 131952334995552) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1004421473286946824) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 97866467393556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084845)) (node (node (lf 5570256915) (lf 12214255640) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 1004400584578973734) (lf 8120705081) (lf 8120705081)) (node (lf 7852564549) (lf 882808885621522468) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 1269911) (lf 963862685005905960) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 882810542673657912) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 129754318340146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 92369916002344) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 131955220676686) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 9395535884) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 9003074058645175894072) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940485) (lf 94567664025616) (lf 9731940485) (lf 9731940485)) (node (lf 4094058533) (lf 1004411577950584844) (lf 4094058533) (lf 4094058533)) (node (lf 1549304248486510616) (lf 7674674278363839266836) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2105595)) (node (node (lf 10182728842672787832836) (lf 1015832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 882810541734133802) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927719) (lf 1098992666072973348) (lf 7449927719) (lf 7449927719)) (lf 3326247)) (node (node (lf 6509830169) (lf 100067101294636) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 909834889686761540) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 115461338054716) (lf 15906676909) (lf 15906676909)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 100066497609782) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 16644014200) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668770955282) (lf 103363488743436) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 113643749955258445145505848)) (node (node (lf 13892706443) (lf 9664692240) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 1004411578487455764) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450662480) (lf 972868784883023908) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 8658067553)) (node (node (lf 48929945329673) (lf 12214255644) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 14966882372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820840) (lf 127554489745446) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440961)) (node (node (lf 1368103) (lf 11543740460) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 1099000918718709842) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 129755660517446) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 79174032212100) (lf 13825761358) (lf 79174032212100) (lf 79174032212100)) (node (lf 129754989961356) (lf 1004393985495842824) (lf 129754989961356) (lf 129754989961356)) (node (lf 1777861) (lf 7969840193544191967244) (lf 1777861) (lf 1777861)) (lf 141303956054201)) (node (node (lf 114908697059469) (lf 92365419511832) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 122607492284452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 15838576676) (lf 1990887) (lf 1990887)) (lf 3326211)) (node (node (lf 102264984453258) (lf 6420241649148895789096) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738221912093) (lf 16376389748) (lf 35738221912093) (lf 35738221912093)) (node (lf 1117024664621465768) (lf 127554758180906) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 11677728814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 1044909887320260616) (lf 1663173) (lf 1663173)) (node (lf 1153054011731837136) (lf 129756868477016) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 819744752043212816))))) (node (node (node (node (node (lf 155655) (lf 927831143100301328) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 117659958689846) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463885) (lf 9002758780282980319240) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 6936804531906789441586) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 1597536) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1004400582565707784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443449493) (lf 828743699055018004) (lf 16443449493) (lf 16443449493)) (lf 9187586568371679461560)) (node (node (lf 114909770817673) (lf 11543085080) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362543159) (lf 122608834625572) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 972875381952888868) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 10478020867438799912972) (lf 7600833269868454576168) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570745373) (lf 1004411580500721714) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742763) (lf 7453313361573549899818) (lf 7315742763) (lf 7315742763)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 100066497314844) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237576) (lf 16643981376) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912858300615) (lf 7674692286165279014920) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566579) (lf 7748515317645549535288) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944059559947) (lf 819734300642705424) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945163411) (lf 860268902083624972) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 111060607123476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020102025499227619388)) (node (node (lf 14161191059) (lf 524312) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 1004413778718703654) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 972885277557686308) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 1826967) (lf 11275075624) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601592) (lf 1062972119954849848) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314408036) (lf 111063023042616) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473761))) (node (node (node (lf 1105927) (lf 92369916493864) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271052884099088) (lf 945832893064970252) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 8560226102284798001212) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 100065222246416) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 860278798225293332) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694811) (lf 7453367392674450538516) (lf 67626072694811) (lf 67626072694811)) (lf 2056431)) (node (node (lf 5838675991) (lf 136347495694360) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 1004421475568648234) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257863) (lf 1062977062656868388) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 303139) (lf 837764097012875308) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 1062972120894373958) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 108864805060676) (lf 7449731119) (lf 7449731119)) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 927843788759089210) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068316684945203691532) (lf 122604673818632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1089988771729391762) (lf 115458116829196) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905775456473)) (node (node (lf 1187857) (lf 9150666003643397701648) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1044940126843371540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 936842186350477348) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 84628054252200188107210772) (lf 524316) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575931) (lf 13960208464) (lf 4362575931) (lf 4362575931)) (node (lf 136905372803303) (lf 7231952430489609371686) (lf 136905372803303) (lf 136905372803303)) (lf 3178821)) (node (node (lf 100617059377319) (lf 1080958476085837868) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 76974940848136) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242064) (lf 127556905664586) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 94568939094040) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 12214829110) (lf 57728185999397) (lf 57728185999397)) (node (lf 1941713) (lf 107761266884616) (lf 1941713) (lf 1941713)) (node (lf 16577896691) (lf 9002839868166017318962) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 882810539452432392) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443285653) (lf 936830091722522644) (lf 16443285653) (lf 16443285653)) (lf 8389615707)) (node (node (lf 936836693155233932) (lf 94566321848344) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558569) (lf 122610042732580) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 891813885987192868) (lf 7315726437) (lf 7315726437)) (lf 3457297)) (node (node (lf 221199) (lf 774711503206318120) (lf 221199) (lf 221199)) (node (lf 12685099180) (lf 1004421476105519154) (lf 12685099180) (lf 12685099180)) (node (lf 15906726091) (lf 101167015591986) (lf 15906726091) (lf 15906726091)) (lf 3162451))) (node (node (node (lf 2483134469) (lf 10939482140) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 131948912312384) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 9003056017858387312648) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 7674755362948341383224) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887652990688889487364) (lf 79171279847440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089971177395601554) (lf 12818939916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 127553281785876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056891)) (node (node (lf 14161240211) (lf 136347495432216) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 1062972118746890278) (lf 12416630952) (lf 12416630952)) (node (lf 1099008067021611204) (lf 909835981346619428) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195173)) (node (node (lf 1318945) (lf 9150512894450206359592) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 891817742196850748) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 127555697705016) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 16107044954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948497) (lf 1098955282677268492) (lf 16174948497) (lf 16174948497)) (node (lf 66528306077785) (lf 9002920942854914785348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301723143) (lf 1116971880478670864) (lf 5301723143) (lf 5301723143)) (node (lf 7852204069) (lf 14966489108) (lf 7852204069) (lf 7852204069)) (node (lf 1826911) (lf 9002983966861419020308) (lf 1826911) (lf 1826911)) (lf 2023615)) (node (node (lf 12282159239) (lf 92363272028188) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 12819300408) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 97867675353126) (lf 16577781959) (lf 16577781959)) (lf 3473719)) (node (node (lf 1368227) (lf 94566322012204) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 1004418179583852624) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 118760409858116) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 524323) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 107764958093380) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564352149) (lf 134149814779916) (lf 14564352149) (lf 14564352149)) (lf 141303956283609)) (node (node (lf 44531361882121) (lf 229400) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 105014500835364) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 13153894436) (lf 942187) (lf 942187)) (lf 17249009904)) (node (node (lf 1269787) (lf 13825064988) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 14967046232) (lf 4094124061) (lf 4094124061)) (node (lf 132506789388457) (lf 9003056034351061729318) (lf 132506789388457) (lf 132506789388457)) (lf 3293509)) (node (node (lf 127005875314855) (lf 9150666019036560490540) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 7231790284410349322248) (lf 13893197963) (lf 13893197963)) (node (lf 132507192074449) (lf 118761215164496) (lf 132507192074449) (lf 132507192074449)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 286744) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 12483035194) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613965) (lf 129751499767816) (lf 1613965) (lf 1613965)) (node (lf 16577880275) (lf 7969876243231931924530) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 113260637192270) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 909832137216704520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 91269397528596) (lf 48934106488855) (lf 48934106488855)) (lf 16846315707)) (node (node (lf 3422724115) (lf 95663954444312) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1004396186532397094) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 1044936275599491108) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 1319055) (lf 9150404808059149271080) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 1098983324385181746) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 114361155321906) (lf 16846250187) (lf 16846250187)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 774711499381112872) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 117661569302606) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 7674512144379207122956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 8707800052675719594040) (lf 8121147447) (lf 8121147447))) (node (node (lf 95117487743115) (lf 92368640737296) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623077) (lf 1004403881369075724) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882073) (lf 7969795161945964691476) (lf 66526426882073) (lf 66526426882073)) (lf 1007727)) (node (node (lf 1946329107) (lf 786456) (lf 1946329107) (lf 1946329107)) (node (lf 136351858475176) (lf 14966669354) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274567) (lf 1098989367538040868) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 6509830173) (lf 9150666016837537234984) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 1062954528037240892) (lf 1630403) (lf 1630403)) (node (lf 16175177957) (lf 108864268189756) (lf 16175177957) (lf 16175177957)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 1015904) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668972421186) (lf 7305676342096147333132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 9003074065242245660740) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745239183) (lf 9664462864) (lf 11745239183) (lf 11745239183)) (node (lf 7852236821) (lf 860290892853379092) (lf 7852236821) (lf 7852236821)) (node (lf 778319) (lf 909818389160312868) (lf 778319) (lf 778319)) (lf 2105473)) (node (node (lf 48929945346069) (lf 1116987273641295900) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260109979) (lf 12617244732) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 2751766533) (lf 11543511084) (lf 2751766533) (lf 2751766533)) (node (lf 12027736550504384708614) (lf 1099000918584492112) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 114362497499206) (lf 16040911023) (lf 16040911023)) (lf 3277173))) (node (node (node (lf 92918464454791) (lf 10939531328) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303820) (lf 1004384089891045384) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443400389) (lf 7969822179145682452492) (lf 16443400389) (lf 16443400389)) (lf 136905641107641)) (node (node (lf 10035389081661512728584) (lf 774711497837576216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 1564708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 14093533220) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 6107389979) (lf 16643981340) (lf 6107389979) (lf 6107389979)) (node (lf 4362575917) (lf 15839256684) (lf 4362575917) (lf 4362575917)) (node (lf 9150666052579048063144) (lf 108863060230186) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975)) (node (node (lf 8486322024707362447522) (lf 11677466670) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027415749) (lf 846751500763168776) (lf 14027415749) (lf 14027415749)) (node (lf 9445818464107210014928) (lf 129756465823826) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 131952334995480) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 14362001472) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 7231952413996934955016) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7674692312553558081592) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 131952335093872) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 1062954524547579912) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 101165002326036) (lf 119311441748167) (lf 119311441748167)) (lf 68727732019261)) (node (node (lf 5570453523) (lf 100062001020952) (lf 5570453523) (lf 5570453523)) (node (lf 3825541145) (lf 860290894061338662) (lf 3825541145) (lf 3825541145)) (node (lf 7852564517) (lf 936852081955274788) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 1269903) (lf 92365419708456) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 1004417078461595704) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 136353267253326) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 801717702841630732) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 7674728343549600366652) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611021453) (lf 7895981161854204739600) (lf 11611021453) (lf 11611021453)) (node (lf 4094058517) (lf 1004418175020449804) (lf 4094058517) (lf 4094058517)) (node (lf 1549304248956297240) (lf 7231970434992514236436) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 2105591)) (node (node (lf 10000416900) (lf 963883575726948376) (lf 10000416900) (lf 10000416900)) (node (lf 32439015923739) (lf 1004410480452206634) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798663) (lf 1062964968028782628) (lf 7986798663) (lf 7986798663)) (lf 3424553)) (node (node (lf 4362346513) (lf 819749696624312364) (lf 4362346513) (lf 4362346513)) (node (lf 178127595151426) (lf 1004418178778546244) (lf 178127595151426) (lf 178127595151426)) (node (lf 1080994218402152620) (lf 118759872987196) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 100066497658934) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 1117005965339394126) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309215443) (lf 107761535320076) (lf 16309215443) (lf 16309215443)) (lf 113643749955257345633878072)) (node (node (lf 11745222791) (lf 9150512881256066826256) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 1004413777510744084) (lf 30239992635415) (lf 30239992635415)) (node (lf 12986944728738332016672) (lf 1044926379994693668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 8658067521)) (node (node (lf 48932092846101) (lf 1116992771199516700) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 13289119814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282160193960349040680) (lf 129753513033766) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729)) (node (node (lf 30239724216359) (lf 963864884700430380) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 1062972122102333528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856913489) (lf 134153707094086) (lf 62129856913489) (lf 62129856913489)) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 14362001443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 860280996443275272) (lf 1433647) (lf 1433647)) (node (lf 2007257) (lf 8707754992490189996044) (lf 2007257) (lf 2007257)) (lf 136904835801273)) (node (node (lf 114908697059465) (lf 1116985074618007576) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 105015708942372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 16375513124) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 33537050976269) (lf 6715389554328785485864) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 860288695843356722) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117024664621449384) (lf 129753781469226) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162443)) (node (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 91268592222216) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731804368) (lf 134154915053656) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 837759150552727568))))))
set_option maxRecDepth 524288 in
private def p29922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cf60e18f3c9e4f073c7934f2b83a23caa771c5531dc53bc60e08ef09d9b1bac7664ee78c3e3b9a751c3af1d453b161d88ec49d230e8c748429587460a5214dc3a3053510ee26d843a848f0744123424b83a2092a124c1d104910fd61dc83f49cdb074c736443589b610d2219c4db086510e626d843885fb0e8417e430187420c02181c3a106050d8e1cf836286bb0e7c1ae435b873e0d6a0fdc1cf03f507de0e781f683fb073c0fe424d83a20932155c1d305550abe0e982ae88cf0eec23341f5839e07d21f1c3b707c512be26c84ae895b136425644ab89b212aa17dc3a105f50bfe1d082fe8567074c15942ad83a60ab2158c1d30561093e0e8824e87cb0edc1f243e1876e0f821eec3b707b90f7e1db83de894f136425344a989b212a27a0c3b71e813c460e88f109d3f136474f4ec783a63b1a755c3a11d5516ae0e785aa9ea714943184f518b9e17fa7a7c11100b207e27a6c1670fbf1e9438bc7df0e2d0a5e0fa81fb0a9a0a5a7a5c03507893d2627e86308e7f1f7c39f474d8fbe1d327a3c5cf0bf13d160348c0a8fb31dbc3ec4f438daa0a440d64f4180c2154c1f24f3f81be036c01043c5875e0f1279ec4d10dd61382790cf3d1e4223ec18889949e430c947904f3d924e280418a899a9e770e8c06b8e909e73148c2bd4f37836e1eb40c187218eca1c82796c1c31e59139626884e49e6b15242bd4f338b9617242854f318f4a1f763ef87dc9e5f24ec03488da9e5b134437584e11d9e0eaa795c3b90b36142a1afc39f06bd3ca600b807a9e4f01540fd4f258aa2153436a4f2384ca30f2790c91d061e249a78fc53700963c762b080711e371eec381c79f0e053c66180814f01013c5e1db854707c13c560e7854903ed3c4e063828886c30e7c1b04f118b3602841264f0f8db218a4353429987460a62786c5130ac13c2e14a8f098bae174c2854f07892a12f2782c1cb011608d21e3c25d078d3c0e25b84b514a93c0628983c49d6f161c0e5808b1d6e08d474187069dff302c0778c5a9dfb327c605815d1b593bee36286bd0d111d061cf86110c2a0d8a37dc3b30b121bec3a043c380620f0a3a0c1cb011e08d21e3c5190b0e0ebc0e5808b006208d43a083c68edf1e7c3b74ef98a5218c238ac7570e293bde27d84fd0d3539be2a98e6e9deb17141ce80c7050d3bce36f83a89de31344373844509c53bbe1d783c38a320f0a75bc08b1d6d39fe28b8e7e9ddb0edc26d84d907c908ce334867b0da9044e0478232821b044c0cb810c9dd7328c0ae8dce9dd33ba428f851b1cad3ba669585171a593b9e098846685d30e6c17447018e021da2766c3971d993b9601583c29dc70bb47374ee1804239cc15382fe9dbf1d643a3c7f30e8d3b760cc81a902153b6e6418203192d3b663f6871a83f3073c0fc4e6f839e39ba76bc18f01e93b560ba84cc9da717142f4443789b6038c21b4ed189a2070c76684e31d9f1d843d4c7ab0f513b360e183ac9d9700fc74280209d930e7c34c85c90da93b1e30f8131055d3b162a0804f07ad13fe04e850109fe13ec127817900413b0e1018ec19c1e01bc75fc72f0e031f9c3804ebd8b9e17f2345c03f027d1a1e34586bf0d0d3aee3e187309d7308447074eb7804a03bc0574eb589e21efc3f287ae9d671784758c5850b513abe1e185ad1d5b1dac3e1c7db0f853aa608080c28e833aa43a04eab8c92054c17f477f8efe3aa63f287669d4f0054007807c83b700c40e582550a42076a752c10300f93a8e28e8035078d3a862f885ed0da93a7e324815309551c960c8879b0fda1c9274ec77f0fca1c1a74dc6610cda1b5274cc7190f561f8274bc4491d2b17342fe4e93832e065414c86cb06013a462e78298810b02540614083810a003404145af8cce19e436a45ab8a920864179805d03f513a62d784e90b551806742813e8bf717ec36086009d1f142c2ed86110da93a36275855e9d0b048c09081ac8e6f3a1439b44378bb210da745c3a3052d39960e98e648e7b136c21b46ff8dfe1cf2744c73b0ef71e7c3bd47738fca1dfa379c6f30ee53a1e3b98e858fca1ed2741c7e50e813a063ba87809cff1a8c2d647918186006c09f46f78dee1e423dbc53707a91bd637a87b68f0b1584276862a8eeb1bd43ba46fb87d21bec3a147398fce1ce2149c3a305251bee37d87849cfb1b8432c4e7b8fca1cda73cc5390ac139de3d3870f8fa21c3a73ac14d02a20082739c14f02960082738c5fd0a4617fa737c06103f50eae1cb83aa9cdb04941574a0380ee01e401049a1815603c24c9c993063a0c1c18c89969327264c50183091341264e18683211325246e7368e6f06460c3448d4e6f9cda280c185892e9cdb0c74183831b124539ae62a82631afd39a661e8cfd04ba3382733c26318dd39960928615055d384617683329c1f071c0ed4e0b839e13f415281fc9a0b34047328e0e856b382c70882b505923412708ce11056e347a732ce651a4a0adc70a4d019a020b2c15a82c91a11398e73182cb059233fa732c2bb059e340a711cced058a3642707ce231a03383c16082d51a01383e68d82bd1c1d398e67582d51b65388e6858e07058a388a730cdc30bc23702705ce0b1a260af470f4be580b201740d643c1875e0f025f1cbe517c600940148c3097c72f945f4802f17c52f96013802d00662f9272fc25b04c2338272ec1c30751) (ReplayFast.packedGroup 6 0x12c425c84b3094e24ca097c317025d40e622583e0a06f0c5c0a2863705d540d6635826319f540ce62d826319d540c649b902f9e062912265c68f099540b667c8dfd04c631a2815c153095d40a68138a49097224ca813c4b3096a24ea3efc6350cb104be0a287de825704bc09581aca04b00f40405023801e005404047df8dc606f425c87de9fbf06ec1bd86df06360ea2530c6bd0d2e1a64738850a94bf092c2e88fde91cf10fc51f48df91be2994473844114c1237e46f84450886297a46fc8e5087e237a810c5d901c610e27b9c8db1ee629623ecc51d078a1f64315501f84aa2bda7bec0dd1ef940766768c5d04aa35ca7b9c44514a91d568048d0482ef08ac1b4869502ee3dcc1a2c3450eaa1d6a80dc09520313fae7f583c4a03316441254ef583863dca2bfc1bf1dea1ba43a38759075915f62be84f30afd3b5e0d987110e3e3b5a769c6e71da5405e06481b3088239de7d88e7701e91c4e37381c10e251c8e39180f4a02b01240f250018bb24002809c29303460c0a808c13b0362060a354c68f0d51403e1628c18a01b00ec03e500b82960bea3c3c7870f4d402609282aaa00f054c256500589c23c8c3534f438dba3d0a801cf3f0531400607182989fff07546754f11886e3c447af4ffd8f42138a7fdc03b00fa3fe600b813e8e3b03dc38e81828e431c840c24085807e02127fbc03f01853fd611c8e8a899705d426544f18dea13c27f8c1e7052a0a4c3658ff09fe7079c14c8ff183460c027f7c55300c20f8a7f6c1df061235427afc0e31ebd3e5e05787438e1a1dc237cc23500921be43a14137826e3e5a7f5c5611fd31bd43b44fe780c607742ab82249fcb246c6d04fc5873e3f127f1c19f02213f861be8fd69fbf166c39e4fdd9db206127b7c1c31edd3f4611e8fd09fb71e6c3d14fd980d203da7ebc3ab030a3f5638f87609fa73e741e247138b8603243894fd1854600827e7c17903593f3605f827c8e471c3c3914fcb8e1a1f1a769ced31de13f261158d729f8f190436a44258b8e10927e2c69706be3f0e30c86d49f83171c1434fbf8ac23ef637a872e9f771d847dcc7a909c93ede02b807c9f6b1a641b04fb387021b7c1d54fb18dba138a769c7a70f921c3c3d08747018e171476987db041603da7d7c59104913e962e780d70bfe3e940884fad8dbe3eae1d58fa98d523e9e3d9875a9f4b086c7484fa383ce0c040d18e908fbf13943ef816a9f4307741114f9f85260a642e9824c9f3b1cd43b840bb80f202ec0864f9b87521c640b54f999ce60c027cbc17103053e562dc850a816f02ec05b80209f2716ec2fd4f91888a3dba7c7c0c71f1b0eac7bb80f49f171a5c0bc82a906c51fbe11b8e8a8e431c843f74f8985460bea7c3c05503f13d0e7a184e29daf3b5c0c24f858a9207e27c1c54708653e0634784cc9eff3aec2d64f7d87de028a359c747050d17ae36584ac8bcb17ac35985e49ef706d47bcc6e907553dde38887609eeb035c7454f738dd60eaa7b8c0d71ec13dbe37583ab1edb3b3c2714f6b8a4a15ea7b4c7c90bd11f563b187d48e331c643b04f6789c63d963d487d29ec7035c11b8f618b9e3a2a7afc5d91d153d762e382889eb7149c2a3857a8e3b1c3c38e4f598dee1db27abc68f09953d563d986ba9e871aa4791c7b30f453c661058cfa9e270f143b787269e17014402981ac9e031be43934ef383221eba389c0f50bce1c4c3ea4ee58b9a10e2770c5cd0bed1f3e34787ce9dab032407b4ed199de147467f4ec38dba138275bc5cf05293abe098861f05613aa635385170d513a4e1d18f429cbb0e8477049a1875e3aba3c2c5110f090a5e0e782968fef0e8478c47f587463c2a3f9c0291d851fc61cb8ed08fdb06cc4d047eb84ba3ada3f3c02b1e011bee04786fa8fcb098479147db873a3c4a3ebc3971de51f461d78ee48227162408947cf89a63b523dbc1991d251eae1d887b68f3f00e475443ad872e0eb2143c39d050d08d60e5823489c7134427143d187620f421ebc3b107ad0bae1cd82ea83cb07240f241e38392078a0f0c1c903c10a261ce8288850b0e7414243e987660fa2173c39b05cd0b961cd82e48f3b0e5c72e43a9872e0ea21d3c397074d0e961cb83a48ecb00d41e043bf875e0efa22dc3b508b50f4e1d883d287ab0ec41ea4457876a115a22cc3b508b1132626984c8899b134c266442589ae109238dc7650e351d8e3b287628e271d9438941918f56064238fc7ab0e3d1d5e3d5879c8e231eac38847198f561c62005c75700151cd63ab87348e1b1d5c38647058eae1c1237cc79f0df11c2e3cf870a8f931f443e747878fa21e1a3a4c7d10e911ece3f687ea8f371fb43cd47558fda1d523a2c7ed0e891cae3f9872a8dfb1fcc37e47538fe61d4a3a5c7f30e951ec63e487d68f331f243cc478b8fb61e2a3c1c7db0f051c263ed87088f2f1f9c3cb47898fce1e22394c7e50e511bc63f286f08f1f1f943c746bb8fea1aea3d7c7f70d751cae3f886ba89e31ec427847298f5e13c2393c7b309e1064639481908e471c9c0c8471b8e56064237ec7230321002e37e800a8df31be400546f18de2002a26ac1b709a2138c3d187ed0e3605cc0c187eb0d221a9c3d087f30ea60b1c1a1c39906850d161cc83448997134c265449d89aa12721f5c3b307d511761da845c89c3134427044dd89a2137226fc4d109bd)) (q (ReplayFast.packedGroup 6 0x2a5e135907494df2a5c5378ad105b22e5a54bca6f058a0b0c5754a6f8a4200dc1cf8a6f15a20f143b8873520e62a62537ca9705860e7c5378b929533148401b83950742383c15b81ff040a2b54198867515cd2a5e12b82c30a4200dc1ca83a1078a1dc439a8e0f059a07fc1028b7f066219d45c84a8f95ee1f145478b8105862b5a547caf70f8a2a3a549c15d00e12a3e15e82d315a12a2e3728659075a1f8e3b187e294f300e47524a6f84e20e2a3e2ca6f073e0e8480482ad0c2a0e3454545ad94f21f142d64a8b96262b0c16b8b0095130f1475685a8950b0f1453fcf5908b529e63b78ea294eb0e7c1d08b1a94df0e7c1d09009159a0e7c1d082d9055a18545bd479584c6383a1cac3951696428c56346c99d7616a2209c04b21110e56563908508260e545af441396e22bdc56381ff042229fa1cacb710d92104c53a8af70a2a383c39786f50e360e542048b668e3714dc2f0855e8d932ddc20a83948827104c1ca449d80de3c6c2af4413877a2bdc563849d0d922a121cac413072a2abc24ecac704a2415457b825516690e562098a7515ee2dc428a81c7158e42141ca8a7900c60844707872d0e661cbc37987030ede1bd45de8a6f17722ae458183b10a6e2ed459e83d700de15840dc81470de203a408d811f0e361e5424e4a7994ea2bdc5b88515158e29e470781ff057a41848328a8a94f329d457b8b710a2a1ccc3b783c516b5104e5ad841314ea2bdc5b8851514f208447ce8bbc94f3104c53a8af716e214545638a791c1e07fc53fd061150129e657b8b710a2a3f4a209caf7158e0e841d1841300aa07f427d909715ee2dc428a8a79158e2e945bb441394ea2d6c563825120aa2bdc5b88515210a0f143b3877315122a4c53f8257153e101c2098a971532023c2c4842107d12a263b88735158e094482a8a7515ee2dc428a8a79210a084484a8b41174a095c5db4a85958e094482a8af7155a095c54446c9883210043648a8894eb2bdc0148037056e0b145428a75151e123c5514a8595ee2b1c8548b9d150a123c5d4508988420f52740d0771c1d2f0e04683e8977b2bdc01483c496e329e45b84b8d8a6e157a581ca8f00962ee257dce8107d129e656383a107463c5410c8a7916062bfc57d8ac2960729e456383a107463c5410c8a8495132b1c128905516b62ddc59a841904aa2aba542d0a3150a2b541618b7e950b0b345de4a758066422453a4a7995ee29e416783a121562b1a53cca79091e2dea53cca79158e0e841d18f1504322c0c5ce8bc31cca0adc5c14a79958e0e841d18f150432086c57b8a7915122a8c73282b7150929e657b852107422b1c1d18f15043629e42a481fd008e07fc10c83c50ee21c1403890a3216a42b42438163056e2e3285acba9056e2e5a53cc037005629e2859ca01062e289a849c6730ae92ef615b90a315a12bee15c90a315f52cf6045808d167a424c5de50b180560f14380806ea15f09f41398591049d42b61d090ab87463c5410c8b4ea14f1dec39350818e0a01c211ace83046941561cf83a10746092484082469d331bd42ae47df828e1f7c74c8166976b012c0384baf89fa07da5d5c5030c612e961cf90a3174a2c0c5c182bd071a2eaa5d2caf7073e00dc85382bd056e2e945d7838b04a241525d7c037210a2ed45d79095078942a610b9060974b07fc83081ff074242a41978ba4a153084454050a7a1462e4485381ff0422418454250a7a0ae0e7c1288b1f1672094c1c58b80a14b0b145a550a3873e0e841d190a1855a0aac27e909f802e07f284ec095049d426e04580aea1331bd42af46c98d920e7c36983a10746094484b84fb0b3a07f400a8246a12f0e7c1d1825104ae092459a50958a6e0e843b486f50ac20adc3258333169d2ede1cf8e0f057a09441c48bb6a1270e7c1d190918b360284127508f89e21582846c5870e51422e2c483e8a11300a40138ac29f733ee43a8508788b6239637b877891c312dc25c88e091c7238c45884b511c93afe75f8e0e914f229c18988a8a10b0e841d190838aa601840fe508189f600540fe507f8e5a1ccc39887730e161f0c1f480af088616a283ec16300e141ee2f085a8a0f3015c1f14ea580ae3a9283bc709015d41d61cf83a320dd2c7e1cf83a31f5d2bbe227810e958f2b1c5774b1b8c2a0ab2563cac716360af48328b1e8e131c24398507384a20e22838c76f078941be04a8246a0db192c199506b8a6e012c1eb50698a6e3c32833c54707c52cc6306811f08b52b1e1cf83a1055a402430a8ac705b22cc2832c39f0719418e1d0832ea0c30e841d1805503e9417e2e285e69dcb1134772449d896e12721ccc3990d221caa82ec37106f6285282dc74b0eb141663748f8d837e3e3251eca3d20b228ec22188d6a0b3111421f88d0947b236451e844114a5415e01b9055877e3e767ce8e0ea0a313f41f09050a0a707440e78294a0a311942574fc38c3a3f0a173c637053e0c341734cbd997a38e416c8d129feb008479f8ff4a09f3a2c14c823b03d6142a212c0d10849413635f86cb0bf1026e04d80910839412e024802b00e21c041e050058dba401206ac0d301aa0082824cf770759411e3238302893b051c31a849ca08b083467d50438a420f12791cf230d59410667e820f1c0140fe6058daf042233aa765c09503a23b2a473c8e714b140f621f8974a077) (ReplayFast.packedGroup 6 0xf4422d85c3087e1b9c304860b0e563ff2066c47f1632155c5ae8513006a0f143b887050e2a1d9c02686c309b21b3426d8933126a24c449b881708e6033408a8119022e2f645c590270c2a2ab434440cd879e0ec4267813d019a1bc40db817507ce125c5398a9d17b201b424d8441014e1c8a24bc4cf092e1254538872509911bf630a86308d270d1c123465584c62c02211c7690dea1c6a026c557009a2cb421183eb159e2aac578803f090e2ccc1628b9d1639108e37e8b2f1632195459190e50a260f143b3842316560134596847f166618143498b270ee61b440d5841b081e2aac59482d7011a108459083e90b02162458b826d0f5e0a6412447af868e0b1c58e46fd88462cac58c86551646439428983c50ece0134596847f166618143498b27076240f42c28729038e2bc2349cb19076240f484a8403162e237c5974655809a11f45964423809a2cb426c83bb1dce2c7423690e0809b013486f8b22809b2c64258903d0d861b342ab851321ca01341f58acf15562bc40e38423165611ec34090dd2191108e1d88495078a1d9c379878f167a1ca43068b49163901368728513163229ac1d8903d09b2133c26d83c50ece1dc43b686f30f1e1c543cc90e721c62cac24a845b08b221fc51b8a4507ae182434980cd009a108c09d8f02884704f4783865502ea06dc0c886fd0f5e1e8421184e2a1c713641dd8ee708e6438a873c4d90232045c5958bbd16393c0e58c84d90aae25c425886c30d9a12547818b2b08e61a02872c03715e1438e58e90e1858e2cca86fcb1909621b0c26c86cd0aae122434090dd149211c424a8b2aa1bb2ccc3278b2ca1b7085c1768330a19b2b443bd873296c3136426d90cc9633136426d8b611e822c6286cc6772181434e1698acea07b14c429c8537207a14dc26c84db1e822d82868c017055d423626c84db211940f681e8b248b4f1f0c2d3508d970e3d0458e507189b2136c54a8f4114f940f626c84db07b93fa610b8f2697a708141088a7c978302541254b6584222a0a5a4c03f17392ac61f5841b15612ce602a9024966f0bb41564ae9806e0f12550c4db012e0fd24f3c6f31d89237e0e5850f2119157638c83a889e313c42ae43eb87d62be222acfe91e190fae1f58b7316ca2cdc22a8ae911be136426d85390a6e434246fd095169200bc28a88df1542434c1088eb90e661c0c3b7806f0fa203bc5e083f717a5237e26d8515212a2d2401789e71c1e1ccc397870b0ede1bd484d83c50abe039c5e085dd07ee237a4f3c20f040a2e9c8628b2e88ab115456749e185da07d23f9c0490fe5115659b83eb212a2d945a48b73014a1b4436185f904ee115423a8b6a88ab071c28a845520e22d8222ac5870a6e11541fc8b6888ab0ed426c85e11672278422a89e69f7f1dc4386909a966f0fac84a8b369693098c12a8b4896cb0fac26d858f07ea006c007813f159d237e51e8bd287d72b3c57c88df005e2d945bc858504c612341f58b7c91bf10545b986c30d9a1234240868111be1774017851516ba2dbc5be83c51f7e193c3b48a830dea08442b248df814a06ac0cd84db16fa2dbc3278fbf0212237c2078b689f7f00ec1628b4d173b049409f471d9f7e383a262c42121590fae5b286c3159e122c368859f0bf22dcc23a80a50356066c26d8b5d173a0fac2f08063207a2da21f5c08d0a1e0f145ce87670ee21dac2f087730e1a1f0c5b58ad707d62b640598e7f098a03240d9871c8f7f1efc3b98ad6a1af425c5834eb98a2a3ae286ac5151c1d434e26c84db00960124868cbc71e822cba867c591049943365788f41160d432e0e186eb075a3b3c79e50c989b229548138a48967b13bc2758b3ca18f08445da50c58076085c78250c389b2136c5998f411791430626c84c2a17f16442df50bd9eca179a85dc6152173049415850b789b242d6522843f148d42b6027854107a942ae306845aa15306f437184e11e621972851c147037a12d436e8f4d09c13bb602b8eeca12f136426d8bb8a12b136c844c0a10b360fd2842c615056141fe4738a54819f005406140cd819a033c378507b9f4e1a92839c4d9177941c626c84db07ba0f7c27d801507e941961a38388a0c30c0c19950558406412a7e0c0d11f8140f60848450a05f402427147978f2e1da2469c4db09b2234c5228441146d40567b483ac9de31b9c2228ef120133d942f44fd78dd20e9a7b4cf690ebd3eae7d386a69f3b192c26c84b9205d3c1602a80809d6b0bb41974ea5a0e21eea5dec3bb1dcd2ee602b83de976f1b743564ba58dbe1a3c7d54b9d8b0a2a2628c8a88972f073c1104b93a07a25ba5c8c6ed0d112e0e7f4855e91c7195c104856091c323844714b81809e078a5bfc5491585078616d81e096e302342c2907e962716445894b41868e0bb41554b3d88b6001c1eb4b399d6a41ea589c34704992c0e27e81fa9603143c38d8aeb9f7a383a573c41f088d2b6604680ae811302243784ad7811a2b2a568c53700960f52565c58507d1104e29b8412958f161c12e8f0495870bb40fd4ab98a724052559c5370ac11ce639c8e0e955b0bb41574aa78c9240aa551c1ff065d1ce639c872e953f00dc8214a8f8dca0ea43f1865894df2bdc3e28a6f17060b0c56c4a6f951e2bdc3e28a6f15660b0c5534a999f661bf43ac4a97836a3f5a537ca9714de2b2c54b82c31671))) (q (q (ReplayFast.packedGroup 6 0xd1c124511d89721b8c272511b82a60c0a791c6e30c522cb41c28f22a037406c7cf511980c6088a79bcf3709c5445e0f38220936f1b8c4db51158d4a1ad432c4bb78f662eda889c057086944461c08f3ca21f06741814f6d828a0ba23cec6eb1eda1e727dcc1bd1f71443637384e4a06f1b9c26e4fb9a06e12e47dc4ff580963fd45c6510b817a39ca884c4b9144d15760dd813b06f215740b45107825a06b287ed0fd0445441624984c28e731ce45c0510382a60c02264c03d0991440600b807ca1ff0b6c1994b818a822e0287ec1e70665277e4ef89e2a1f706d487cc3810fad43de3cd875aa1eb00bc384909a816300bc05887098e12383a390c1750e421aa2879c13b02c943c633f857c831300cc707416d88e63a7a0b4c16d031205a2877c18d0305135636e84d4a1db0f8406f8292a1d71504027873b03c543a62618469095d284e5128a0b062224e24a5c179140523263728f9a914f232419188a69193232418588b09243252c191830d1241252e509830b1295439e69e82d1191d439602e81fa9f3706ec7cd50e38126030a870c053095d437e47d813b12a1437603081f8a1b71c0403a50d194b212e4529501b81b6406a39bc7370abd40ae37281bb205519761d487e30cb9432602490b0a18f017c25283e2a15706f425c8637028a1b8c27287a50e2e1d343ee82e902ce0b1c32c505b95de0cd282bd0230495414602a80530605409e1a38302819f003406749c1a04e270418389cc9213242c2598908a09f272418d8906a08b0d1c2fb49df897212dc4ef49e3921a27ac25a89e28f2300fc3c8473b8e761dec7624fbb83863eea81dc42900c20f8281ac9db06522722815d03720b60ea25fcc02717f1409e186831d1375406e04a82929e9b3d3427250078346042279ecf3d1d9e1e727ddc6eb1f761e727facf1b00dd3fae29c8bde9fc3012c8584fb38036030a7d8c1e7060126264c588f7096a26227cecad90e1a1dc45b540b58c6e1972058c0b5000602c27c8c0571e2d3e3e38087d093e327c431489ee86570cac4824a3381ae0a4a496c92d063a0c6c4a5492d94660c8c4964f13870628a2781c9c91dcf0dec4ee49c7851a176a4e1c9c306f60d9c4e349c393860dc44e74ee58326067c0844ecd80ae0f825c1cb8307893ae62148a729d6714e42af4ac385da43445614e5d813a092a5efc5131fd51f7e25b87de97b3414c7fa4bd19e12413a530c6c714c12f3e2838e5c934314644d04655805e19525e5c52120ad2e9e81a8e008e27110c3894ba3837e3e3a26ac37109a92e8628c83be9503150c5404795805e1e525cfc5131e952dae01883c48e37143c38d4b658a1e3aca5a3c1c11f21299e0a78a6688db19242364b3d80523ae255cc20b15712cbe0da8fb2965b06dc7d843c3875e0f0a3cec6eb0f392ca6137901a964f036477248298326067c087437586ea20a4436836b106120a61b6838110510dd6432887b06ea20aa590c5130fa12c7629b83d6962f14741e24b0187de037421a4aef8c92401a574c5430a8a1b52174c63705d12b0604a80911d15235652688d5088228e255bc03d00f92ac636586c70c423cca555c05f07bd2a8600b814d20a12a162c983f49503162c291850a94ff08740414a738a960f82538c05b0359299e0f6830091bf084c82248a39bde21fe60980ef18d1205e40b8cb7057a324a40bc2d3057e341a3f8c53903c51f9e1ca820315011ebe7e182b08f5b136c06c81ac88db40ac0a9846d09591d8e0da81bf0376228a392c5d10a151c8e0db86eb1fc1183637587f08bef02541264497836e060a23dc3130622251a0cdc1ab03362bba211c7ad0ec63b32066c2d9058e2bf2026c48908fe2c641d8903d0aae2d7428980cd07d62b3c558847b084601345608b0f17be2f645c781c7006e183478985810b0a2a845e54113806e2a12026c4230aae0334567847b08fe2ac45ae855707d62b3c24b8b19009a0ec408990c50e462bf458685f7092a183408f8a7e8e47144c01b83c50ece1dc43c78705218e2a6c5438609892a2cc224bc513163201341d88f9d0226431424b87bb0ede2ba42fbc7e714f5125e8348b6515f1108e2ab80cd159e11ec23f8b1915620fac5ae804d1cca0bb4089c6cd0aae1b0c344851302262b045878bdf174600dc107841117a2108c77741138226432432b8411156d044e36886c309b2136c2ab85f70226195c5248a5511ce12545e741138da21b0c2ab85f709b22e845d38b9f092a178452340cd96ba125c066811320e6144c01a83c50eda1e6458c83cd0c1241cc36687228227044c08bc2c31699044e58c80cd16ba144c01a83c50ece1e3c08b8afc819b11fc0668b8f05862c3a066c04d019a01545ae847f1632144c01a83c50ed21bd43b38e8309b6185458781c7059a0b4c5d18bb3042e436c1768ac30c9607d415782ad09f641a413f801b068e0fd40ea8b4702262f2a391d03b126d18267838b6a822f045c23982c3161a12548554497809a033402a8b5d08fe2c642898035078a1da437a84d9092e184c233801116de3e7404081ff20d1132602a807c892f132458c8497092a2daa24bc4d9027625c2066c473019a2c645ae8513006a0f143b486f50ece1e3c37984d90992057454d84950232125c52244c988fe2dba24dc6151559125e0de83cd207a133c366903b02ba12d42ad8a9b14ce) (ReplayFast.packedGroup 6 0x35248e949c78a9a271a6b5cd6b1815361e2c285871b0d47d68f9812f825e27628f9c9c90c1a275a8f8c98311ee0ca44c651539cd2095c735508b9c023de660b821119f9178e3ea85e29e3335247bc4f01a2a624e26a4c7d52399337e047908a9847013c7804c058a3a35225ffc20d17fd300628f8e0497fb145472d4bf199be30045fe8bf104122fd2600cc01041e08046024c019802308a66fcd6b0426081c1068cde9ad735ac669820b1a2d35ae10882031ad5351e28c85131a8d3b4628a851b0a42394a6b6c54d03f130061028c009a473b4428f85211ba930566bd82571bf9300e6918c1518062fca691cd231e323342691c21104063572614cc15041e2fca601c211040a2ffa5fbcd2318522fdc1028c029a4735b4691820b19a935b610182111ad947be3bf83e882ef24dc4838927124a244c0bb8934a3db3544605820319d547ae6098d5b040633e28f4cdf304ae35e28f3c54323cb148c2bc51e39afa37041298cfaa3c32a9c26151df982633e41088dfaa05f1b9c81751dd9356269c25989a4a3b726ac4d384b911f54486649815b1a29436e3e8802b21b5397e0198bee9aff14647744d7799ea098c63249c59afe271250acd7504ae33ba1b9ccf104ae35da1b4c36912ce27241b98a149aff397c6bf825319f925a64798968938b35cc6e1825719d91e1e3739008884b1e1c212436986d20df41b589c486d325541b4896291eb448426148eb91d623d24b4d16d12d123ae19488ea94231b2c2a583bb2061247e0e181bb103911ee23d8a110652247a81ad035120d125e0ba8496a393288c8e48a24a3b3148486451d798d237ec67c8d7b23ab145487a51d38dd20eb2515ca2b096e24aa8e8cdcf179633e28e7c4ad2051473637485e6a39736b46fd86511bfd472621f8a1ca38f12e45114ecf83861bac2728ecf1de9178e37485e2a38b1ba42f191c38faa3de2885c0b9221543d612a90f4821706540d1810aa38325cc25c88eea37f275c25c890691e745b40dd81b511e546f605f841ca37711842615199826212424afc6c702f246641b148f592be0c4447a4a1188f628428dcc4b1236146de29486fca2f71b4c3688595049e45ec04c81ac86870ba40c683428cb718a432d8fde8fc7110450e465b8fc6196a8dac07d044546ce2dd917092db07441394659864619620f2c04f03c91d3e36c84b909c10dbe1b7837112d91d263a4874ea363197c81441878276061a8d7c22705e6088a8d6c2d3199932ee65d8e070586342a8d5c1c309c946a62228938a34f12e445551a58646249a467d1a5119e0c8c45451a586360c74458465d871a09d2189c637062619728d1c03900f946867578e9ea2df17b48b74ebf9d7e01c28cfc4670921467689e830291db0c8c18d8a2691d723b418988ea9873324c0178c38a337113c20e5153a2a624da8ccc6d30da204a48835197847a028a4a5c17b1295465637483a8a3270bfc10b8302a2f702748bd5191897222128c7c1d3025a280a8c6c5010a0a176a8c5c6e507510b960a282e4a3131854157518781b210d28c2c6e30dca28ba32ec6e50cb9460e363826b06be45ea760c0291d81460628c8fe0a2ff1184255516d838606dc0de88ec9ca3112c8b64e179ca20b1470b517d923636b28bdc595049d45e67088222a2ef2bbc81451758a4a44c28b9c527226144ce3739132a063152c1ee5007832a401a814d02920612f3e5338bce8cbf0edc32f496586ce0de41bd8964822306540884969925606c44b4515d8c2a45728b8c1d104ed27ee25989faa29b02fc086418786f245347ea8186a2df148c898516d8da61b1c36886c115d244c427a85daa2d70de44bc45078a3242c2231c6c70d96141c3108463004125ee1bc837b12f5457e36986c70da21b048af516986c60e328b3c093012206b28b2c00d001e03928b1c05b07c145862ca824a9ecb3d9481b515f9e4a07f27f1c1931fc545767dc8490a2b7054c7dc8302a2b3067c1b1513d832a44f28abc14106053d3e7a783028cb312e432c515580a605528a9c43f126102d618b80b4a02707440e781d320252146428884f0a1540ee2a5903aa2a3150c2bc514f80320f828a6c1b506f20ea28a5c1cf043d452620d85faa28f13f428185daa1df04ec1bc81b107521d743b087170e3e43ba8a2c6311a09053e17f82fd029e07e272ec35d1cba0d7a89dc6dd227504460d18110a27b068c087511d8d8e1b2c152913d06053cc6227810c816b06f488e8f310169450e0318164816b12e437180b4a283117c25546598db206dc32c513f87c22a9a89ec19d06c544ee09d9132a273162c2df5137839e074c17e51358b2a2f0232cc3850cb144ce0d884e10f4a1e8c38b8ed921df43bc0b346598c52196427047e98fd21a9a898c5430ae91c962ea87249fcf13047f3512f83ce088a7f3c45f077712ac253815107c10ede1dd83b7094d3ee60e983bb0c3e142a4e9c4b513a51ede0f387b6825f275c21f89d0816b3ee40978fe70169204640788110a1544b601c8080a2570b5c6a25129858e341a893c61f09211ac60e881cf1465197e73a84ac8cb7197c358865a9e1f0d1c15547dd8b6e448a35ac0e50359137631486e309ba19663d287a30fba1ecc32c86b51e1d449604c824aa247113c2fd4f9b828e3e6a7aacf550d5144563ee87b30c524452890c46b095d3d3e7c38f4ea23f)) (q (ReplayFast.packedGroup 6 0x4bc62c5858d0da91ad68b386b4a2b719248ad4cb7999e324c1628cb6a5df16f42da850a9f9f0a2c7e790cea5db3c2428585911d154bae35e8620a5d3162c2c88f74931b23dc4c58983129a26344c784b922212eae27a8baaa2ff05349704ed18c7a45fa6a3c6cb0d821a221f9c0dd07e534ae7688d471a56143c69450998e5e13ac84c49f5861627d2973c24b048e16641af52e5878600c47cb52e38c7e0c0a970c63d09554a463769290a5af164496b52df84da406296ec5130a722e0a96dc27d012a09d296cc6bf0d9617fa96bd0cf0492026414c43f387e61cf296aceaf1d554b4e06b8298a5a303642e6844d0e794b3e2c8826f0bed4b3694990488fcb1f9467e825f18d94b2e4c288bd00d2241a88dc64922354b266cf82c31965115622a8b20a58f08fc34c836291c714e447152c582c62ed283ec049040e41f2961c42715553dde21392669cb315b49254e1589fa13dc2ba4cc583f63c5402c8e8a8f270ed4025849500161e4c22d4cb5858a0b5416c8cb4997332e416182d31c2932e666282bd197138d60f3829881e73ddc0794965862235224b0c5cd07b610e21b7ce59043a38d20bfc17f12ca0dbc4b04fc789b23f1a960c4fd09ee15ea159cfc3056549ce2218f189fb7054c3248eab0606079c19c418b843645bc14c40f9807649ca079c0f3031603e27bdc6df02ea2a5a266c33906010d162718fdb099905ce1b58f7b02e60d1295fc5cd089217fa95ec403086d4aee1638cfea573012428990b08f973d9c78a85fe86870dc41a146b383161acc3e550098402080c6054bff97fe3542618c5c50dce30c42229008a56f13ec28182b1029d4ad62b585710a151d0e3a180aca567140427c8574a56309946204e2b8a4214547154e5b8a32144c28e8e5a980b144c60252af88421fa2956c50109f215da955c4fb09ea15d214dc1d105354aa657790dd2205441e1d0814b220e4a9e31f82fea54b1b1c1af52a39e6617e2059c02d02fe02ca950c51b0d921e5294fc01b001e04fa94ec6ed0bf93dae3398f6a8397072c04586f0a53712547624c238392308a94cc4d909b64a3a94bc421092a28da8f7c21b167144567cb87d0a0d7125483547e9a3de2a7a3a9c6df063a1f5c3ae91150eb51b6628a8211167a3ef45594343861a0a7c34886d90c521fa43a58753068540160db9004a52b18f425352938c5e18b428552919e6617fa947c54707b94a3610d857ca51725cc09d8936a50b4a1421c41878636061a944c54720f149e62ea83d908710ee61dc852924f14a1e30886130c1e06942554fa98d8217348a89131043a1a121d4cfa907514a160d184aea507151c25752818b9a1cf293fc0d9087149f689885750a8e10e2268c4d309a2293293dc5450c82142a7dbc03d1f6d49e62c7850aa4ef1e243c052758f321de23c6c06f0e0a1e32939c127004149c6379906aa4df0094037479d83861e727cac3a10c7e1b522d9c5b31f2949b62e79226a4d7113406b8e9124cf018493352698ada159c2854be597ca07f2933c55307c1499646e80691279498e4ee862913b5498632284aca4b3173c74892590529497e27d84f50af5036e00a80db03f63a4292ec61b0c2e1b5292dc6410daa186c257525981b6093292bcf170a8e458c0308e908f1715240fd476b8f161daa308c6110c1e1b5292ac2191e6906160d9838701560612929c37f075549463768ebc9ebb03447ae524f8702125a926c5230ae9492e31d86390a1503de0df80f6a09318f426086809d3b2b6474e8ad681ef412407b4c318dce070422284e480eb30c41638c3e80e718f4256400180ea0004039455d863615726aec01707c1277e4ef8d5d041e082466852498a9e1b52923cae90ae9491691f857ca0bb152410f4367a0ba0d9a818cfef053217648185243a0a6008479f805505310a6e0e7829aa48306fc78c4a1b837e0eaa1b3ca2906ce286a07ad04901e948fe10f85490ae9453e280914ea47b3c0c789c3771e2548ee4e191faa47313f48b1523789e613ec2df523580fe014402b843893bf36bc4ef8ceaa4670f74918c3e300b61cf2917c58d0b7d48b636386bd0bf148ae7308dbaa4531b1c35e85fc809b01345b952278ae6489637685fea447151c2bc52218a4613ec2c682330aed487e2a19092946b1b9c36e8a34a43b295c511838112e535f663582551af9486e01383c4a30b144c5b549c78b2a271a6a3c5211a8d35fe2cf8d7ea28319048a0510d8dc246127b6c3171ed92a863208aa0962f00ac58b47958a361e52881c649220543762a990dca1c3015c87047878f0e44326aecd5d040233ea8f3c5ed23cd278e25784c293bf08146a8490993c6277c4844ead9d5a0efa7dfc0311f7e0f1290cd1cb0ca6195c7015217953e1624047842123dd485608185fa9cd7004400b80809cd339a48a98e6b04aa31b2909c2051abd48462a185270af1483e081827c8e7f1cfc3ae515ba2b63a7a906c09d06a604b40be520b802600640405209887e2222903c05714e548162a185daa40733e46fd82051ab548060b587198e320e92216c54b085a3b328ffc0551ad9279e4f38766a3f747ec6e051fd99ea37c41028d58a3f733b41028d52a17b36b46d78c0b1aa2082c8ed50378dce42f481b51f981ae04227b3c54d03ed178e2f191d2945728ac51845e78dce3d9c2f351f7933626ac19488fa9a93) (ReplayFast.packedGroup 6 0x73c0e883071c0e35946c282df0502064203dc27b0506215403d8381104901ee03d827b0506215417082e30a1213e431883711b890b8e18281cf065a2124407814506f60dc47ef81bb05c633b46e2875d058619d438b914304450b8613d828310aa1b7c03d825b073a074c0e78b970aae203c0dd836b264615cc4248853062217148e98da10bc635445a88d8f0eb21a7c170872a86d714240e984f922890a0e03d827b0506007c009836d10620de409f836b10410dc60e98e2286db0c141bd837103a209d40e98e2321f61d6c3d981b50dbe167c5db836d0d490dc61bd86df060a074413a859f06e21f5c3ad87b30d5220ba1b8c1bb10190db60e981d10d1a1a441ae886884f709ec415801f0026205409f836b82763282141c28312d90cfe0e981cf065a4c8a171c1d31b210a0e0e7821f017e4d2a13dc87b070a20aa03dc27b050621ec426886506e225b441e80bf00f50a0e17186af050609ec28484f90a0a073c280885510960e6c36f8d5316ae33b410083a70ec21d641b681bb10210b8e141827b06ea01ea141c27b04b60e740e981cf03a2211c41a883b06d61b7c35787fb1aa62d5c6b98d91018e06fc9aa8283067e1d843ac8191073205041718633060620e2389c78319bd135e48f8877037a20521cdd35710990db612d839d03a6073c0e88d531ae636440ef828305020cfc4248399032218cc8ab436b908e0db441d427b84f6211c1a088631062096c0ef887b039e0de46a9427b84f60dac1bd882a86d70e1413dc25b04f60dac0ef839b106909ee0e981d106ba1a341a088591092217441381b504f50dae0e78cd503a6358c0e8835d0d1a0d041b5839b06120cbc6b2439b907a210441186df036a1c8213dcf7b04f63eb21b5c84d106a0c3c1628faa8683074c0e781d106ba0d6c362910e84f7167c052827a80f700640e7801319da354c03d833d8406303214dc0a51971096e42b81cf03a228cc42b935304b61ffc228425b90ae0d0412d86b10ff20a6c22087ff1015096e1a0885704b6074c0e781d10d62414c14986cb0d8e067c809836310021ff41b583070f39096e438834101ce215c9a9825b07362d1c12d81d303a2365c19e8d7887371ffc1cd836d113d0e6e82986cb202621843ce8311103d096e42b834104b6074c0e781d120a63adc14986c722b221aa14dd353039e074475b889884b73dbc9a981d106ca0a6c433825b109625b413a80a50b3e1c4a12dc1d107361c4c12d826119cd0e6e0e8825904be339a1a0c85726a6225c3ff889d0b86135c0e981cf03a21ac4829829310121fe436586c7018a067c809836310be21a443b839b03a6073c0e886e9037e365c6bc8d59067e0d0416f82e11de51ffe0e781d11d6d03de06480f68ff3215c9a987f9100e20223fcc85726a61114221889686d720043ff836b0ff12d1e5a38f6f100f10fc403535786da212a14dc1d303a20d6c1ae819f0d8e0a6a939c1bf24e54d561b68a1aa6a7038c2ec829aa6a3300c111883ea69f319412a8cf4a39b170c21f91cca69b074480e472183a209d4139859f014a1c8265cc59f22e11eb60e78d528d5f074465c46ad8dca03da049c3b701b20e840a9864923261eb48c78093021d1aae35686af0d554d2e009801900f94d262a4821b1e4d4d1e24f8feea68b0d7c1ad8599178119be26080728cc7198c33786d4a68714e428a82050ac14d06290851319f54cfe36586c10d014cf631d85549f571b7c7d583a6a02b388c6e24c23876e1a5c34c9268912b150461148878b9a48920d9c1b7036a06cc466415b82b6057c60948758dd2405240dc3b70c5a18bc5e843b790ea225440d83b706f63cf444344238dd6108a98fc21b0af1402621d845090374c7c40d4f699ed20eaa5ffd00917fd4cee2a0811918452a661cb817515314ce631f830080e300ac03853379d0e2aca24bc13b092d108e21191aa9e9b06f47a653359ae233ac12b8db0a66735c4675825518b538d606b8e34a663169456c52738b8649ca448cceb1796368a25fc4bf0f2e0f02440c6e90bd10ede4439331110212c41db881b110e12e44484fd5870240447ea8fdea66312d440d532f84063022996c1b502ea060a353c68f0dbe1a9a11ac08d005e148412a8589078a08d43b3532b81562a5a993d32719f14ca660a8cf8a64f35ec12a8c68a64b3a9483453238c7e0bf2667c42116d61dfe3bf8ad687d30b541698cce879f047c1e087670ee61e3c37883e9079e2cc2990c76f153d1b26014851b0d92383a98fc31b10e94c7628c87d09f1f148470740719f1e01c298dc6c50d7a1a120f2c54103c9454e2cf9152997302fc1394cb5996a32e27ecc1b91fb142ae1618c1a862f0c5c85543b78c7a0eda98cc5cd0865341e16a8d06a62f13cc27e8567254526368f8898c92b315744ac495793e644444ab5109a212249a98acf5908b94c4e2249266a62338e469e82c91c914c3e7f7900117713426008800f02f9325664a82d5197132566848c9505823212684c2bf05ae3422986d00114e60a62985c44b2613100c39e530784da0e4a982c52925d91dae3b58446a6070e3413e53018bfa17fc2a38f38a5ff44444a852fd8a9e192483c519782f6465a97dc43f13453cde0db8f369e8706dc7a152f98a9e18f483c52f78b320d3c12752f580ae4092979c38d1a0943e62e69206976f43e41c08bb70eb5)))) (q (q (q (ReplayFast.packedGroup 6 0x3e065f082cf161d3dee33990c087cb136426d83e49eaf0b3c57e4f4d85760adc58a43e58a8e0f92472c495253623945984f3f84fa09dc11f838c9e673ccc18f8319124d3cce47d831b13353c2658782cd15c93b4601d813e9d97149433a92549d1f15242bc4e8994ae39de525893c9ceb19d46c1c4d920512f6e6c1856096f32f6c94d8bc6953b17845bc4a7d953a29f494d8a9a9ce7164413685be9cb32cac54d82031701381e26c80cd177a2b4c5714d858c0a181c6c28b0c9b1716142c38b09212a2bca6c2d07315f9292e25a8a4a9b07081457c4bd383ba2f4c1058a7a92930c6c4a44d4d971612545c34c2d8cfe0ce25ffc1471e992b4e5ee82d9161903360668aed158a0b1456940cd819a2e641618b14947f01240258b18936b26d431489b29437144428a8b148cb70c8c32d436d83760d04189814503ba155c88c836c90fb16c42db850a86df0dbc6164863a1ba2bba430ca3f097224c242cca37096a24c2423c2210105211608c845a8f371e6c0a684a89083149433a86fc8f0b193c1df876d0ed21ec437a878490731a341b14815815639da13dc32306160c6c13d4813902a0c1c40948039cf61bd455c82db1ac91ff60ba9010896f12dc7cd47fb9b2e37d41628cf48d4b30f462c82c518dd0b8617081d3003e004c3528cff19d20b1c09f8c828d4b1a9409f92c88d4b0b1416c813f193914060e984f99b6633ac1628d8e85c30b846c28d8285c3074c00c81cf00260b8441c8c0500fe19d427c93231b16216227cc83917fe19d460242e190fa0b843fd883d0c4601ec1b2850909f218c442386ed0dbe286c3ad87b31d2e167c352868f10810b86280880304b614240e984f9039e18c4422883905c2155c9918d8b10c21ff443185c5018e1b6c2f487d30e223f64409484580f60d9412d88450ff6211c2e28d4d106a1694920883c9a9b1fec4228d4d1079217e0e7885e8a03006427c81cf0a02004c6c285752369361600c81cf002601f442fc2230cea087a41fc6e70bd1200e21e887d107e200c2e692271b05200e4448803088a221241fc1d3039e20fc6c28839255a19d433082fd1b1621843fe844510bd362e12d81cf1fd9361642287fb088a210a41fc43d10fa073c00985cd1b061bb42ff8675246a0b8c41f4bff839e2ffc18c8cea9b07142427c863099cf2fcc8078c0890fb200c6738885088221f214dc07b06ca203c14d8ba49acb41b42b04d4d84b6031c2e2807b06ca35326b1ccb3193a0b146414d4da4820a6c82c41859db20612673c88510e201ec1b28f6e99c730f41668c3294e3148c2df405f80be29c266ac0ab1f19333e050859b049532e669282c71a0532660708020992b0df47b74c5582ea3d5c87b90fa989f437421b9266868b05d40db83448f37129c5778641055d1aee34783d707a614ec21086bb0f363e021ead0a707a9117608c845c980b140427c857a86a30d441c64bd98bf22f4636586c10d052f3e2b988868e771cec0f245658a92073c42445638a924c7a273c56509ce158a549c02715252d5e2a5924896a33a245c043b7876e4a425a3c3b725d92ac61db930495030edc9774a61876e4c5a51ac3b72005280e1db8e5892db0edc96640f9876e03e24b0c3b72569252e1db9292923f0edc93d48c9876e4a8a450c3b72485227e1db924a913b0edc7cc489b876e49a22d9c3b70b6522661db910a912f0edc7e84881876e252a43dc3b7231d1c961db872490f30edc5584877876e2a02436c3b717b103561db80d490d70edc5e84869876e3b2a433c3b71e1121961db8a60816f0edc05b485d876e3cca3fac3b70fe9215e1db8e8e90ab0edc7394853876e39d2426c3b7140500861db80208a170edc28546ab870243ec7d386aa909720a4051407580ea313a30dc61b08cd21261db8e9b0b324a4a41dd2bb19d10b86170883983fe073c9058c02906321f49048884905f06ec900482b8d8e17fa413c1d3039e4b8a354c4f70d511a9e1c086a6904b171444048238a32333a410c0d92615207e1b28c94902300c41e0480f87023dea406c4d9250d202e292921e8d230254348439d8a120e721cdc63907350dc622f837090130e4c03d4807806e3e3a400c4c11da11ffe37591aa8fcf1f9c57b47f981c225823d6c52118091e0e0df91d28e9f1bac51a43f38ba20fca390c3b704fe096c79f46af844a42f2231c50908c51aa627e915c8d3f0c1490c41878376061a348d18322690e763218bce873713f47f34399863643ba1bac38522750dc627e913e86db0ca4464436b83621d3a1a0c31120550b8e5ff8cd119d6081c5f942e18a1213e433a863085bf47a467a42dda69e35e2141c0d90e790a0662a8253187909ee43c833f10b101ee13d841b00f607444e2427b84f64d3403d427b84f601ec1bf8387105509ee03d887b04f60df4418427b80f6096c0e8827b108e1eb40ef886306823f24436427b80f6096c28481d309f2074413d886d0456360c671829f058a218c6c5833f0c6109ee0e88d7304f60c1443d81d303a20d6c41881b5074a1d8444d84d30682218c0b7887b106206d412d839d003e073c0098821027e051409d81910502326213dc07b04b621ec0e981d1050608ac436835b0682226c0b788631062134c0da830704f61d841d2428390f6074c0e781d11a9a360c6c282dd10c60cfc4508329104109ee12d839d03a6) (ReplayFast.packedGroup 6 0x1b0c26c86cd16e61a041088b191f424772003c1131506013454681a7040206ac0038b8b1c0e2b4c54d820709162d245ce8029177e2afc007904307d61d9c3b88b7f1cf61cd45958e59040609fc5e581db04a21a4c5a2400782262dbc0d5813d1506001c036804d16e641ac5528a9105b2122c53b406d827a2dbc94d8a83022606ac00381a7040201b4103848b170a2dfc591406d827a2dbc54181130356001c24a804d034e033408b840900da058421083d3008e012c08e416182c20b641fe8ade82c301341fe8bcc822f01345e282d915b501b608b8ae0800f01341de8491006e410c3b3878f253612540d38201026a081c116860508b6001c1eb903d16e601b4543811d96fe29f2036c495006e410c3b3878f0c0a116c00383d7207a2dcc1e9811d08ae1db43cc87b10ee21c1494d8521151a0d940d3820100da05841a28b7f043229b41f3864b06710f9e1eb853f0a76133c1f3434587ae14fc29d84cf14d60d141f3c4bb0c561a3c36e872b0d763ff21a2c4d90c5212e4531406d892a13644a088f100da3c1c220864d1e6d08b602681a704022e645528b3320d62dfc5b9413d8356044c3798767027a2a7c116413d8ef21e6437b877d0e0a1c545b784950356071c1d88113009a136426d86d115da2a9408c815d004e04f4025800b08b611644a0893f00da3c1c1f3860b08821b8c1a246d185b22b3a116c77d0e6a1bfc3bd81c70762013454681a7040204d4103848b178a2a445c2851f0c0a00a40258b4915760fac5bf8b230a82080c39381e31c1e160413f822d04a2447c59f41ab96de2a0c0268b151b0a2c3424a8a9d160a06ac3bc86f708b6046457141ab96de044c53d804b15062c3424a820115fa2a340d386d103564a6c83583d715e22dcc29882ed04322dfc0fb80171e1e3a2a54ecb6f022629ec5418b0d092a080457e804d162a36140d38b170ece1bcc3c7929b20d621145788b73158a2a561038b7e915f41c454a83e516e6193c9a1419b95520f941f54113915e066c5678a83009a080401d813f173a122c08a8b9915fa2e2c5c286050a3e044a457ca83009a080426d88af00762e742458b9915fa2e2c5c78b851a9a125401b8f911dda42345b98531040a234e3278bde915f2b3c0cdca83009a04d44578a9d0922136c7c8804d15062b4c26c84170812045c5728495146e234c0cd90b695cb01345e482d921ad045e0268116953b1b0c02686cd0d02360c457c04d17c20b64587411797ae0b64585404d834e11cc23f8f8f022e1224457884116e6013481e8b0d161e2c1401a8513078a1d9c3b887690de61c1437a929b160e2a7477684f315c92a765e98a7b147e2a4a457c20115fa045e2448a9d08fe3e3c5b9804d022e08144574ab584c62f2a08bc11709122d7208bc47f16de2a740268b73040a145481e81171f1e00cc23983c517961d9c3b887690de61cd437a93430abe192c2ee8ab5236e1bf42798eed16f2098c55f929b15792ad654e804d16e6081408b8a8d04022ad43ca8255172a2cec564c5291ce52a760d3884104022d3208bcf8f034e2a744208116953b105c5ae804d16e6081481e841b082e34ac2088f8f173e1da437a855f153a2da2546cac9151a2d641698f8e95cb1bf43258bda951b069c5648a8d21b22c3c572804d15062c345b98489160a144c7c78035078a1d9c379929b21ad2a365648af9151a29ec169848d14ed2be65648af908fe12345d990d3161d2be65728b73159201341058a3f091a12245678a930e0a1dc45908b0505a62eb2572cac9034e0804572884115f92b9657281a71cea2b22572cac908fe12345d982d315c92b265be8b5904020b5416b8afd158a049456483eb0d162aa2564c2d515f22c1416b8ac504022bf40d38bb10ece1bcc5648af116fe00345a94bb184022bf458b8f5714f52b2616a82d717622b245a9800d07ca4a6c5834bb1958a12045874b7f84322dfa5a9c2d505ae2b141008b9d15f92be616a82d715c7122c5624ac995062c345ee82d517612a0e229847308ea381a524c64b066922c633a8338834f069c5a948ad80360932100c8ad040122be5b98a8316ba2dbc024851324361c0454948ad85862be2104c8af115a12cc458420184022b3a103c00d1ff1080657c82c5091a2df20d3c1a71e9a08045b98209009908067a682071ef608047844207891a3d32100cf4d091a3d342398f81034e080452482cd09b2136c5648f4115c6125456e420189b60824103820116e62c3453d84951f222c1a7c0c1a706320c7c26c89289e9b3e6418281a706320c8436686c309021a145134a49961a12545b041a79f1a3e642408f8d1f323d3458a81a716c211d458683050d8613643668f810d0a12543298a489e9b3e347cc8f4d034e0b3c86184811f02122c5e28521006e0f143b88705258a2a947abc03b17393d367a68f5717313e360d3804d1ef6069c23984d91f1e0b345878b0d16c2057c7c64f8f891a2b3a7c6c49512652b2656482cd15e1069e7c781a7059a2b3a0d3c3050d9a069c0ee83011f1e3e6c7cc8473161e2c34562815f05722bf430a82af002e3e9c29283e50dfa2c1c3258f8c9f4f3e3c5628f991f3612245828035161e2dcc81e865717bd3e6e23f8f999f322c541688ac49f330b341678aec9f1f120418286cd091a1b0c34283050d9a069c0ee830112353e3694d92751e0d)) (q (ReplayFast.packedGroup 6 0xe34857487994fe04623c0cdbf05ae37fa1eac277069a09f20bfc3d513a1006623e852723de046410e902500a2102420b8acf002a2b4c20a847107fa39a419c91f50cf6149c10e90251162102400c8a450ace01b42fe850b10f20cbc1c982a50f0231a40bf8dbe8f033e44812805314d20da456d8ac48eeb0b64964437386e6377208cc41702310ece29388af0af21bb403683d282331054522811905b212246d941199f220ecc0ff902500a629a420491ef148a334c6878541091211c423e83fd02322a6a349c4c1095e1afc36286cb0d9e17f434943d58882275a1d9c3fd15da47bc5228f91082a11c420b840907660f5416c8d0e87ab0f5416c8d1087ab0ec421087810b0a145c3ba8c4118a631d40e3804f0a8218141ea478185b234623bac42115ae1e043ba82d9098a334a1d9cd691c5e31cc7168e37076638ca576c3fd15da2bc2579d0331b612bc624484091c712bb65228489082a105c68d8e3d18f638c4019851b04c62dc43ca4ae581722132384c02f0e122b92574c2cf1999204e42984a884f709ec4094ae5805e2b62522ca45043a12242458c9f15c7320c570c2cf19652b7e05c802095bb18f41dd43b587620ed46ec43d392960f4a23dc47b14452b4e1258ad324bd2b6e6dc8dbd252e36da036c5c900d92b4e80c824b22c213ec94e8578948b40941038f9100a629a45698055194a2b6c6568add148a12542388caa95bb216421083fd194d2b6e261867f26723c8464f4a698a4e19bc534857b08d615142574ad3881232a41039024959f3a4490882988e0f26944d384b511f5072e84d81cb0e0d2b167c8902500a629a42048def08123e445628a451ede287a562cdd7092a11c46f64abf85b2330255ec53b055d29de53b8abd18fe09546c64abd84ae098c62b4abb8b2e0fd2554c8b70882268a3f1c7e311952a9646e8a410882295a54ec39f18460f9a44accf9195a0b0c6cc43b387622a7208ccaa50232350c94b8d3a823304641d9858515524a5c69e8c45112a3362554c58502320ecc66e8c491a8a2256046802d0c0a145c44a4aa5876634e46a08d3f19b6108428b85850392013c1ea862714812a763028517011a00b42c2933a953734d46998d3719ae34bc548c49502321814843929a951b05ec0104a8785a60b546594a83996e0b641618e1a94fb0b2415b8d9094f70b0c1668e0c94ef310c698825d19c929b60bd81790041250605f913c80ff149c535803d12820fdc225843b01c201fa535c5cd22a129a69308073115d298e0d592511e69292637a84e6947f113474a4425884a2cb250dc40725a1281e37685731e8d0d761c9835c93f732d465c8c88928349fc91a493f935222dc4d3927f25f523c648f865e91bf3cac2c8841c915f149c2bd48698a46488a42bc3471d5d212602e805903591fc6098861f15591ec630288448f5f144473c478d80760d1209ec3a3074204f41ca477d8b9a112439e843722491dee2a493490be22194285864307cd1de604e81ac8e4f06d418d90f28e2b33fc701821118311bfe08284da8def040407d83448de31b2c2a7828307c1017e02f86f102c6057464346f197ea057c5f4405fa2422fea003c00700bd159600385648dbb001c5ab46db800e2122331c0070cc51b560038fce8d6b001c35a46d1800e4bc22d7c0070b5d0ace00382b28d9b001c88346c3800e496a35dc0070f5d1a4e00392468c9b001c8b3462b800e4972308c0070c21182e0038be48c03001c91045df800e3e5229fc00715d114ee0038fc289b7001c434412b800e04aa26cc0071f89133e0038f0a8977001c7494499800e3c92119c007046511760038e9a88b7001c7504459800e3b2222bc00710ad0fae0038e8487cf001c36a41ad800e06b21f2c8df18510f4e44f8684868b001c30042318842012c3c68446845b001c02f83e08403001c2ca884883b700e478241ab80aa086c7c241a787021e720cdc02f20ed058627e84f70af104f650481df13f9047625989fb03be281a08bc5410e51044e39786f51719033650f84b5124d01b62d885fc809b39ac158404785b62922003c0070902001c0268a8d06ca069c703804700da2c5456280cd0c9619fc5b98a1b02262c2c08b84091609045e81e8d8509b600d45cf87710eda1da438687b10dea18ac2ad85dd08a2039c208840f07f22aa458893311611044e81e811914d2361423e8b05173e1d9c3b687690f1e1ec437a845d08b618ac2ad84990db61a3c26785df0bc23d52066d0c1000d01b6368804d16f9011e0268047159e0b645be4047809a381c1da8007151a2c546c28b0716c22b1494c909702322dcc53d8a1b041628fc01380470ece2c8423e8b04808f07243788087207a072473d87290de21fc46c5823104fe2c4496f8af2800f01340898b6f000e01b40668047022e2c545838a7b16c22b14013815d25322dcc81e8a1b0416193c78e411780da001c08b9299009a0472066c06d000e0134066811707ca047656e82d91791045e5b7804d0d86136436686812051033626c84db07be2c1a036c007040204d4103806d15fa2c1c5a4819a80db044c5b780070916081c026806d154a2a44457851f006e3a92036c007151a122c103804d034e080403683e5170e2f245dd8b49173a2dfc58b8abd001e2c943b882030e6a2ad45e581db178e09445898b4280db044c5b78007009a) (ReplayFast.packedGroup 6 0x157e6ab836919da157c6da46d58502113c43d85fb083220ac0808bd704a2088415187b9080e4b4493383691b7633b46da8d731b72485c6db42a38daa0a8a43dc28117ae01ec10e821b10f62384140821b1e762ca410e8bd71fca246c5744253966a094c57b4ae999d6094c6b848e184363cec10e828101f6040403c8bd700f609444e28ae920ea02548378b0d1b5a32248144281889e01e45eb82511bda20a412c8281161e20ac47082171e7640647d7801b06be04fc1528ef91c5f3c4c716cced1b8a0b646504e0d882a36d2470cbd7089e09446f68259161e0a042c8913d00f6238411081e703de3ebc152887c961f086c79d8b0e85030ccc7064259a03a0a0412f825919c138365eb891b1c0d36161288b1f1b09381e6d08c5b04be33aa6f6c7e519da31741318dc29bb315cc8914dbd8b124aba6c6d0b306220ca45064d8ba4c207f26c2cb35203e2aba6c1c5130a1e374a6abc5310a7214dc1f08d5684bb35c46d8825d18b535fe01a8c829aef24ac8e38a3091c30bfc47086bf0d9639c2600c51b180135a649e892711de203c49a4d35820234d26a6c64909852ba603c81d120ea0254837810101f632242614a69a1ce29a457443cf839a0f3a6a5c58f0e792ec629d889a93eb0eec0d1873c91c3191c17f438f8a762382126c6ed0cd20e3a06dc24d24b2152406d49199762235a2fbc347055a140c2fb491192220c8c4fa4911922224626a1c59d0a1534c6698821e9a8302741264d3f88c212a269dc50b1f1603524cec8f9096a267269cc523196934de267912c871f2a741c74d3581f60fac4264d338a3a14846bf8d4a973f0d8c34b8b9e8c63149430886309a6315243054d2f8c2218ac2484d1b881e0432688d2372499343e146821e90f702e442680fb02020e8444c900b10f606b2672c6cb0d821a1266dc0f914de04aa66cc6970d3225825dfc54724c111661cf83e708b22efa66bc59d123d333634b8362998346ec0994cb9913e1a0265bc6cf034a473c5b64cb58da216fa488c30d122131ee2cc8c7a995702e44294c899102214c0d64c878a522eac2df4c8182f206b40948362970f00545c34c7f9d563fba63dc34f049131d61f7873c9767285c5d98a0897b31bb45ec482b8d7a20aa639d2d51d3d315e42481f498a743a48dc9328989b1b141a58302989712643054c41a13e0aba614c10501fa06b2611c64707cd2f96362834b05fd0d761c582a506b92f8602c81fa869b0d341c74bdd933626b497f89a697b7266c7dd89a697af09441c94a8389862a0a5e9c5cf04fe096c1d186ed113e0f9a5e6c4b122ed2f2624c81fa978f344c68784211a211e6e763879a978b16345dfc6970a150c5e52b831714b919167e386450a15283e49e830b141d0c5e49e8317141d2a0e65b8a83225235125ddc50304992ece1a18a54976322cc46e88ab0cb2236a454c1bd11512eb681484c320592e7e34c850a91c318ac09946dd8dba0f82323c6470c86142a104c8e10411175e13f825b0bae174c5ccc94b267d2e562cb83e6971f199433883e6971b4b5c14a4b8b8b22142a5c3c01b02a92e1613f825b07460934429834d035903360668a22970719ac33e83e696fb187434d4b7989460f9a500ca010616249a5b9c09901c92dc688184c296df0f7c76684a509fe06b25b4c84d01aa028a3dcc07b11020d822d3c5a70f71278e8dd89e296c302ac4b34b5d812a4d141234b5983ba0e5429d82f90da2142a5a3c1dd072a06b442a860a87070e0c4d648a18dd6061a3b5c5190ed61f423b2c4c11fdd1c0603d80d7168e173c7b88fe309b24b3a000c15d0eca1c0400046d58b9e2b0401c88a1074601ec96786d502f22154094934906be1af42ff4b5780ae499c9864b538a4642fa5a6c15503591dee29185910be6086c3bd902304992d160928abc962f2c5c3278a490ed12afe55f8e48968714dc599486580f6219259fc2171f0d2cee25283de9667144c5c14b0f8bda40642c892d7013a2c3a2afc5150abe4c843dd4b2b85da420a24ec0490a721272592d14710ed0a8e01c80551782025427d82a3048d286e50d9266964727dc489832913fd219643283609633286c7c84b15a34a289a588c49903f92c3e03d85690a4617c426c850a854701ec01081fd02f20a8c9a24b0d812a091c5e0807b007201dc4409345048a246a585c12500412c2622785b70b62226c1db4b078b0e20ee28c8ead0b511dd63ba883a960b01448894afd95fa31342878c4a95fb145428d8c80948b02fc1c9401989120062100c56b00f6252c1cf88810d3208041b0401980322b6c5224af9859a33d2122c2a3048a0082578ccff1cce38120bfc17f11792bb66bb8df295b70b341688cfe813f027c0d64acf833206a408749418ad221f2475c053128201f21d9cacf087a3e4401e8471082e11f41d984a902a223aa1d9c3b3148a0064567848908fa2b6c2b9902915d92b6e56d8aed859a0b446a24adb82be3c021d9c415082e45c423e8acf087a006418291ef007a40941d980150a8a22747904ad38d7e1b2c2fe4acf80322914244840914d12b16094815495370464029807c94d30b341688d3c91d744f403e487991d6259a08cd339060215142ba4019882a046410e9025003221e405f91ef00a62a6c10e832f067218fc5344a9b90f23f3400c4a69843a0cbc1c6902704ed1cfe39f83a4915f))) (q (q (ReplayFast.packedGroup 6 0xe2c508889896ef07fc551890d16321bb42fe85c91d7a408c90591ff21f2458444d911d071622664868aa30c7e076c5748b770602226489e4b778cfe19d46ff8cf905aa36fa58cc5f31cb21bb431f83a10da217b42f985670ada408c905889b1c9214ec86790511ee207e4896919c921b113c4864ae989622bbc4e6490d95d21bb42ff85cd03b63d4460181dd13923b9c4864ae98dda17fc0ed8aa30bf63d4441581ff2046482c8ff9019161244741ae923a95472a8c0ed89c895472a8c0ed830f15cf3b9c481c3931b41036e37681cf0f963dc42e7925125d23d447388e4901b50c3e192830f120527ce37286df13e5286e0ed8862874f1b941d349d38d8a335a4e6c90713a6275a4bfc6df0ab924364e489b9120e274418c81bb1eba3b7c1d248e18c2a2172195c3f10a150c9e19389cd064a2432193c327065521964e489bd105e241a431d1bf13b51dae4c188f7062225fa380c1dd03ee12761ca8498888f27247dd89d68663272486589d685470f9c3158e368463218c88d41db888e2f5c0ed849d05460cc45948f1304610cc62f885230be63cec2a4870084632f5c151844703b610646da849d0be636ec67682310bba039c7b88d730662148460680e721ba1dac6a947898406354a151c1db093a17b42f88523088e2f5c03d823105463dc40d587890b6223847248f390a8a44b402984cd13260cdc574478985463dc40d5844703b617cc5eb87890ef7101c3bd478983b62c64223477b9ae636ec6a98db7011e36e224ec44703b61dec24e8b291e263cec2238bd703b617740738a1b10c912763bd8bd7046217740738f7123c63c4c6768c0d10ca145401490dd093a354a3bdcf13088e076c151841917ae00e411885dd1b6a3c146768e9b23c50a8e223810302022f5c0ed825116520a8c79d4331880e36dc1988db8888f3cc478981db17ae09642c88d8500f608c4128844f0b6e111c2f885ed0ef63cec96b8e4916ed111e5eb81db089e36ec2ee80e715ce36dc7068ced153e1da43c484470842100c6dc4ae797ae076c22785dd01ce37046dd8ced1c1a2a7c62987691aa61e2457392669d37314c6a94811a092130423b92e08e8700c43a188109d270e8442a8021035a04b41814e85a5b21a22417c145105d39e637692d9076e14a4341499d933a267a5a6c4cf16990f961f2903e9ceb22640854d3f91e63eb2361c6c324c2142a190c31f06320c844974b0d829a34fa4d2c8fb161a051c4d24e738b9e47fa733cc6f19fe09546c04e5988360432724c89f153938f66778dd5058a364a71cc39f035938be62f8cef04aa35d20edc44f03b617ea39bc5390e6e2ae2629c0370a7208145994c058a2a00a4602449d84161272602c2111fe9076e0ed86ed04a238bc22785fd24a244d457dc39313890cc6210844724ee337a140c4b92151076e60281da811f1624047842115f613120edc23103b6113c5698331022213341404c0583b63dc41188f8500ba005400690dd180a113c5698c528fef14843b5c049040642c2198c44f1c5e2b4c1188039180a1dac198902310aa1332198c23106611dae717803903b608c422793351c7a264c2fe86cb0fed141e02482030a0d076e0ed8f1304a20e4c6e141db846238bc92f825117823cec79a85271c923c4c2ee80e71c72076c92b841f0ed60e4c6da41db84623014717925f04a22f0479d844f012a076c75e81110d7e02f48dc90e904a23c4c1c98dbe9c7308c4717925f04a22f0479d81db072638e2724c44f1e2609441c98dba9c6738cc00c4e3d9c5e08c47b881ab00721afc3fb82809c732fcc60b8261181938de2cb869a9c673d6c03f4c7984be31e2718c26104c631c2717c25119130e4c6f64b77821a497c82b4b3b93363b3c4d34b0f9336108c4d34b0d933620bc47d4aaf9b4233ac1308db0800f001c59d81ac94fb2abc5bb826315ed28568148bcd24ce446a47cc8f9063a23fa476ca151ba521966768dc1181a0844432487b99da37041088c0c8c372cd45bb825715ed157e30d84908503264c19b933484632f5c0ff8281046215cc1138223065a157c2ee80e71e2621922afd08324d649b2118cf1303fe2f5c140855f0462088c89185dd01ce286c432cced1b8230346db851500523fd2118c2310abe0a045eb80e703fe09442b482191e7621ec2f9841916523f8c432836919da354c60691d91b6921ee11882190abe0a045eb81ff1e26039c6a98dc3181a012428384171b6908c62af828117ae07fc113821f0ade15a411885f30be21c047f18b2910ca21ec470c25106d121ee2f885ed083201ec6768da1181a36d4290887b16b229f243dc0e71b1a436a118c281043e157c5eb81ff089e3c4c0738dbb19da36846e18c0d0a3600a41188db511da436a118c0e70bba10049688db924ce08c46db46d59bfa098467c455f9e620a065eb807b0bba07fc1288077050215cc37686d50202040c90a8fa5179e20ac20c8b2923c61ee443d82170abd21ee2b98103244e1b4c41586ed02023e9407d807704422c443668ae48dab0a042b9807917ae09446f682590daa0cb410b8f3b20323ebc00d809d089e20ac1af8b9d055e185471746d597ae37b4140857300ee01ec110844f244e49b489e8bd122be4a9c2948615076d0a0603b8bd70bba07fc128844f050221ec2fd882b08321b5410b8f3b1652478c3dc840725a2) (ReplayFast.packedGroup 6 0x4452269c4d3153125962e2896493d71b2c7d449d186fa4caa4e7c1b7176d263e13192a08c03162c300489783a6225a4c6cc9f19d60b646d942559906326c12a8c3293170b645518cae811733ac62d8da31b4a36a46b88da7011636f24c3ceab03e63ee24c1cda119d60b4c64f46d58daa36fa411cc691b9e37f46f78ddb104637924c0ccef1ba6098c62f497d990632c41318c32864f0c9c8f848fd83b6140c8cf48df99e233cc6688cf5011e338240bcd5f1bba4a6c6fb47cb994633bc1618d928d23036c17088168c8b32b467c82d91bfd180e28188de889f375467782d919450f1e6fe8dcf1af60f1c634439994d232f20edc3f50839044636f839881b7036c2dd91230c8a113c088419986360c6447e411183b606641d08603033a06540888d372279180e30181db0c7e1f2c0cc856724a21bb42fe92290ada036c181897d14c6064c086869122d209d24bec7cb0332076c5698f4e929b0bfc89b8854913b09f41ea838c81ab008406a884a904f249c09d89668f97113c3e547dd84ee1a4c12747cb81b6074c0ed86030dda19142fe85fb0ada217415285c924a2066405f810d04ee408c127460381b602fc22786028d2709dc1a3827c8c07180c32281db01b644f40868ad30bf60c040d58f632605180e0cc8338893f1bb40e985ed17611136735827306aa1aea0ccc0db0b76066489143b7805e3a021b8c371098506663e580db0b76066217dd1371139066606d80bf03b6448c0cc82fa87670c6c49d41db81b602fc301894d076e15bc2b4882701b619148b8827703b6130c1d98ecd089a113c89e8692889b130c8dd845f109a090428543b38986036c13b827d22e2086c79d856f0ad24b44593844d1e56424405084a50946127c9148829068e213431084871981076e06d894d04ee45c42b4897d1d9a0ecc2278827129a07fc3ee81db15a644f44b1897f923613c24bec07900ee15bc2b492d1164e113479580a107c62b4c4268465106525e631584aa911b22348c8881892db08f41b149638962473a413c82712992576183831b12390c4650489370622288a4acc12d035925364a680bf01b5255e4d3879d1335253630180db129a191413e41cb95b23f2c758411f823e072a4a6cf21076e19144a680db076638cc3768a3e929b036c3228277076e4d2479d87dd2336255c4a6908892af036c3228277076e4d2479d919b2122166c05091710dda15b47248a3f150925369688b272122151c73583470af63b4429287758eea327a487c951135a0e044cd48f78dda1a0a474ca23243a23a21a1c34312ed23a61d48a569133295c49b8a2312fe25ca1d4c6df07511f763ee832e90cb1b7c83d87d6906f2ecc52b483580f608f41af82a9109920ce42984aa904f19146ec481790ba350a3eec3b70f970874301475380f22134429812b095d0d0e4b189790686257236eca5d12ee135450c41df93fe077c506465b81b602fc8d94603889e180a322c5bb01b50ede22783b68c07453406d43b79f26036a0ccc1e71e75036e40b81db03323cec06d83b703ce26321dbc1db01b6270441340db889e066479d85cf0dda494493685ff1632036a05ac907016a275a0ccc19903b640d41db42fb889e043489e81ab06020bec35f86cb0a8a2b4c0e98e711c1913c67148bcb1a290ede0cc8a1b139d02d64ed80b5137906661db81988933041c07f81ac8333113c0cc84f103ba076c5e78907137227244e889dd1eba3b7c7ef419989e2066422781dd072a073c37687cb0bf620ac96c8e7909321a0c30a814e89e3066440b81db076e08844c243b78ae638da0ccc44f03310d7632283e685131bb45304199833238dc10c85fb042e39620ccc1991c6e15cc50d855703b6241c4ed89dd0cb62722117c1350ee906660cc82231c6d06661ae81af0332041c2fd859f076e08bc031830503b6286c144860309e22262144c9cb13d60a244f644f193e6255c1448958876f17ec3ee85b1076e01dc27881db060a209a301c905121e444447444f1905617ec18281db0dda2f3c91386dd0b96202469d8330876f0c1440b81db106a0cdc4c7898b1306253437683b7222213f44b6435d889e21941178a1b0bf6167c0ed890713b60d744e589ed03760a221aec1db13b6241c4e481bd143617ec2cf81db13ba0a261bd8752845f0cb440b81db1e7625f437685ff0b9a261c06885c111ee20dc41a88331306192c2fd882b0bba263c7ef837b0eb21d1c1448fc104522c24301835d223a33b46e089810a2a14e411784f090cb113c432496d909e25b44e64d3b939a19bc31e896d034a1b42432c3330bf63cec71b807900ee018c5e792270836172c2e4882b1052043c06991250fba34ec2fd880900422c2455081db060a27341b488649c6f076c40b89849c1b0e842f885b110fa191c29d8302867b33b419e8d529a7734ec0e983629b73275c21189c899af173c7b34b7786960ab2551c205192d273e0ed833092a70c0c62686ba921b0d2c35d4899939e0dd44a9481783b6205c193882794360cc240bc44f0dda07fc551890d163228fc2b3863f03b617f475e85c916ee04340888827113622649338f85017a005c5748393102e053c30a8b9d17af398c6d08adb1941205e33f82ed027e205c6df4899921a07fc5518b190dda17f42e48b770222209c44d8ebd021a44d451f863f06064ce488e861f0cfe)) (q (ReplayFast.packedGroup 6 0x165e1288bfe8287050c0b2c3fd0099050e0268339065e020c31f920b1cd644f44118aa314d2165c0a183ed01b244f431f83a10c5e18b44a5872524f22e3c93f8fef0d360c0c2018c4d06aa3ab412c8f0323f5050e182806323923c040dd8b6306f204ec1d28c83195e328c3ae820503b20f1438b8c970ece059493386f3028e050c58e8ca49133226486583759452249c1ba89668b2f0ce4197863f0106408c89e88231562130402683a10b2e0fd4534864b1a462b8c93f90210baa3e1c59383c50ed2100c37a898a95c70ce433e8e6b065e18fc1d0842d1fde2e0c18186bb121a0d5412c91fb089a3c0a56dc13b02d12ac602680830672408c73588fda67e44f4248840311fa49fc1f6852f045e3ee41ec8e0c91fb23f40ed807309f63b322cbc5930b2e2e0a534cbb1136b00d40188c32931702b466a898b0ab614e466849af95b62b8a4a9c2d919e123e616b8cfe905f39ac7684119a68614545754081a5ea01fa026cf33009a020404180e7128236a46758c5b1b4e00bc08c8af31b623a7420f84211f22369208cc04d010225046d38da9154615f43398083227a12c4031852323ce488c2bc82831b4a15242108119126228745028e63105d1cfe57c8ca88103013423e8080815b392467d40819e66020c89e80e7015a0134040866b065e1cfc411d0c51eae0c0a39fc08301ce020404180ad009a19dc33e8aa300c6412410a8ea1230e039c2588f01089e2ddc411825111f21cfa411d1c9025e0ddc7968898842b2ee483c85d5050506ae16c8ca8815b0c8419c808301ce02066d18ceb18b6369c5bb808d153e1dc438680af04a20e4c703404d842a020c056808125ea01fc41181ab009a0cbc3a1c4890d0d013613e913d0c7e0c0c3a18693009922c611b838c90470854041913d015a020497a807300fe192c0d5882319122732411cdef1bca356c6fd8cf91bb6131474393428e870c0c152838c842b105404041ab96720202045c5231d1d020620e80810a462a8c719808323ce02b4905889f0b7e06ac969857909fa085489e80731cd6408c799808b25be3b448cf88b11305022e89e8acf04e6022c33d832f12a608ca10ac08115461d0c9114081835602b432580811b9e31a46ad8dfb006214e428983c50ed21bd49018560810306ac0568083227a02040398707164e2ddc9a083c50ece1bcc0418aa3227a02b4039870723fa277c197863f06063d5c8c389011ce1020620e8083015a015c89e8aa30102008c01d882305060852411c54b267e41e43f4c47325c108561f0821504a248da10ac0e70e7e240453441ab8106039c55182151bde373c6348de5006202344d781ab19f210dc7c88ddb10462a7c21085230ee21fa43868589015e35ec12890be935f373c63480311bf6144c1e287710e1a02bc12883931561085655182150a921d0c2bc48f399e636541628dea842b313c041913d015a01cc8c38aa300c63c14011803b0e0e077407380cd11e6085439f89011be231946e58de1011a3e5c8c249019e0223e609d8b628e7f328c6198ca726823e7210ac1d51e660ddc39f82148e87148c20e40ad810602b497a807f230e23e4584874291f32ce405647439bca37bc6ed84211bf633e419c8dad041e23e419189ae815b2a8c2be841d010644f40738aa30e863c2467c8dcf18d237ec6f292031ab600dc6298a9f179602348eb85390ee21da412f8ab115921c3437a8dff015a0b3c78682d90c5226d489989009e1704948cc4f098672277c8ee91032282264c77c8da31aa236bc34f8b771fd51d0e041913d159e039c5518055189e461c040803b1dda37bc6e78c691bca32b4780808d02761d0a776c963179a1afc3628bc89dcf10d42199021032e068c8bd4edf8d260ac2584d2f500fe2c248ed833513bd262e102898b1ac13b262f08cfc9d8716642ca8b8e9d5b1a4c8424ea199ea3a6e6548e8185b237d253dca7b195939c66528ca7098a325a724ccaf05b2380a6b1c3a10c7e1b42534cdcb19ea32a45e582cd058647f46d48ee31b2d1b0e3388a68845f08bc6b145eb8bd61b0a611c07313991dae1d08c22869b39a41a68dec861f0c3c3b54b77806e2dda71bc53719e1180e27d84f50c0538ce27d84f50af13836893919e862b015c5ab92a907bd0c3e18789bb062a24126ecc3e725a64bda6dec4f722a1350e21e893e86b3093c1cf83e706b2126269dc0571d7134de36286bd0d0133562f0921319f932f636586c70c421c925ffcccf1cd12e4e844841c96c72e4c4b94b5fa67a2a02047cb3516be023c5b14bcf89ee16fa593cb271ba11a7e34f91cb1b5e193c6d94bb78e4a10e25d9c86705312ec662f802d19452dde0188c3c86430c848fb4b279aaa081467744b78dca12da592c44b05052c660088f2896134bd45e64ab199f231a412f8dbe9547036c041483b8b0a20ea54eccaf19f60b0c6cd4a99987200b46244a698cca1b444a54a638dda2a72122c1d104891bfe07e86fe94c312d45ff4a3f86fa335225bc329096d206e358881a9097034c42544d3836a134a51ac6b1156125960dd89649283087461645f784d617da32dc65b1281286e2f68b249433414c51a46a98a061aa2435c6b110d51fd635887f48c3b18745bb4a0d836e3b0a03fc07f003127ce0a58f8890fb196c43e4801829a200232dc65b05c11ac635882e0893b077424e49ed8056) (q (ReplayFast.packedGroup 6 0x2734400863d120e0c7c0de80db0dda4b2c3428bf50c5a11cc2468e9f17da0abc85541bd863e275c0de89d913923c0c8ca87610e3e275424b895487070e0c19083830bc623e2571cf2f00d212e446b45e387060c847ff43a98aa23fba1c1cf331b5a3ffc38388fb134e18f40de89ad0706178c34386850aae1bb44cd83a91351178e7ff88fb091a3bf21d4c5a50bc61adc1d4432790c60c9c6d645519d3e39bc25384a90aa2439255fc44b24fd07d695481f521ba07dc0a8926095770aec6744a97825a0d8253dc2cf19d9277e1e382b0935f398c6d049a598e2342c1318e20933b0abc763917e932f44246bb49598e4a10ca1bdc37b14520e144b3495395761072497c503179d0dee1bd916a925325cc5268c5514ad1aae7808b630d56292c52b41f38b9e036c17085b110fa191c0f985548e77125439d481f85aa46b237bcabf1a3d12ce8cb8020876b207c4fd416f925212cc497404d809a0e840b7834d9e422d3a0b7d063009b013404180390dee05ba19bc3b51b5d05be0b78417009905be0268083017e0cdc1a6816f11ff19fc33988fc82df013489680391e0a014c19b816f26723c844a9416f869a013401c80831e0a040c07d912d00ae0404267833701b612c42608063060a05bc2028331086a3c4c4d291fd11fe47221a6c04d0106040c06d912d066e0404267816f00a6015c07d80391e0a01cc1a693391e4236a46d689cd11fe03321a6c04d225a015c029833700e6020c735895901b60d324acc04d00723c144ac920321be32b24acc337009a00e404180db020603ec89680570202133c0b78f0500a601cc4e680cd0e0e47f447fc0a5080a10d45b1837d0e462a5c266c6e914a50cde47f808301b601342be832100723c14266833712a7254c64f44cd809a44b402980391e0a3534266495393be437a4a0c3371b5923fe026808301b615f419080391e0a0ce44ef88f9a3b636b244ec63f1d2520be2f08cb08e3b0e841e3900a8ac713cc7a4455f91f2320a236c7c5078f04a44ac43b58bc236c21acc5d725a50d3633a855f233e36f411943159d86252a187c52919690c2e0f9933c8333145438e416d84ee22c413e404da04620bc0268409033211fc026808308960664735816d0982041c07f8aa3045e0c2c15782ab09fa1a5c1cf8f27169a0d4c5199147170623f2185c8ff009a020c0cc88fd074208bc258843d060a0bbc24c889d069a36e2184cca512a6377a0ccc16d01060134551920b1cd623fc0cc8e33061219d4292866d0cc2252c2b1922322a24b4c1858315231245541ac82771cd20c3c49f43158ed64c8c77b8ead06760f1a184c1991cd6020c026844b045e3e443548e0d15de0aba0ccc8ff1cd605b4041804d076a112c1848bb908da066418a446d809a020c2258309177205b421e832f060a192c4d780cd0c1a295c4b98937149a05d47ea4309809a020c22583b51cd605b432580ff12820c2423683159e66462449f43099cd629a418a92671d9a46244ef8531061125061da84731d3e0cba1dac16d0d0e0c1447f8e6b009a10f411786a905623b7c57391f286132a745ef87ca82db0134551857d128239ac0b692f5007a102c812847709063c1402984a920522eb444a92031d5a26120b6c94108fe39ac4a0816d23122a8c2be830882db250423f804d154615f4041840f089605b45e683b482db25040b68bb89313462430a8983825a04a471c82ac92830ce447e492385b233e247fc40f00990c2e239929486130cd453d893f153a195c18588ff0612248a185c31f0616265a1e7c2d315090ed66348dcf1bfa32b467c82cd05862ad45718dac841f33c467b860919d106663438aef128209f47568365127e29ec54e8a69087a0fe4239820f133a3dbc0cc420f876a41041078c3d19de33c46798ce919ee02342c283ce92832bbc4c18c89131225024c1c393130529ee53d8cf89313262418f831912092b9e73483471bd926be5348cf9195a26bc1618ae3a4060bb46cc4a85858636424d7cdfb1b9e376c9a09324904733b40b2cbcb1b6901360b2804c8357144c83480311d490136799804d19ea36a419c832f0c7e020c89e89af0cea37d441181aa935f01346d4804d1be233d419c832f0c96372c54f87690dea4d0c6ac82ed1b2e43141618ca880ff0b3415c8ce8809b01fc0268f331cd63b4464f8af3104e24fc47e8ead15cd263618d8f0093172e4c13b404d880601324a0ccf9059a32b249fcceb193e0b0c6c748fd935e26322c9d1470c2111365ef8cfa8547164c5ca4143a11209da03fc14306720cbc041863f1cd644f4411844d128219d403f86750cf6013431f8083227a208c1d08aa32512488c21692e10a4608cc151822f06961a4c6f68984889b050c182844d09622f72226c04d13162a8c0a1833901060fb4073920b089a24fc2ea8b98889b013421692f513160ce419783a10106408c1f680d90c7e482c735913d104623f43388b8f12963bdc93c8553067631348238403089a0f1e1aa83c71cd227324c5c1430106039c811804d1546262c542893e9317408c026805707c213ec1fa4143865e0ce431f80831cd644f44118143128219d4571807f80fe2bbc4c54ae381062a8c026814312820ce433a832f0c7e39ac89e88230cf60e849449223085a4b8429183e7054608bc349890d247a38b2558cca105b233b24c5ce0d045d) (ReplayFast.packedGroup 6 0xe3418590dd1ada268c520c403081e10ca185d0630bae3a2c185819f148129861c68ccd1df208ba525cec70921290669b83629347268c2288a3d146333d46f882111821287e0e793509403251c32e444d96ee2f2c22649ed8bae1c8474549e793ce27b24bdc97b144927b616a8c2f040635ba4f3c2d50422081460349a58ed21bd43d74995811a27b24c1c96911d234fc525430b8d860cbc2a9830a92f3296c52b843f148125767238c271a3e1b6472248658e9e21944abc92714c2287a432c42310ca39da4a3c8b7135211144d344679502255c23348bf917e27dc5128a23132e251a45fc60d14a622fc4fe495787b22bba4a3c5c5206d037606e8c98924b016421c491d85a60b5466540a38146214a47cce3f1796347a1abc1ad06ae277a464c2ad076923063d6851f0a2a39520becd251796390a02dc85302fa0084257805b03590d7635f835c917f17146a448ad87f640221aec6c50d960d7240fc4911d8e0ed240ac815103e0b04683481f9c360af46a248159c9a384c1628d208ef31b1436586cf06b91bde4c182ae86ab1bdc16bc81f1a7a0b5c64742b38b320d5445682b28d470054867468392e611044b7465d921e255a2d9c1c11029052e0a58f6f17050f0620891488767005c833434d9b62368c6758ab518b50c7662e8dbb01de303204cc0990ef10c4e0088fb2823f049435d40b5837e0c4a003c0b5023e0c7499186ed0c7e1a0c30a933903461a240ca819d0742036c170834d1ac614a473c885d0a164cf42248006869b1bb431f86830c2a036c170862f11910c7608f82251e4217746d78da31aa2314c675428192ba28020a5cb61119504a61aa869a823f02d408f83a1264618fc99c814b025217bc2f686ed0ae63ccc14041298dda036c1708a630d75047e05a8573069a02d42b98f2102521bb432e80db05c236b4333831d0be617b43688a630716226c128826d04e2047a18ec0b50cba15cc79086ed050210f445f428181b63a546d491ed155104a605a85730cba3c8409485ed01b60b846d68da10cce0eca094c0b50ae604a43338f2105021bb406d82e11b420c742f783b394c60d9a18ecdb11b6636843518c0b01b636a474a926515510a062b385730dda036c1708673025206f42f686110b6507de58a831d076502d610f8321016a35ac11280db0bba368c6058d511b5e22dc47d806725b902d605a85f303ee2e642f885ed0cba36b46d18c0b1aa2316c261802b0092124c1e087670ee21bcc3828ec524de36940ff930083ef106c05ac0b5044a17ec6b5865d087a2c3a05ac0b5087a0a041b2865d23da087c5ed40b5816a2e6446040b5850202d412885dd04d607da460c0db123122fe8f68b0e8c6b2d44856428186f6368205ac65d050210f405a8365088e02d414085ef0bea247432e8dad1b462d3c6a88db118b6130c47c84932002495c1e189e71b4902d648e89a50c6a0a0421e865d1b5a130c88180b48c6b036c5844281923a155c06d8b9915e6230c45288c1050218d431b88bf220622e248ec21f0cba036c92f91ed130a4cd45e0900115522c3a47cc49304ba31ec5bc8da3181635446d88da513ce4c7243cc0ab10f123860ed846925091f8e3f18a22901b2384406892a91c30c8c18d8a30901b0c744a3465d843e197425886db8b7606f208fcda3169e302c6a88da918b635c41d7862b0a7600ac0248eff1b56047c6c7465d8962087c09442e791de0c5c26a892482530b9c094904d17220c7e1908dac85cf04a48268b9107ca476a14fcbbf0a16247c4bc42898a4e3cd20fbcdb11b462c1c6b8412981b60b840de82e7051207dc14f82e70dda04a498d8ce50cb904a614f82e70ada036c170812910ba18549918f2082530b9c330831f16da15b406d82e105121bb436d8a631d6e0f4c4069323267204a495b480d9e420a7a32ec5df1e410c7e14f82e30e0e440c790429f85ce036c1708289037a0a7c0fbc65d0bde0c7c0fb465d8ada036c17082890dda494456985fd1e2a053c470868483ef1bb406d82e126361a142ef8a0318e207da18fc5ef03ba0e5406d82e10cc21594531865c853f36b417386ed05c61c1c31e8685220615b406d82e1063e17bc4068a63055a26544cc829f1b1d0c7e06d82e105121bb42fe85c907a50b9e19092c101b606f447c81dd1e6a15241ca85251b5a476c81481f50aa2173c5938461046e0ac46808eab1cde178c35f831f132e1d8c7978ae32316249448e875d0e9a0b9a47cc2e311f131e6060804498e308ec5a24c25802a1f722f1caef0bc5306e00d886c9433173c50c4bffa4624a3a584d2cb1815056e77e8b0902b5268e45b899b134649cc4d4469b8b321a6a5f6c0db0af92aae9338aaa95532aa44d34bcf8a8e10ea5dec1d10db529ee6f68ae7071126be73189af14f637120adcdad02b632b2193c3271b592eb621c80e11f092b7e05e8ade97333bfc6d44b958c8e0c02555d10307ba2aac2a78300972703bc45b4b8391ae02ac4b94b458a92331259ccbbd09212c9e7458f5f034601648b18eec963b122c20e4b0982c6057c5f54af98a4e3a3a4eac5950b3211724d2c9d5134a31e468c4aeb8b4a295a4eac9a51c624ac22f1d0e50959125e313872887070b5470f43279826083467c431f97ea309416282d918362d145f641bd87060c9c1c18985037a0e0c4eb8907063e432c4e441bd8706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113671b8bde86c723a41b18271011607fc10a806304a2152c32588df06ae113c29b844c8a970c141998bcd11310d8e346840f11d209c4414826d011601e410b8215071a04fc5ce83631f16007c2a586c716be0cca4abc46f23c11a36207808b03fe0854128895704da07fc7fd821708061a32486ce4d05b23482460c01122011eb646087ad1a5a144469448df99e22f2c6e347e981ba10e22a5ced1071a048c0908c4d06c510b665f82d91c850d5e4b28dd0842b022c10a84b100c60c1444c42bf873e0aaa10ac21501160afc46f8d3b0d96013403c88eb095611cc10a858b0116152c90385d9167e16f446f915b267e0cca15fc2150a96022c1708057009a468c03e81ff00762a041ab854b15021854903841f085a0afa1abc8df08be124215fc251091a29a43e58bcb26820f146418ce919e61d9c15f87731046337c1368ce0842b022c1ab8057009a01e4486840f11d6260c3f4821493073be42b1914107c52436045804d06ae01e402b840f121a0cb405f88eb042a4b844008ec708ea2084201914f1305085620182149307035413683b4921b0d5c045840f017e2b3c026807911d6015c02683330dde4bf48c983e71e161aec486889704e51dae01080dd18e90d5e170808b00ae094402681ff042e0d5c325832d234601f4008803b0ed646242da894b0a6211343e5476b80ae01f401d864b04a2348c22780ad06162f2c4c183be86af103c045805706ae3be42b1860f0c260f841f184ab08cf068c98443578116015c03e803b0022013410b82e106660e844d284910b7a16d437781c51a5e1dac8cf84672236054c8b28356934b4c3c148823723423f6a4c1c9a519a125965e58cfa9247248c65648df8a9641e2432c223067101ae014806a90b70a44841483784323a3a148cf5f0521037e81880df01c60f7a3fac7f51f161c82148c29124ce13cc876478998560b1460e46fb871a1bec199465999fe35841018c188117106c0454351977e01cc92641ed97e603bc61e408b83da022c33f86ef0a4609442be85750cb214fc474826d06a20e341a5848114c11bee5e28865054a0d8a346c8df06eb2f2c2274235a1223b9a045cd1b03da08d419783a106ea167c18286fb06ca022c43491e715de08cc571868d23d603343b180cd06ca3eb44c1893c8df7022c128837b0bd733b460687891045022e0f6823501150dd611a857d03d908d60f682350cea20da11acd1b04690c5e12d888910e220644b2885a846b23a413681ed0432148c1288a1f0cf616d41ba8d230ad60b840ff8523071a103c19d839f178a08cc2ed841f140208c420186fb046a0c5c679437585c20e8c7af8293052228f40d185eb06ca167c1828375098e033250fc25103da086447485b50dde0ccc1708523071a287c1a582a510ee1daa50fc1ff223640a48e848e983fe09444ab48378a46158c2ba434386862d6a36ecdbb1bea0b5467a465996b61f9c1a1cbcb15ed0c5e5e588e921e90b9e18b8343106e0b9c32c86dc8e431c8414944e5836e1392500cd75179633824d1cec7045d25765e58e1691d303bc607465d805600d45f4457f84de346a0f6c1ed04de346c0f6826d045209442cf830511d225742bf8c0306f6197420f89a28aff266c4d488b70afe26424aec25103da07fc136895786f6208a474c1ed046e23a42cf840f06ce4af44d148e991d207b411b826d04a2088c1b3864b081e4af451e926712b923a687e833890ff088c19690828daf0bb485043cf857e0f3c67441ed883607b2361cfef1d3e420a32ed0dd19da37046068db7219a2cf225dc2f506650dd62638375144507b668d81ec81c310d421980e11ad90c2e67f8bcb1ba90a467af92670fea48e41494231987a2f2c62f41ed83da11fc11841ed852209cc1708231071a07141cf8481008a0c2c11181ed0cfa0cb411783490696312a185c4b1060a0cbc5ee8c0305da08ba148c27306ca3d7c17082310b3e0e340e28481008a268c11181ed061607a40f384c10cfa0a444af8155097508d667a8dcb18ca35e411a8de0897716f4170859f1ebe268c11181e903d60c2c5408bc50d963e2c54684ba83f307f419681f8861707ac0f48a811f1621b2118cd1b06160114118822303ba0e540ff8273143e094436b864b065a0e3443f9083081e1b0c298854d0cba22fe20184328d871b0c54086a9045d21fe0f589ed1f162a0236bc30b008a08c41118273143e07b619982ed03da07bc1c685bd15022e7c7c58a8c8cbb114451e844d1b950c2e118830b04e60d9450f8251071a346c103832d0c96088c0ff865d210607f4298844d1ba2303c67786d91b8d19761968135044607741ca859f060a175c7af81eb1d161b0c0cf81a31a6e0d8c7638e6d25c214ec36b8a3d098e255c51144c792d21e7452b892912e6293449b88e9098e3f52185c23104460c141998e11235e07bc0f38273143e0e341858ee5199a2a02185c969143e167c48c88bf10fe40a48a08a80846308c460183050cba08c46018a0084630ce419782ed046209cc1b28a1f0b3e0e3418590dd0b7a103c201822f021a18b44ac89a2846309cc50f8305067208c46018a010cbb043421e865c95c71c1c4a38b3a94030c145004865833a0d241814231826a3ad45718ee5021a10f419783650b3e0c144b4838d06160d8c118868d1a6e23a4311886495c73ad41b2859f040e) (ReplayFast.packedGroup 6 0xccc88d890909862052480c507229a0e4a458c6bf25d51bfe06b92d3254a406a283c40f00e605f43bc80db2556141c37f929f049639a421e89ca8dff112c10c92d314661b2c10386ff1e2e401c4b18393066648f44ab8dbe8a0f112c10c81ff017e3f3413b88b10666401c12880db25564acc073929f040e1f7478b8a150606255c323850d0a4e141a17ad0b5146d05f617a8d1b02f90bd620d817d82fa0434225822324ce10f403983050666384450a895705ea40b46dc42f580e605f40868223253e0ccc17a912f0896036c7e68277138e4bdc40fc6ef07cd05f6039881f066600fc5ce8fe3017e07fc1828223225e05f41c9895e82fb02fc06d8901072648f491589f102f9240601f813f024e02fc06d8401090a218c361918716f1207e0398779807e03f408283448a0f25743bc42b3934233f2039c07304320acc48085710cfe0cb4334867b0a0e0434204881e8a0f036c05f8cb5017e141a480c90114a3106c68d4901856624040868ded087a3f344e5c863060a36e24afcb5d1389240603982b31f9a0864283c41701ce48f46e18db51aa630342838cec8cd70364800835285670e4c03980bf01b64534593844b1dca086415984df8ad619a433d838d04ee036c349823d046e4b1c2ed8dd88567036c8a68b27089601cc05f821906660e343498a1509bd01ce03982b3021910b606d890086e710b468e4353812a297a159c9cb0566088c3f8841709210ace52e866b0cfa0cb405f923d148a272c052807301b6088c7f1841705664284528835506a6398417742b38f5a088c0ff80db01ce0acc14685d90d8e257c6dd8c0d24ce04bc497837294bb45e44e54a5189e613dc62049cb948a0ed21a9d237217e0d4a473c47d08390ace1598f748a5714ac045479d81b6239c25c8f008ef3349c66e90c917f51d4625c89288e97275c79e89c88daf25dc5138a51101e2972177ca2512ea293c4078a5a80e7103c039409d85de02740d644dfa2362a0a1f4c79b15890dce1b988ec85cb33f47008c170db23772039c41105ca37b4111827d200e137c1f481e903d61b5c81c807287d3137c43f86d700e701cc4e683e88daf10f418284b11b71137e1118e1107690b961b2822303ba10f4182822f053a38441768b8b0dae47e40d7838915ce0d1c7ba879d267e12c43bc82e50ea21d2c3d4875909be0e944e546d7844608bc7088b8b0dae21fc5739007087a0c145d4c66f139a36e25c5c693071904a629d812907cd2bfe1af86c51a6e41823cec9050f3a242a3c4cbcb0f112b5656a8aff05b22ea22d6c5870b592e161768baf15592e0e698822696f304bc6dc45a78a1e17842d3871a96e734cc77448ef839e0184010435380f623ba04ec09d06a62eec4ef4695870612ba288ce5b0a22395428b8e528a23143c2888e568b5b145c2d644cd8dd613321b9cfe106e5077e22583dc823b04740ef40d1944628ec4fe8973149a034452b44d3811609da187c6c50d7a0c3a068c0d109a505ce4b98a53149a288c50b869502e52dbe6008cfd0a1e33ea454c2ed1e291d8e3b188a892571d8c466c92b037223325b4c1a3026603725b3c23f04e92d8622c811e96bf01a4608492b8ec622a44954b5ba68233bc28a8dd096b335f467d446180361184419479b95de1e6a5a8c2bd1939224e5f5889318312af66198c6f058e3162464c38b119122a60e088a8857f0afc55e4b4f9bfe36641628cf8968f3d845f08294967f303c0778c5e811f0e540478b66964f102c0454b158b9e35b2587c5bb01152c2e24e81fc961333d46dd82d319512c1e1c184aa83430a2c5b941938342064a3aac75517ad2b8e3588bb2952f1b7c9294a7d9b0a29f2147c595051d2a360e98b0a950b07445c5488985c2036c4444a6980ae2dba530c01f19b520d641a8360943f18143c94a01970a092a4e9c07916d126fe36589d29377073c5a349a583a62d620c9c1930689261e4c39102873b0e740f78a8093072f5c7368d04814706740d180a292e3163c538495f855e2a5c15647858a221e123bcc9bb084626fa159c2b307cd097e67f8dc504be31ba346c68d1ac10a3e147912485830b04674464383ce440a0a7c4fd0c86053a1c1c6bf0ef10b2e1c1931105960b3c68f4383a6220e0c68948ef978a0d821f4c8ef07d244ac649490d83521b4c39e48ef921a330a474c73d086a17541f1489997d6224e16c8bf28e83187c098874091070a347c2477b92e625c425a88ee81c310dc86e80e08e830374392873c8df737d4355c2d919e91a3664b82d919a1152e2a5802d006631122a5cc8f005e30da263c4150115115e1998e9f20510fee93384370d850d8e1628d9a842b37043278dc48117022c10a8317843a013210ac08b042a013214dcca1150a33b210ac08b0a96039c1b18529042e07fc10a859f060a23a41b2827104da0e342da8317105244f43a08ef90cee19bc8eb8969019a0fec41688930536220a1fdc0cd0c461d04285933d0e4a1aac263431786c623a41c685b50a96022c10b826d146609c410a859f087a041c07f83fb0896465c22b85091df20cb418b4457871a0e7c29482170d1a2134338866512be4cf422b454b881e022c10b821506f6152c13782710ef5152e0458ffb05c20d8c10b81ff042a094446088e904da1a34325832d2312152a346c5291df2158c30786fa8a9729a43e58a9d1796)) (q (ReplayFast.packedGroup 6 0x2092280c2010aae013410d811104f625a4280824f07320cfc07f807700f2041c44e831b020610f406d89390a1a0d444898463146608e4483450d820610f441285c509ae1f4c23183650f52483c4e687fe8a03013410d821d220625a410081110aae0c4418d80db142610f41a8902e89af20943ea8ef488c71ba43f28f6887330a0410043518b8217142e192d308962452154c31b12890806026821d02220804492427b881e0442100c103081e2bca0d7c0db2392036c4c64111849e013410e821b040244f499c81af055209ec026821d0436093c0d78f9104020aa4088913d267220a42b8856b01b60d445429307217e1d545e2883486a30804026821b049e06bc4148acf227a3e4410e82a90222100c2b8856b1466274c50d83511e162e7c97943518cce19e424084690da22402088d13d0cde07fc06d841d211209dc73489cd13ba0e4c91e88f91e0247240888b6285532b3c2b586610cda0aa44a582a30da21072154cacf0aae036c00e86b109ae463422e835112a50806231804d014a093c1548661091a29bc336810101f615ac03b894b13aa1b441008393071a02dc34c8c808403013412782a903fe080413a89c51386208a154c1af009a087402680db05520e6478091c9017e02e418d83890a020e7c3784399820203ec1cc8b490f1a2bdc5ea82c517110aa605c807b009a036c1658f0123922d8c18d837917ae2e6c69a41af809a093c2b8807700f203640d780a502020aa433986610a1a006c00f8a6110664a2421c86d307d6007c06c8bb70c2a02fc30dd23d07260a6a286c1af009a2b940d78463948a01ea154c2a9009a093c0d780d900ee101426088e88553013410e824f035e33942028282835f013410d9001049e15c403b8079043a2b3c0d7801b003e143430d872508c60aa454688af0645186e12781af24fe2004944450d803e15c4330866d0a1a0a0c30882a312c1143600f862d0e490dbe13b92db047a0e32191c39317ad06be127804d0ae215ac03b8079064600840e885050a1206bc13b8e6910a106be026807900ee0c8c01080d9021e06bc2ab83518b3e0d0e438888900f60d9412d85c523890c8e89e804d049e15c403b8079043a00741f98b010ed6227c94484c10d821a1415ac4730955093e026807700f2036c70a92b312ae0c8c127801b01720ad43b583ef10ee107215acf9112ae013412780b90646086c10e81ff056a0d0c20e80a104ee39a4431903509e10d0e89e80db25664aac2918351172a40a44bf82511a210ad61278957017244f402680db0646086c10e84c3056a11a448f42b58986440c05c841d01420dba127c9570646036c95992ab009a01dc03c8021056a130c4298a5d049e036407d81da849f036c959804d00f201dc010895706460ad4261885314ba086c10e9103049e385495583431f22076c4f181010d9e06b469a888111910d0e06d92b3009a01e403b802112ae0c8c15a84c310a6297410d821d2206093c8008a5f0a1a04041a189c50c3606b444083908687013410e80db12ae0c8c959807900ee008412782b50436130c881885314ba400493e850d0a4a07fc1a186f19a6a23f2286ca5f06df39a448d89248647036c00c852701b249f215ac2b5049e036c02680771c2a086c10e81ff06460dbc81686f101ae4c3428646f1a05a036c95580e704961ce21b7c0db1a210c8e15a80db2566013403c80770042086c10e80fb0202272a15ac24f01b64acc026807900ee00844ab821b10c640a44298a5d161a11847c886f1200210142cb424f81b6013403c8957043608740ff825111d6093c2589029177e440c2ba852712362242127c957017e20a4026807911d6036c959807700424aac10d821d049e27cc1b78237056a1f7448d8dad0902330215ac24f01b64acc026807900ee00841b7823712ae02fc56788eb04a208740ff924d22de4b7c52e85450a8e49fc26180190dde04a419182b486df013410e821b13e6255c05f807911d607fc2ab806301b609dc926916f14ba151c93f84c3123600644f8836e849f255c05f8acf01b64aac51b824f04ee49348b78ef70a8a207a52ec0db249a247c8dd8bbe946f255c06d92ab009a086c80080d700320fd40c5841c923f4acc9558523249a247c94149f184a20c8e06d8f0120fe0c8c27849cb8e3a45f24abc04d043a255c4afc48112bb11fc47e495788963e4465b810701fe036c70a804d00f208747a9834511f91ce681a8e3b1a2a38a463b8d890a3243d2286c1ff04fe2b8c2868dcf1ab633e46ed8b770e7124960ff889084f709ec2804901803e04cc29d896091933d4c46448df810606f2461c8c31176431490191d091870c5c8e891eb1d962a545a748bba3be474245cc02f1c1d22960148ebe902b420c49281fc8dff276445e844513ad0db645d88b911860db445245079b3630241088ce885cb47044bb417d80e63964207807385ca141c0be8073060a081c37f8fcd200e04346f6843d08963c5c5d446ff8a0e0434172817d0a0e0c147e6844b087a401c1118ded24ce2ea226fca3b1f8227f2172c50702fa0e4c8a68ee508960b9410c84de85cb05f41c68393229a112c28382510c9607fc07382230d26499c20482e511be339c8c08e3c8a0f01cc01f80bf173a0e4c91e901482fb141c086841b02fa141c08680731fc64534480803f173a086437f8b5d138a) (ReplayFast.packedGroup 6 0x6bc06d8b6301b647240318f0105ea051c0b943a3899a06ec1d64389a53e2a320b9c1bb06f21c64393412b81b640840268b631e02035c35883a300f207fc0888493103a190c1c4884d10a6207c08080bf0ea604ac0d686cb0c7a204c4408d8d096247246d78da51eea08a46a090cf02e6160488885a71b61207e81086b1009a0e244268aa10926207432180d704fe07fc08881af1b5e369462d90eb1aa207ac67586551b6228d4540839313050e260268493103a40840ff811101ce02e40d78daf18b633ac8ea8d710472090c1b483891b41207606d902105ea0134358827f03fe085c9698a330d96207411c824307120da46a990eb1b6d20760268079109a197c42989e30cee12bc098846f045d1bae49b91a911551b8e37586e30dca288a375ca550dd6289a40aca23088a28923efc84704491df6800855320411a564718f1b20f9084e109865702c63c7a32dc211009600a44528e0f1d821b6408981b90e5a1b843ef927088b314542f08e8d131d0e860ff804c871f112400c42d7856e367a14ac0ef1d810696408833281cb106c047848101c9062e2498b3081cb023c20a85730a4617cc06d82e1080616ec2d8865b05ae00340228a7f0436130c88180e5034a24346c28f1713821a543098ad481cb0b5c06d82e10be2148c2b485ed0cb6023c2b984c30c82116468482d7001a0e3c2f8865b0bda036c20a80450a76086c00785bb0ae615a429182e101ca062c80c8b9f071617c432d85ed102903962dd80db01ca0a541d08b8c871f17c432d85ed0c22036c29d85230b620b842dd84030ad217cc3be873d033e2e7c1c583b485af196c20185ed0be617c406d82e105ae1cf4486819f03460e3c06e48158a7618441da42d781b6023c2f885f30bda15cc2dd865b0b3e11fc16b881502fd0b5e23f881508fe255416b89dd103a279479189e8903b1a3c7a189d6902b29f429d822e90073aac4d291028fe719cc31847e783460bfc5f042979ec20a5c40e81fc8f8b44c45e785748da7420c6c546a38ece200c3b446978a3201c20c9c19f03251a1637686848c572bdc2468b7b0f8a429226cd1a300aa1412259c523246e12cc2ba44358da61b0436585ed1a710a3e219828f086912ce33c86671a71119e2338bf51a2e343495c8cd288cf38ac5e58c1f0fe6359a039c0730671116e0be8226878f00bc13190770f290d761028118813f073c1e3809f0966277a04fc1cf078e0bdc04f802081332e1c04c429fa22e44c47f9413d9fde408440a408f880604f404785f30be217b429180db05c2196c2d8862b08b60d7414f84a688b717b42f8808f027a196c308853b0ae640a45a743a1a60e1362129c35d094d04f62dd80db0106106c129887d0a92036c17085b1113617cc23381bd027a416c06d82e10b62226c814413d914604f2129c1bd011e16c412985f10bda14ec96086110d2e0d9c126901484a717c429180db05c2116c29f8a030af504f68f588b6823b1e2c3518b44811f16ec2f98253023a159c047813d0806243209ececd08cd023e58f8403011d04761298b6d072a06941d083a31e722efc8ee811d0279094e5b681a50ae616ec58f865b0fce094c1c98b548fcf4504484429f8a8e2ffc4fa829e88cf119c2a3887c88cf151c291857b0bda036c17085bb037a19a453185f10a06207c124882508ce1f9c4c28999132208ac59a44678a0617b406d82e10cd217cc2f885230c560a7c23383ba904b17b42a385f308062ffa40fc3a308c6037c3158550903b15a411347ff8a02152417147d5881e09e23c1c21915f11d5629290928e9715f479a80068e7314a49179139171e321a397c27f199d044e28a821102262cf2378c51502260622367c11101051a6610b804c8cd71e544c7872f09d63a622afce2d150e157a303cb19057d0dc61b891de8c0b103c300c04d1cb1157630286071c3103ce07987828a1b14044484373923a0dca284c083000d1416110804c8a0307fc02683e489e713dc2798ac28013089c0de40038c0a002400193150789093606d82e10499118e8009256873333a49978d4e84bf01340de41a981b6321c20d8305072648f40d483991562097a1ccc8630e950d4642b911a848f036c8e48f0120fe2d8c886855c83531204245848d0732091c01d81a8848f036c0458fcc83532e7409f812302420e6408890c515fe06a494f923d1f3e091c1a843999dba05f21a8c1ff06a106a609f812302422e7494f81ff0352035c0be8111218a2bfc1b390af25ce0d4612c882286870134086433f867e1b9c4db433f93621b844d9427b81fa064c614424f85560ab400d8bba840318045384111809a01e403b824f02220064100844b01b2100405f80b911d22004404802084030804026824f00f215c4088801912d2112c06c856b00ee08742ab913d08fa09ec28285090686167c8a9827710a108060268079049e15c408880190896036410d8077043a0744100913d08fa09ee13d928908722edc3168ce484f720048a087250ed5080622580bf0cd504461cc804d04f6086c127833f022203fc03b8079020e2274081836f04020134127821b043a0444991827b020629ec4e4420192d209ec1008111020e03fc081843d009a093c10d855701b61404367881d128a0d44231890b04ee483c34c83650a1a245a367c31b04011a6603b807904722274188450da386))) (q (q (ReplayFast.packedGroup 6 0x16be31585ae8d6318ac35d464d8c561932308c62b0c21182e315860a8a7f18ac29f453b8c5614ea267c62b099d08ce315823288bb18ac22e43458c560d121f5c62b07d50f9e31583e6835b18ac0d6468982ea1c8a32dc65b01b6232c2fd8573009a266c5af89268cb7036c3768e950fc5168e70e8bcb1a151506315828d0ac9137e6418ca5195e2fac38c865a893b18ac10d8b1905621aec7398160848b09147da445989be0132223c9cd088d08e606b86b11fe2079c38e823925a6213468743d78d1215c41e942fb83ce3fc411c82fa844b18ac29f849d04490c360ff804d18050ba631585230cda198465a428fa042333c14742a18b9a40845d642059fde200447741e588b23ef43ca4149840a15040278037039214641d78a9f18a62f7c5e587670b46095c3798e7b0e521eac1eb8b8103ca3f0418682a102921d241744721822204321b0c2370fe909ce315808b0e7108fe7208e4b156a34820bcc4c12529051e20887d481830d9c91e8365047e09cc2a18367247a0d9406091e50e55030606086c7047e0d840bd81790a8601ec0108721028e1c9a390c1e90e411cae1b383650e4e48f211fc237047e4812393c54304ea2d9c11b85da8e33146c28a8e008dc7148467e46d3843a0202337cb0f04f918ae3158acd0cde29d45bd82d915ed19be5a582c315ed053e0e7885d0b9e053c66b4643822201f2320cc6d01de37ca31bc3831065183e024864f24de3c6c13245b98a322652132c20b0f5d02ce1328585011a39fc7e580b28b4f30340ae8dbe8aff48941d8c67f011d045e1d8811685e70bcc62b44e58f5213922a6c8630c7a2732295c5a509cd137e3158d348007147400144db8c561de21cfc39f190111860088460899b18ac26d44af865a0132251c17b12d906863b1892a80b301640d044658b7214aa09ec0db0279115e2588456885b094453d43cf82222a6a1dac87f044d07ce2db81f2875b074c3a0439b86ca0f3a1bbc54717fd0bd606d82f504f90c1e5558aee85eb04f413942cb8bfe03942fe429d860e231a137c527071e00641fb87c4835309f491e416b9d76062209ec13d217e04f41c9813d02d6103c27b8a5102220a74137804d042e06a42c8832d267e34dc96992d705ea3972137c40f02221644165812b06ee3c44124424782fa0cba09ec57f081e013403b8079022216f4137826d02d60a742c881d1227a04f43239193112e3abc74f84150116091c88b82cb1fde42448c383ac827b09bc89e81110b7a09b40b5829d0b220e6c34c804d0176015416583ad01b204f48af908324fd04f60e8877d10d60a34436813d08ca2c1a1bbc68703ee36b44cb886306ee36841a384f88497128c06f416b84960a74207841b0806043421b816b19ea0d0e2408e9a849710b420785910496006c4978b29053a0d0c25781a9065a12041c982af076912be216829d095b1204191442d853a09b420a808b09022f5a1d1d23f044d0e56705850b03de0aba14ec3950a5242fc14e8111073710541234395882a0dec14e804d0a520e5454285530a9a2b2485f81ff157e0944095840f11f10e5614e804d03ba0e5429490bf0736035c146861110361bba1cdc60f0c2a13f414e804d0a5242fc03b807903fa464c20788ea85eb092c00d82ae853b14a42bf90be848f022c28241698e8e0a120a3c58b0bb504ae0a3804d00ee10f406d8079106213340b4817302d60eb4097812b0456029405c8101004203ec530854f09622d8c1828f0100c647241d1875d0e2e2b6a115c597083905ae0b4804d075a10f40b5832d035105ae09580db1e0247240b48305075a0e8c3af87c90eba1d3438b875903760e5c2cf804d00f201dc03182470dc608ac0b5814505e9091e1d680db087a051c0268079106213340b48077048e48dc1f042478c7a12b4257867708de268a0b4c173028e036c780843d0222018c123864b0c7a01345cb81ff00f247240d784cd053a12b42588daf1b460e8c6d285130eba41a438b87bb02d21dbc7a5429d82221902123c0630b4e2aac5e6824684571d1c06d907f1e021344431888d0f3a43444fe84df0b8a282411582290c6e3db450b872b053a29b441c417382e600f40a3843d022201341cd8b97099a10b4320d2670a0910b633787188737013401e83ad028e10f4088842d065a20041cd82af10122004266813f0726204433883b4885b01340b9803d028e036c21e811100c641fc32184cd0666464c5ce8247085a12c422b84771966193c65744cd995644f20b9c1af028e18f4324806301b647247808b6302e6091a1d6c6d3099a0eb40268077017e10f489e8acf028e044428292670cde0f2438c86bf0d8a190458880d710d51c6647a84ac8da713341d6804d00f202fc21e913d1052051c08886430da620041cd8811109a0abc09f86bd0ce225b41c683b48da70eb4199464381b620c230fd2670441153e25584a90a9e0f82266c3ad009a01dc05f843d227a051c08884cd0c3e04ac26086d3044104ae21e814701ae2d5c095461f887a02fc26683ad0b4f018c06d8b630b4e12c412345a7835e036c8e48f011b5a05ce3ce8a09028a05ca266cb0f13150eb60268063075a2aac19680db23920c1412384b10f3a115c2298928875b036c05f843d227a051c324804d2326074c5778aa70c3e11ac4c5808b150207bc88142f59412282c8e68a04828f) (ReplayFast.packedGroup 6 0x357415f412d81ca014c2b98569205211c41fe840915a6129c0ed84aa81230e343498392810b15cc09681532052014c048821f01ca036c042848b1185054e09680530ade15cc10e81530ae640a20a9ccf91b5a0b3c15b8dff0dfa3662096c053012215bc07281ff01b60b842ee812d1bfa33e428d808502a61b242d48c130f8e087439a8dad100e0b3c6e7848f1bfd054e2c085850b0e0e0c6f28d7b0142054c10f88c308f2010c4194153807623c431b805701f10216042902c825b11d40a9856901ca014c09681db09561afc74b820707c108b66f6886283b706740ca81a3032608b20a9c12d00a602442b980e501b60b842ee815302a2403494f8853007e010c172879b091a2dcc71e86a511e6339c3e8891908ea1d9c05586f31076205a0a9c05308ea12a2096c40500a602442b7857301ca15a406d812d08c6165c43182771e56166c848914122b60f540ca8835109104b6029856f0ad2036c170812d1e56166c22f8252825b15cc07281279cd209dc43140cf8c2223f202dce0504ae3602029c47d00a603940ff85dd090211fc02d80cf024e2dcc20883f917c6260470787310f8604b46e98eb105b2393a096ccc91d62331a093c0cf00b6120407281ff024e2f2c208897c824f033c02d847f08fa03940ff803716e63f4c40382d908222bc2067c0e508fa11fc23484810ae60e6c6778cfd190633fc67b8eef0ece1e3c88287b0813700a472f405b81ca2b4c23f8469090215cc02d809b019e173494284c2819f036c2028ea1211209dc734817e8137036c98c847f09023a8425888e711aa02943f1809b06f63cb204dca57101e25ca02dc56901ca11f4029856f0ae6016c26180db08d2431c2e68e950ff211fc24082e1038a033c21788e7013631e4061c3930abd026e071809b033e036c0e285cd24520b843b58b690186049c348826b0abd049e1538848819f1cf40d6840507da0114285876b025a22c202dc56901ca11f4569847f08d2120406d8f1724ae005c00a800d05c23a840e2805b019e08ac0bf405b845e0f74116805b241a0d2413a40b58a763b7a029c0e5024e2b4c2b980db016a468c029805721d102d60728573024e036c7538ad30986054c0ed8469083a1b0407280b504ee049c569847f043615bc2b48f2b0b3622c43ee846311c1076e23590e1156d054e0728e950bfa00642e481da816b086c10e857316e211fc10e80db1d4e02d40a98ff717ad054e10e80b508fe2f5c2b9821d016a03946f689c103fe121444840b586ca12c42b9855702a6036c05a415381b600e4072821d0ae6246c57940b586da26f44ed80b51391049e2b984c3082215cc10d821d22060e3c07281ff12360d32091c2cd15c1024609180910ae615bc92a80e5091607fc1a641238ae607da048c207012215cc2b79255043603942b481ff01b6049c7fb82512052048c20091d08247036c7fb8251007e0b8401081ff0bba048c0fe8153123638ec6108d151b0e1b220a9c0db051607141f54123807e036c1708021024604840f388390d7e3a5c0e286b4824f006c3454091807e15cc2b79255043603942b480db05c202440ca819702a6049c04a8097052e26fc5778e9f1d562aac1d685cd0bea1df2093c03f01b60b8401081270a9e20cc435819388924a020a9c03f01ca036c170801500c2197c2088ad2812300fc2b9856f24aa086c2b48193007e036c17087230c16024404a864d02a60a5a305c72310a62a3401081ad1d56049c30580e30a9d02161288085265100e601c8ea721c61e7c42348659c22219204ec09d13110bc617882f9043d21e6199917c88cf2fc4233487787da2562435c38307da153a341c68311651ebe6078bcb17e50ace1598cef1ba600a43d742b380562f2c159485d8a4a14fc2bc4851979633f225cc0db05c2217212dc27f04b6219a0b7ca2b02de12d425c8a2c909f367467e82c3196113462688ef2832313440c844bb844e088c39384ba90930ccc3c64847899e468a1cdc39b1afe33ba1cdc0370066328a14dc29b07362d446414839951a2532165c5cf05951aae3558ca88d4714e4351483580a64032412c22f05da23f240fce69109d20762588c2310c5043e086810f01b204aa40dc17f01b604ba0a5c1b30296325451488cb165a16cc3d1818f1fb9204e52b88d712e6288c4eb86df147e063c4e848118a4a184428547d590ee149492687d50a15202601482031c1d1fd602687fe8fe7144c1e247d58b1a117207ac1bf01e9132e22984ca8d0b022c13e414d82c218e434240b7829a02da175c53505d51f2606d811102fa15f23e2c5a50bcd1ebe28d8f7f1c1d1eae10f81bc8f3b270443c88a689931324110462b85da187216ec2dd16262bb2123c62b048d0bce31582f2813318ac04c42978c560a5a22dc62b08b5027e315809e896718ac25940738c5601ca13dc62b04f50806315820084a718ac129417d8c5605f204ec62b013904a631581288f1b18ac5c143158c560c523bec62b16c1016e315805a823f18ac08f47798c561fca3b1c62b13bd1d4e3158bbc8e9318ac4ea47418c5632d2187c62b061d0a8e31582a28b2718ac2c9449f8c56127a24cc62b09311ce63158b4c8c6318ac318472b8c562f22393c62b171d1c8e31588488e3b18ac53446d18c561e32116c62b0459159631585648cc718ac33146b58c561ad235dc62b0da1)) (q (ReplayFast.packedGroup 6 0x30f4069821700ae4c34636816b22a609446f6840918ca05cc24583f31866447c1618c58858f102400e801b1f6e015c01e82c707fe035609e80d4858f3edc026808701ce07fc36982c7064e066c67d8cf502e6107c1f78cf30f7e2d92163cfb701a6013410b8057261a09447348aed1bda05cc1f9848b223e25f4427826319d20b1c2448cfe82d7021c193804d03fe3edc3698afd18d630f41a5840918c631942458b6502d630ca1a5c3f707de05cc632419b83361e52193cfb701ce01340ff86d319fa31b438c83b685f319f437742d787ce0d2c35842c1859e0b5a11ac57b008a15d2116c2e1007a230411640dda04208d2020c401008210342938a6b05120a0c39e83771eb60b8406e4299853210ca15fcce508d632f214cc73d06ee037640080dc8523149c8b98f830ae90a265358432847701042068019160a190a116c5270102006402280dd24f9082633f812880b301640228129063d016602280590bea1afc09485cf01b608b47ad823b079601340de8209002a306a104c04d05c2197c1048321173108ee02c8045025208b47ad86bf0b9e036c1708ac1008246c2116c045009a001c11d812900b21afc2a4822d1cde037c0de823718e508ee094804500b21afc02680070a920a44116c5e320510166022804d008a06f4128822d0252173c02c8eb7168a0a247559029064e474202cc08f1d7a036c11d80e300b21024003423b811e01140948e910a9208ec1168e97053236b450a820703f50a66094832084770114116823b02520c843ba423b808a1b3c11d81290a4a01143a5423b811e102475e422d808a173c29d823b053206f415f8011002e1e2c116836105590a6602285cf01b6181a11dc0450d9e011409485cf01b60b8492f823b0532001c0d18527172908ee02281bd011e04a42e78f3505120bdc17c852507ce08ec11b8be504e908ee78586b08253173c06d82e10dda0b04022808f0ace15b4928841102520f4c11d863f0bbe298c2cc8f611d6e1f9c24e82770379093612683dd23d61964162840599a233dc4728cf087bb1c1c5a7424d9b320e6438341298582036c17085cf0cd2298c33a86ed07ba09341b48dc519da04a416282291b223adc29d8b36825337146768d73058a04a46c843dd8582036c17085cf0cd2298c047925108224c0a1ead2cb181908ee160856d0ace01142e780db168e1d4c98d8bd30476237a160c5cf244a1bb416041e5842207921d6c755008a3daa1c7c41308421c4c3bb436da66e41aa180c94b19710b062078f46852f157c58d829a85270b54160428b882e1a4a12ed10303de200a12bc1bf03722412129ce050ca23802116c04501b6149c284422b808a17ea0bbc13d1ee9051e0928b40824f011411140c19b520b3465440b38182044406d900701661f242be821f1ca21b2c81d89631f6243a443c40b38896103c05981270cfe12c40889007018210f42e086cb0aae036c0a38301138e09dc256414781b60c445098f65107d02ce20781270cfe03042048111028e316c605802507f2368c0738da70902316c0468db3193e02cc7518da10ee21c34057825104ba41943ba4147881e049c33f8db0824f036c08880c119ca05f47198543200e1024365844b0bb6091c0938147104a0c0a0a3c0d719ca0bb41498b3915ba215c2af4127818204442a180db02fa38cc22585db048e05848f28305200e102436582071d72049c18190b9085a1a4c40e8b78824f0a3473481271185030624680db1016044420486c70d82217411585d10b2a162c0ff8969018208b477281471e7e0e4a0a3c5d30b2a051c6508fb50b4e05da116ca45138a208a115c11101b61b1c360885d22ea217c2a1894a816f401c0a880b683b701143674153808a089a093c2771cd22ba2072c0510875021602280db0fbd01160428044819f3a9c7fb405391823edc3f440458ae6076c02982530ade15a407280db05c2033c10c821d008a17d42f78449024e04b41159029045e054c42b8e9e84572eac408412d84fa08b2022d02901b60b84569846104ae10740228a19025a08ac22f88631e5609da12bd02915a60f2c238812d81b60b8412b40cf8ae6076c029902904a615bc2b480e501b60b842ee81ff019e2b4c0968af3069a36c41458863079616042c282770a16369c22f80a1106504b6072857303b6094c0ff812d052e0db46e98cb102be24ec3298383891238121b6c1ff01ca094c09682970ae6076c029856f0ad20b3481480db05c217746518c3312fa0f2c4c788630b02161413b850b194e02844299140852f0b344be8bca825b094c0ed80e50ae6036c0968c3d19ea320c20e815f126e22ac15c82e5088203bc0558ce912622fcc43183ef07da086c80087dc819f07fc2ee80e504a615bc2b480db05c217d42f780cf0a161604145829719fa0b34658429783fe177407282530ade15a406d82e10bea17bc067850b0b020a2c671857303b640a42c0825301ca036c2ee81ff131e04b4677839b15120944734859907ce19243ce428b98b636c44c78cea84af0eec41983ef04ad094e2b980e500a615a40ed80a520521044569840504a6095e1dd84ab03464a02129c453132e1b5c6b483290ea1076e0ed805301ca37f42ee81ff19f2105c634898f0b0a0ff46f241db80a6373c67c81db03fe2f2a0edc05319f203941288c150daa419444a41538f36) (ReplayFast.packedGroup 6 0x9b433986790cce26bc16b82c084db048c01d8433011e21a42918e8f05c626a48f38557134e10ec1368950887711146a1426d8b3e17943e987a9165a26b2091c4330076148c0a992450026087c2a485b503fe09440218891150200fc008800f001a0dec140882304da048c1c64433808600ec128850d044e3cca119c5950b3208ca1ccc399058a1962160c4f905822aec67f440b9dbe0fae28187dc872b010c587435f8a461d2a091c1e700260044006839502463332136c1e704da16448578cd9072a0d7c091c19d254d047e0b1804b0d2d02ce08680b302ed01d63628be5023e0bfa029c365035100ce61e8cf319de1dfc1e1402f87da10ea016c023005a2e74246848b16ee38f2016c9b5176200b423e8074805b00bc641802d187900be02989b517622f8c0118033005e327c20580810a4e011410d83cf0032044417085270592048c15b807d07d6187461a440b80a612c44da8743176101d661c80331531014e02989b508122ec2029c43300ea26d45d88be30046152c1c886d309124cfc20582e100a510ce4da847d1761102e1fe828287cf48f41c9807c860349fc0954075936a2ec45f186d3081601d42358477267d01d603a8be3136a2ec420586cb095e1bb406d86d31182462423e868080eb2f8c4da8bb1081617241f380db05c21bb43698075006600bc61a8433267e14b418044338cee0b14659407597c6102c2e692070866110464189b517622f8c25783e71fd200b461f8c3b11ca312433b807488172f8c4da8bb10dda1b4c20585f8888332440168c468867310c0168c8c881726d45d8840b0afd0f9e369863b0dda172c1f39225081648b2210c07d10450fae316872508b90fa681484c31b5904261f584cd109a04221eec56305b90f2e1618bea86ab38547a94215904a1a320b9c1d3042901f6244848b07960d5403e8172879701f400c841507960d562048354879710f42fd8a3c87771324041407d8812105c03e4215820202e40cf407d879201f206bc51b0cd501f61fe803d082a01ec23e8b1d160a32842448ded04fa035c91585fb042a2c9403e4215a67e1e0410a89ee81af00f406b804c872304ac51e434394921f0216fcd4726790b7629282348263328465d82cd0572340a072c05701c900d61f48df5091200d2060c21b026100d616e83cb006a0b741ee403585ba32a467a834305ba0f2c67a8dcb195200d46f887f30ed21bd406083e91bea185434c8d59061a4d0c5e5864b1612094477c82df15da2eac82240c185ba32a46e58035018237bc608815d084237c45908cf514620f2c3b8905505862c245e587051ab2365c12883bb05da0e441a3885a88430b7421043e98d560b762458cf5086633d416e8df108c603046e58a9f0ed21bd45e5825108820fa46ac8def218a30442468df50ff62c5c0928aad0bba24ba1f4cdcb006e1454060853926863acc1f4864b0bba321c6fa446383fe013451844419b9633d45e58aed091a2d243fd42dd99ea0b74219cda9059e12346fa42dd891a0c5c2458dcb182233d43fd86dd05ba2a546ac42dd824a2a7c3b887350a422024128868b253e0b72217c06116fd035e02289eb01ad0fce292924486870b0c6cb40c187e60d0c6fa8487090633d40608677085e28c4219442f868637d4243842199ea03041eec3dd19510d0e67a862306850eee1dd8c1087e710841f983a119ea10bc74d86770867372c67a8ca916120b0c6cb86151df22eac5e5825115da41148f4442f884232a467a84831d01108601d8487173a1fea1f9c3cb1b5233d416784871be90fa66e588d31bdd0f7637d8cf5058621046cb43cb8e7e36a21ddcbb51bad0ede4568438875b237445988d71196236c31489ce85d3148c11a4299a2da2332148d23d1205096e15b8d9c848733f41628d9c833f213407d846c832b2c1455b413183b63a3a06bc2990521035606a924c80b301647c2405f802e15243c581fd11fa04c49a48525008a15240e783ad046a017c33686610a82034c7af894b04b624c415180d708a22f1a098c19f11fa149400b878b008a07fc2a481fd2692006c00881cf075a08d4330854101a6197c098825105d24cd2098cc9f032a2f2c27882c31266389470484950262389a0cfc8fd00ba149400b878b0a9207f40e782350cda1984316854108ee252c12d86bb0546219c0cf859d0266336458d419589e2327c02f815d1796307a0aac525075a01642bc41218a9208d202ec3b70436011402e85ab034606540ce854902420bdc2368ec7055e0aac3c6815509ee186412182371ebe15d426083ba84870edc09085ab033a065410d82f70f1a01742a481a308da05541e583e904860aac02281ff10b60d1c5a98aaf247a168a121c195034611b417b82ab131201742d581cf10b60d1c1218bd7008600821e5c195034611b415784f7098208d2090c3cb0b56048449f8251076e07fc2d5848f112104861db83cb0a4a01142a485ab024215d40ff82e9127e123c1a643cb8b5613e2090c5ab0796048449f43cb8b561a2c49f43b78a9201740fd82f70b5613e402e8f850346149479a825b8a4a1504316825b1d150dde01b865c86c300d40198bf8869713ec27a823484731edc11c43279dee14fa163c5af02d714fc11a40d5a0ba15f2069d0830a82216a00ecfb700ae00f400d801d058e0d2c069840b01a9034e163804d1f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc08386d1081e013408182790f7248f43b1813080a7103c2048103087a036c139830509a6014c734844684e7013407f810702223bec14f8259871a09620d3c9690ef6033474487d7034e1d743ad87170f661a9c879894284b30d9c13a42498116089a0c7c08b04fa063a100c8fd16920b020f9c5c50c6907ae37385c50bd21acc3c341d38ad6198433681b708fe07443a483d6836f19d41508354836b001405741ad837e06d445a41a586c2322a0cbc08b036d060e5f782c3183904e64009066821f0c841f4405d80ba0bfa070c68f0dbe06ec0ba8381049a203c5d281390305022e04585bb01c103960f5900081c3103c070808b008a036c2ee81ff060a167c20a841b072648f4087832d1b6a370462e8031075a4b74072410f821e1bb4199410f808a17740ff82cb1b6a370462e803116664b7429b8d53210636da072cd53042e0c72045c41504e6022c263839281171054045800d0116131c20780e1006a1bfc08782172002157c80680cf1d4e039412c410f8116103c26380350dfe03840ff810f0432157c6918f131b6a30346a9901521920494345831c821f022c20784c7006a1bfc20f80e103fe3c4c6e28db51b82303428e8b210ece1a8c3798d5315a236dc0c592bd1655022e207841b027a03840d6846501160ffc425810d042e01dc89e8721006a043c0958197164a23a436081d3034906b601a8829027a04340958f7d01c201e403b81ad0a520e4c91e855f151a40520d6d1390359074e365830303a621341538724835b0434410812a82f7320c1088cae82e7103c01a40e1881e00d42018289040210f430282b315520c3462780e10b6e16c44158bd3061a18140418335179a07cc0f8837081c3080430282b315520c3414485b101c20ae48928249203205ec0e2817303590ae630282b301c205fc20d839304b10ace21e82010512221c19c4289840209c621e8288840310f43028523056628f413883ff04010ace1d8833881c3119421e8605161e16ec1ff8a3d128e0384138830c840310f410082898512251c51e830d08060382144c43d0c0108065878200829748f440991f3029618344b3427190d20a220fcd0dd1cde3fbc4c38e9e83971c944568bb682cf1a1c01a869f1ee502ce0e58525008a0d542b586610cda19cc35d80b305c20f4a059c0450a4a0d54330866d0e8207e413886bb0ad604448a680b310be112c0b34275850236820fcc04506aa19b42b586610d7601ec0e585250ce60f4a0e5c04503f104e609c8ea9039509361268b2e846713d4281858f12b106de13a818e82fb011486e817c831f06dc047818f008a036c91e804d07a9082606d82e10cd2298a0dbc481036d063e4e28ded04a208cc5e08209031d08ce4e2823306950a8633a8f53008a4b02072cccf22c2039214fc881073e1ce214ec41f178508ee200823a8527146c5fe427b865a130a136c54705d105362a282e8826b1dd409a82cf0299093687b87ce847f1f6c37c82868463264c4a041f98cea0d520eacaa903aa05fa0dbc29b1082157a0d8c23f18f906361c9818c833b19fc0c7c045067100de015803717e506360c685f50bde1de40c680450be60c5c2088ded031e036c965418f97e6306416a8c0c831b0634240855e831b19fc1aa418b8526388a0c2c43d060106061c287fc821f10f4087417d808a0a820b9c19d05e5045e0e4811682e305cc026409b806e026a01ec03d0c85007e00f846082cf164c285409f813e1bda0accfa3053d055601f827a82a7074418a414d85760b4464241359966367c15c8774824f16cc596818f030a1e8a05ac7a50f461c5c76c8167031a0602053c20700160e22032c387036e16943e286b71e85008e0ee812680270df405582688023318c635838f18c1003e14e88ca80171204005400d88a2004a005c0b5001e0554005800f067202d2005c00f001602d401f814d091a09440088219008a385476f80431a46008c00691d11c7a0f145e5876719d21e3c23a840519ee062c833400b816a00fc0a6827d04ee003c021848d1a46094401d8023026a22ec0aa823106ae193c49d888f111625dc4d581b102fa088c46d8147014e38f4673824302a60f145e58bdf00ca0564074869d0d421dc457a85330a6a002c0b884d082ab07fc19c415382a633bc6078dd10566193c275819882a71e144b2413599fe38146ea8c6f0e2a2ad2007c0b500862c3c007803f02d9004e51e8034801f02d400681350cf600fc13e8277001e4bdc29f81f9046619a4008840b0902123401d801308ea18844b0832f1d3e419c1264135890212340078011007e02d413e840b06ca3cfc00980430a5e227c01d813508ea129c74f83b5065d04d61828135169e3a243bd80cd165e1d8438f932d126a29348518a42829b0e5405a412389760ce205ac14d007602d410f803f02460044007869305563b7c0f383ea829b00ec05a8227043e15240a9803f024609dc00981550d961b042ca8d0f0bb605342b8894b07ae11bc65e4155807602d4113821f007e048c13b814d0aca0b020a6c03b016a089c10f854905ba0b0205ac03b04da0f941718549001a00fc091827711063e14008815506be02d476f86bd258216bc0a6435f807609b41f282e30a9200347c2815505810b5e63f932284db00fc02181231e660d3202cc059000d048e01d8043002210cc09191e706be) (ReplayFast.packedGroup 6 0x86086800380ca02fc001810500e618f42a281df081e0194001810500e619a433386610c7e18e402e82510812008407380b7001639b407e83f9027e04540968da681fb000c039863f050102de001810500e6199c330805d08121242039c003020a151436586bf00ca103c010863100e6048405b84c30c92087c48d80fd05ea05b404881fd040e1dd205bc40f0042000c36586bf020a18c403980b707d2019400186bf020a103c01086cb0c6201cc09080b70aae10f406d891b101a24b411c8b2301fa052205bc40f0042000c36586bf020a18c403981212296017403284090c9202dc254821f0922420c0aa816c82432fb4082c0030d961b1401081050976116a082c0030d961b140108121024614040a0863f0c7a198c79081048283008400181210246140448780db1352188c4b4805d0c6601941288409087a039c19089ab067e050425891dd0aa2119a0a0ce7d151e1f844a784e5133d048620784090a5e000c0328021087a050431f82471e42140434384b10242227c07e8f3e8283103c0328339028203f434982c080bb019405f8065081e05b402e414186ce0e34207802100e60c846d0405d8006103c0108473028205bc039805d064206c425081f50d5d06c60b7805d081e11cc0108073021d01762078473004205bc039814100ca45c477280030c2e1b1435f8409044a14bc28581b10c9201720d8c065087a3b1c96382e682df11cc0a08021000618fc12384690d0d050600186c50d7e00840a0863f0c7a199c334816f0e023c846d682e30e0d05be00181410c7e3b1c334840f00ca45c40108ee50c2e258496382588283103c001855700ca10f406d814112362034591892d0c92052617a827706ca08a426b816f03d505062078473004201cc5f681ff081e10241a641238d961b14332812280070fe407e840f0812000c03282510042039c0a481411945052621e837b25163dbc413414197d630cc65885b9194d000e1fc8065001604fc08a848d08ea120400f8207014e03f4128840f08120084073844b07be04b46f28dc91bd2378c6f58c631d1203343bd92e5049a000a096c12d1c0a31b460b8df71b3a37742ae8dfd011a00940e68792825b04b46308be718d2317c62c8c670c123d6498e412d811a4b946c98dd51b9e37346078dc7039a009450f41058e0e36b207ec0bf00c902de0328021016d02762ec8e3480cb0274827923d12d202740328105089604b407e8948825b036c154410580ca04b404e843d247a112c1828ecf09623a241838a0e80cb288c06d8a25020a10f4032410581b605044b540fd8b4a052204ec291081e10f41c991f3036203f408284db013906c61c9840f1bd902764e2829b013a157a0d3c15d24361e5c25e419b81160e720bcc1f71b59054e06d8a2f01b629941948944825b10f40964149887a3c642e18a3a828310f44b389c900cb0194514413195d6275a096c37f1edd0486421842310790426105860e820f33f470282d91961040e293812081ff149c11a40c3840e02fc8d140a382da0e4a04fc00b1519026604586ed04123b8202ec1f707d1014e02e82fc8043103c010810304ee014c026807901fe041c1a280c2810f022c13b4021881204f402681ff0206039c1fc8087004237240468981026100860438111009a04f40ff80211c022ad467d4021827a021c01080990062014c0888511078a1da437a87710e6a1c34081804d00ee0fe422581ff01ce027c6fe8cfd058a193c5ef88b9059e0b646ce8d571bda0d340a3897c813f00c455a8cf919e61e14327852b15b10266029804d03fe027a010c10701fe013403c844b0132008204fce05156a33fa04ccb570e390086026805308d2120404f8021154e09ec1914021820e03fc026807900ee014c240809f0042246c1998290804307442608099004211b491e839313f5021e0e88053009a01dc03c810301fe041c0518087004204242368abc8147044408380ff0206013403c807700a6112c09e81ff01460f84298812d16ae1c745788ba7130240b45bb88d28147014c02681ff020604440968af1174e260461e8c6118da0b3c0a490330d32314204fc13d0146027a096c0e7187a2f2c09840a382060dba04fc10701fe0744026807900ee00842368109045e014e0968053013e103c026807902060444282833307260e341b79171014504b6029809f0ac6103c0268079020603fc08381cf07260e341b7816d110226ea051c88110aa126204fc47f06f6014c2078409009a07fc081812d0361014e23f805303a2013420781ff0206027c4a580a3109a09041c9923d1bda1082051c0a3028203fc08386cd0501027e0a08153089601340888bb9013e0a020a9c1530aa611cc0bc41538222028c28241418146103c204804d03fe040c1a640a38206102406d804d00a60c1434c832d02220d64051868506ca094403c807702a613fc24c8141081e074431181ff087a018c1b78853034e4742051c0ff020e2624246861a80a7103c081805322e2207a029c04d00a62004426863d01460fc44a58531010e192c207840903fe040c08880e71cd204c45bb8bdf06ad04c66e98cef0336317a051c04d00f2040c05182b4813f0cb40f782de80a718b4317804d00ee01e408180ff020e0444029832d0d9a18fc6a38efb109a04c41c683931102128c8cb8499013e4b0c2aa832a8263)) (q (ReplayFast.packedGroup 6 0x4b842658a4e809f294c0dd86df12f60eac3ad87b30ec225d452787a9141a1c7c0dd839702ea493c070815701d60642016c011076d0086010801d80f2025405d808b22e2013c0268087042e01dc001801d237a180c05080e7200200b43ee80f9045d039e0958072805b01e404a80bb000644f4414804d011645c4043801d237a02844268603042e07fc12890010fba04cc240802c803b0ff40268079012a02ec0459171003a2134001848b042e44f441480730256400414185d10fba11c4099401d812a01e405d808700e6000c11e801d01ba04aa05dc04d03fe0254027807904a2044407380bb082a2dbc07d8c5b19d61c241fe8da681f702ec20a80bb022201340ff804f00f201cc12880fb19f633fc67e86510bc20d0c5b283fd19e503ee027811116de01e404a82f506ca01340ff807304a2039c07d82cf18de381405887950bc21cc406b898f0f86192c32b858309d240140a940fb809e04445b780bb009a07fc04a807904a2039c635870907fa379a05dc07904a201340ff88910222013c3d6804d03fe01e4128830b01760b3c67740bb809a07fc04a807900e6094408880e716ee2f2c1e28cfb187a1da43288fbf0dea3384273813d1d91025605f8078809f01e405f807904a20254244804d03fe224404a811101761224282804f0eca07da027c04d03fe01e41288111000607dc325804f16ee2f2c2268cfa817701cc0958489012a01e4128804d03fe22440fb80790006013405d8111227a02545cb80731a8e061414192f907de0fb414082fb26720b5c0cd87dc812b122403c804d042e0444186825108fe00b68e880790116013410b8111061a09dc13e807304a2024c325802d012a2f2c6e881191aa9024e22b833306a240a203cc0fb00f212240494079820203ec24780788127024c02681ff011648f41c98ded104504060b8861a81f70f9c0a080798006024c04580fb083a04b406d8093011639a44ec8003105200d4026807700f2044409583ef151a0e4c730835b06d103ee0268079020203ec1a24141828205c411741418222024c045804d042e07fc0018035073602540968e6906e904b6049808b0006107401a804d042e333c800812a812b33ec6688cfd19de178496e4093800600d4095804d012604445cb809502472f442e885d512950256095800305060fbc0498185009a01e408882050a09024e02681ff03ee0fa40968003006a05046d18ceb0256024c0918bca812733ac03c81ff00060404049809517950506001812b230e04b408881ff083e07dc6d183e91b4a36bc28984930a6e0f4437987670f6a2dac38d8c5b080e36c204ac0d90222000c28281232106216c08084370bb205dc04a859b14022aba096c063022201cc06d81f7025a106402681011b6236bc6758505172e17840ee89d914b224e4512933504c20d0404a84b71416067c7558a46825b07dc088807301b61054096833713b104b60fb8123a66604f457941218c963c1a041c9a71336243c7b740138026004406d8083010b01148268b9108fe2f62009c0db01060114047801326260212009c0db0106011426c83bb008a07fc2ee8012823b004455740f78dca1ab407b80c713f104568ed831e822714b437e40c980223af204bc0110bf9023e00885fa80df10f4029c22b00230044045808f02e610f496c8b910b76025c06d85dd0836237c0ff8415002707dc00940118b76106c008401398b6368c018806e8023014c0b9843d012e12c406d859f08064c64341817f154a0e1c3f181b3152e3cb43b0875b1476235c3888745019202ac3f680110025014e2db80450bda17c4163804d082a1b1402285ed0b6216dc06d82e10116001c3a5849f14c60474799805281bf031c06489f8812f025c02280de812f013404b808b082a499c00340df812e022c30f4097812e11fc04580df01b616ec02b900d0645037e06f80450491037e2e680df012e022c29185f1058e09b42c6849f05ae39bc08940df8116037c86e8113882a001a06fc0970116092c06f9001094a0f6473782ff08923e4c78882a510f9025e04781151f26025c045825e812f04540898fef012e100c1fd4115822a4c4c0894115809a022c36d41138116023c11040978aa6117c43e406f9b4a36bc5a18da280ab005c40083e2809f013c18281211ba2371c29b80350c962d6c67785010ac21ed43dd86f30e060154607822700962b4401489a9088601ba02ac04f022a328c182850500aa40340278305009a2e5c6e8864b16b6371c29b85010ac21ef439a8115194633bc04b8c5f0f2a22e46e9813d1c5d025e05c8458809f37446e38537006a192c6d1808b1b06374c2f0855b0f6a1bcc73d8cef0226039c6028c0f009a1a6402781ff1aaa328c4448655098a317c6e4809708b1044e6e8808b1b06371c29b864b006a374c2f0855b0f6a39ec379812119de044c651804f181e24e47758677089d013e677808b1ba6178429b804d0d3207fc6aa86f1009e13140f1825111da1cbc6e441139ba2022c6c18dc70a6e192c01a8dd30bc2156c3da86f302423fec01a8dd10116374c2f08dc7181e23640898413167e09446e480971fed048606d86ed0bfe17ec96c82e10b961724045894b11ed04561668cee820b0abc4ce83b281fb147c14940d5952233da05bc0730006036c1c8914c80e7000c01a4065817e008202ec08b01a9) (ReplayFast.packedGroup 6 0x88404081ef00a21a1c2da80d88103022c0a881ff04a20a04448405181020144008808b001a16f404f85571c2a0ba40a6826d026603940d18bbf12c60fa4007847b124230c4488409f802216f404081ff00a20944045891b07460544448408180a20044045857d009a264c1188daf1816476c0758559009d01462de80810022022c00685b50dde014404f8035085202cc05fc08b044209747f7409f80a200442da80e70102022c21e81370166056404f40b383f20c3408a409f811608840f786c30c26037a028c08b00a10206045826d00a32f340bc400f8102007c00780510a46004404588691d1e05840069339034604ca028c63f0a46022c2b58a67013e0b5c02883e2813f02cc008800d0116339452040818c960342028ce9f0b6a3ee2001c5d901c6000a022d2db013d00f60b38cae805f0aac156801716050066040821b0032400402285270da6023401e823b021602fc028856b005e140c316812307fe0fdc2cb8439024e1f7408c8034824700642048130805f02d4062802e8217042c028826f024505b6005886d003620e20b3c82f0069026e1bb809b0349055e38c818882ab21446e9402d80d202b45bf822e8007000c016415380061a0a0a8c0030775052e00186ea8293000c5524141800606b209ec0031ee5007600e8232826f000c0b34133800600740e5413180060652097c0031ff504b600181d4801f000c007400d80060032095c01d10ed049e00e82be8247000c11640cf8006033a01cc0030071047600e87d48233000c37f411180061f8a086c01d14d9042e0018ab68203000c26c40fb80062e4a07cc003118103de001894681eb000c18940f180062aa2075c0031e5d039e00e864681c300741e940df803a2a0206dc0032595036600e894a81a3000c46740cd8006468a062c01d0e4902fe0018ea6817b000c3c840bb8006235205cc003147902de00181c4816b007428540ab8006232a04ec00311b901ee00188b680e7000c4554065800622f2010c0031189007e00188da803b0b84001c0db009e01cc00f8021087e01cc06d897901b601cc03291c910620c1400e800312de4444258886110b2200403d810b02a22b7a03dd2e108a6315451c402181b601cc00f8021016e04ba010c01f01b601cc03291c9060a3c040dd91d30eb61d14128813101b601cc03291c912f20dfc128808b00420294134822915f5007e001801d021a029400f887110322214450882c803f01ec373809d003e0194493896712d2029418284e1104e02d200fc0b9017a12c4884801f01990276032830500f602ac86580b9017a02fc2588863139a1534400809c81570194182807b0156432c05c80bd09620b9400f877a8157029434488a11269007e31e801f013b197c1ed8ade80f7029451186e912e6288c0c3893680cb031405d828101a201ec05d8065003a000c06d809d246e24bc0fb8e75267202ac00180db12e210d414140ab8006048c93f82830eca0ee4343409d81a202ec055809d01b2019400e8003209e04341a989c481a302ec0d78072818b01941c940bb80ca0a42055c065003a257c0de40a9890223f2050c47f0f55023600e8fb6810f007480640858046013a03bc5e1009d01be01480ef036a0a52034c65911260b6476d405380462a8a009c43d00e6004c14c88cb0046266c01a892700d2014c76a808c80a7004c4b38a230e1e1e9c5968a288027008c039805300260c140d089a711ae24dc4b9806900de1c3c3af8379074901be76a8035089228ea009c05300e6235c02980230026269c49b83251e89014e0118f330c19008e03b808503ee011400880db004617ec21e837b029602ac0b68761014a3dbc46b8ed712e5008e06d8077010a07dc037836501561d643a38053087a11247b788d713fa28ec52a80f71eba018c011406f802201bc13e8411045501be91e801100de271406d8077010a07dc055875b0e8a1d643a3806f008a370405480a50452333c5e08581017609a42878087118a3f0446880a1018a064a050c08501b6011403b81f701561d643a388c511ae070c3ad874504ce236c40281c71b8209a428781ff0bba0a1414385391d661ae43da87290c4a469c54540878452036c03b808503ee02ac3ac87470ec21c440228dc1014a07fc2ee81bf010e031c07880a10509021e66780a5010e03140c980de810f021403b89ff0dca01140fb808701e902ee03b81f7023a01ba055c3a7074a06fc46d406f8152029403b808501b622f44ed89b90dca01bc5d140a9808a07fc2ee923d1b8233b428a8c5d01521e5484c85dd131d02a60088dc2814343fc39b40958372249a042c077008a023c0fb8a23087a28a41bd8084811b112450e4085944e442426e40778022281c3768045257e01dc0428305065a01bc3068a09126e05140684087887a023a042c011010901e6157813480ef011437692bf01b61f8c51180450dda4afc50e896701b6232c0e080770b8e031c514887310de10945969017024e135404687a10f461e9c05487471db21c3c7e08ed50b1208fc1bd813680ef17740278011140e0114047843d13fa013c0088a0712b627dc1bc8f6e80cb0074032404f94b624e4512804f03761b7c4bd83ab0ec225d43d48b2d14a5013e21e81bb0dbe25ec1d587610eae1ea44ba82ef014a013c05588d9003a042c529836b141a296425884b5148e))) (q (q (ReplayFast.packedGroup 6 0x12c434a8657042600246af89ab1bba018473790dd1a8e18fc0b64015805631b40118cfd0e3200a4031908b1c0200b46fe8015004a38143278057167a1b641ae81990e5a1ccc6ee8d5f09d61dcc385806f006a0fdc6f4829d24cd015e00a8409005a37f40128e05000200ac6f68e690046380463686410212357c0a38242804b009400ac001002a123470240119ba600ac636802300c6422c67e8e0100221fda029cae72175005667e8dd3153e1da437a802b0046018c84581551cd237b40168dfd1c020004121809f002900b624080008057008c031908b0002105c0158154804b123c0004023800e00b46d880250aae018c0008cfd041a0b2401181551b860adc1678ddd04a2367470280a11cca185429283f324ce0bdc02b80c508b900b600081b71c0a00b4121802b085900b600380251ba633f454f87710e6a06dc5b98e05100e20240ff82431abe13cc41b402b84a202f2012c48b000300ac0008e0119fa00b465840019962000470282d919f900060128557211633f40298dd300562f2c128884f0c2a000402c80f5093501666588025182e009c0298d831ba63d2c3b38e7b0aae00ac6af82231fd6011e0238ab880030004029802b004a305c6368ae700222cdc6af40019962014c6e98cfd004a3de416c8e05182e000423f8dfc80a733f465882d9070501062048034807332c4015802d836e0102012ccb1005a213c34c8d5f009a00946fe81ff007202346ee810701f211dc8c48df705b61cea01cc04d03fe00e4083402d9b620b3467e4025804a0c5c0154025809a07fc6588cfd004a1dc439a815705b2213c0168e04804b32c467e80250906010616c8e04807333f46e98bcb109e00b630a825101f200e457382b0805733f465882cd1b6100966e98cb11d4611fc70240239c02012c6e980231c0a147485880251bfa00ac6d882cf19f900ae67e815505b209446588243031a04943458640804b374c01580231c0a14741e287710e0a1d9c379804b00e20f340ae92c5196236c467e815504860b540928dc30d1639a442b8147102d008e02581b708fe36c46fe81630dc601c200ac1471abd004629c80e901da03bc012804903922dd46c18dd3075e2f7c3e892dd00e21b843b38e7b1572078c0a2905f0f9a1f4c3a681911eda046c0444007811e008c00380112582152416e8015066a07ec00b820700f1005600a80230022001c2a482dd020601340f888250672008c2408058802b008c00880070a920b740ee8f851e2a081c10a4007802a014c011800700220c82003c00705c60ef405f8041004601ec62d8409018100560118011066a0ce4881810e802712144ae4011811e008c036856d0082076c00985ef006a03c404a8319012e19fc0db85c90b9e159c2ab8011031e02648f5801514e600b458e85970286206a016c6590d1a08bc44c802d1db60c247dc80d4802b008c01a80f10cb247ac2e485cf0082004400a8017014a1a34117889900d23b6c2058fb920ca33dc548881b142229da052c015008200441fa8b1c813306dc0118cd7019e081c4124097804617bc01a80f10b92173c020801119d60b8c096814f184a033a009c013012d02060ad82e311f501b637680808083008c026841100820f040ce806d00460104094833880db01b41e0817d006a02940a4811102a6203c05d406d80da01041e08393071a09ac0118339065e15b4104911d097101b601a804100460344036809901e20dec19e406d81a21bb403680410782065c064909c81a3008c19c8040812f1bb404b404192be010420886ed1d0a010420886ed0ada159c03680e080830104003808f0a920b7410040cf80462c52047c013011d0106011840d079200d4047823500821ffc07840c38186033a060c0ef006902fe6d18c0b00320542054c31b0c1902860db80a08133173404c409f8c9e099202bc6bd00ad0256008865a810f06fc04a408180223a5a03ac08b1dbd015e363807480a30434122403b82a2089a00ec7eb1b01003e61e8cfb19de06ac6784003801e004491b8003096625c4497811d001a00740b9843d0a4603040d182e9086a48cc970808b08ea23f200ec00f0022000c538800d125e148c207812a8007000c0288057010e00740078011007614a489c830f0cc642fc045840f083600d408c932704aa4ccc0af814a80a3003c00e8011007614a489c830f0cc6022c004403b811600740408686803b003c00e80bf0101007601d800f002248dc001916301c60074215843101161bbc0288529026d00ee001800f0116027c11092670152103c0608529007502a6001808b013e0884933800f081e030429480a8818300442df91391a9502fe0088c8680770044045840f026d0076008800321ba0c3401d400388360044001800d001e022c2078035051e00742df85291cce2d649998651027a2f4445f4003801e004408c89d90b3e01944eb800d0382000c2f385c5137102ce40a80aa8103022c05440518116088405f9082807703dc0b9400f801e11fc045803b00162e74160403b811623f2007c40f006a034400880810a46030402880b3082a15ac06f81ff04a2022c0278891001e111418883cf264600ec35440d1802200d40a58415010202cc0ff82510116474444881630f5d02ce291801101163a3c026840f006a0b8c07b40818102027e0b9801104e1020604582270116) (ReplayFast.packedGroup 6 0x14c1c5804706760142029c03f002600f4113808b17150146000805319362b1c6194047868e093a022c0c7019602ba01fc03d00fa02c40238305011600fc311848d036e01140ff830d10f63b8c16984de808b01f4023808b007e06dc2468d2b007a026c0588e0f0e661dbc04482d3195e2fac5908ca2807f011c03e803f008a01b4054404580fa011c04581ff008a014405e81a901110146092868b0cdd01165b980b1007a026c54383731c1e303465087330ede486a01fc07d007a00fc43d82d50e2900fe0108047011602c401f807d007a07fc11181e90132011405e81a91045011e03e805100fa020c01f803d043e079c4d78e65231201e402f403f812a00fc03e8047036e22a4054c0b1007a02a416a8dd50cb22f2a054c0b1007a17aa023c095007e01f40238125091a2e1405680a8808f02c404a803f00fa00f404d855f008e278400b849a815b00f44f38020815300f45fb8020812b07fc01f808b00fa025409280890d1606a204ccbcb06e5025605881ff00fa2f2c04482d3194502260588822807f01f401f8051816626ba01fc07d007a089c001821f0a9207fc04a86150a4a310405a82f114ce02a485d8051007e02c4044409580fa26ba048ce6d09fa081c0fe407d80fa000c5a4809080fb01f405681b7012a02e404c86fc81730254058807d015a06dc01e809b0ce2008c8c4861d002e1cac023402385da008a04ac07d015a06dc04a803d044618ac43281b7007a088c24d801705da19c439380b78bae2c2a056c07d015a02ce01e802107ca1ffc02bc52500ad02b60ff80a981622f2c65182cd1b4502662798022812b11fc03e4083807a089c1f2802080fb23f4058803d089e224c0298bcb02f607fc01e805311263b6c036c4f300d900f601e848d010500f603e803d0535020e03e803d002101f603e848d010502261a682c91045020e041848900f9020e041803d19460b4c6da407d8112000c01e809500fa030c0d4409581122d24001803d01620e840d48164811300f42af407b86c6380a01ec12f00f6122403d841700f6022420a80130742000400e80ad00a6248c3278c3301ae102401e408988fa01ea042c39b078a113a041c0b107422f2a03dc07b025e02c41d08bcb0f95020649f82b7059a327203dc0f900f642141a48081019a02dc267408180063ab41c9407b825e0e84058837480f30b24059407790c60cc2039c3a51fae026202dc04f00e6111400c802122da3b4a020c5a1092d008e1868021934e025403d8445010500664fb89fd1226006401084450151006600c8085132100660ff89fd009e001c4c88319000e0084222860c8027004c05880790081004e00980230916006402d81b7043e020202dc48b0abe01dc02d808b05160e3203bc48b045d004e0098077082e149c045867f04ee09f407f808902d60d3c19340778026063403b40aba4c6007203bc0b100f200d202dc48b11f9008e245807712ba122c03b88fd00463fbc08180d308ee3a7a011c409006a01dc0818023091611fc09a8bd700b6105c058841504ee01e202dc34701ba02e402d85ae804700642458077004600d204ec0fd1c1d018607589aa800f249c05580071446070403084e30f463b6404e8a210302259a05cc59916f902ce1668ca08163000c00080a50b4a013a052c09d14ad02867af800c813b28a404e804f088a1834514831b127901667af808b04ee104402c80348047056c011409f8b8607ca003c0070165013e003804e80bb001c02e4099800e050204bc0070279025600389a8811f001c4ec4089800e0be203cc007023101de003878280df001c70a406d800e20da035c00702c101a60038e3280c7001c9464061800e1d3a02dc007138d016600380b880af001c2bc4047811634ac1868e0f0e5a39ec5e5822306ae303c6aa804706b9014e16c801c8053054401480531b5e0b3c7014053800e0f9411389a90073010420a802f8bc20002014c007081200d40148cfa805b107c006402b862e23f200ec02b1c06007447e802d005e0e8438a402f800e022c0008cff1baa26a455a85e118de104401a402d91fa33fc2af822f003a00b46ea402b803a3754117855f11fa33fc015802d83fe00b45e5402b800e23f487888fd011633fc2af822f003a37546598dff005e30640ae802b20aa2bc402d82150bed00be01780070afa05842578104805f1e6c59c402b800e00746ff8cff11fa08bc6918dd51966018c0ae921b17961db403487990a9210bc27987f10aee377c0908df8803b00ac00c88fd19fe022c01c8409006a007420b8c6e805b022c128906500b5007647e808b19fe30042af822f183232cc077802d03fe01a4412802f06760d1c00e402d84c61e541e380b10e66001409d870300d500ae020800711fa022c00080771c0500a620a807700010096003857c8047001c0a5400d800e003200acbcb1c7900460c59015057a367a004c1e5008100060048c17025e0002004c001001237f400a80251abe12140084015802a36c4015802300c6422c0008253091e33f4000815500a6096a012c0091bfa018c0118015044e36c467e8029211638044d580251bba14dc1678bdf1c0a120c6e940258012018c0118015044e00ac636908b0002018473790dd24ce18fc7af828d02da26143f280fb167500260318023002a089c6d88cfd0e3200a48458e010002)) (q (ReplayFast.packedGroup 6 0x7fc325832d137a008c0a2800b00ce00c4079400b9fd60bac5ef4009800602c4055400580a6000c058904e8007002c001802500e6013c002805700121564030400d974200e402087668013000c0104005809a000e002848d001200f4002848100be003c0ff800b008e000c000800d0026018c10c806d00ae047c029400d8006000428b803d001601cc29b864f009e029444585a10019003e007801100160f72008c009007a07fc007803f009e027c05285570016011c314801f1de22952007c005025e088a004c009091a0012006c00b0c52189c447908e8013011c001800100160034004841f006a10242138411006500160ff800b04a20014009800f036e149444886fd00a1003e00281ff11fa087410c80030026002c128805900da00742af868d0002224c007904b04d604ec02289770c5216b2007c00b00ba0d2c037801300b201b401f801d045e015c751804900ea1a4c3b3801b055a39ec03e81e0800b07fc02c807300060004008804f005e00d40078057044611fc02f815d0046143c59080710ece00140258773007a499c7bb841f1596005a007c00f002211fc02f8073042e000c027802f006a1044001827d04ee002c0494011801e000c039805903fe0074117804f005e00d400a8223104a1fc40088023000600042878ea30ece1da43c786f50f62124c7f7803d0a6e359200ac00f03fe085c0398003009e00bc01a801d081200fc036839b1fd618a4052400f91fa014c11380510006040407c8eac8017002c2468015001e01ac005852500d202d40db87f500410056007801900be01cc02c804f009a01fc02b808b004e05740178035002a008e204806c802b002c007864b097e18b402d800d00f6022400a80790d361c9a00cc00f001619dc03f400b80060004011801300da011c00c848100be145c1df87670f1e002c23a8b9d027e081c09c80808047000c0278073005e00d4204800f00420c3400180730032013402b8001008e145c240805f00da0efc23a876700220ea4379906b0079006647e8003001e000400e85170c9601641178019002630b4015806d1246224c0d3849316710066007822f004623f2007c00f091a0062007c0030002003c009864b04a201b40238029043a00dc0168039934213bc3ec402d801e00a410c803f0006004c0368d230032011c1df8767001600042b5804f0b42189c08b813f00aa00f2014c2c1014e006600788ff0006004c03680010a3201647a587670ee615ac00c86610cda074c06c82a3008a005c0168cde803323f4117832d1495003e01c81ff0c9601cc02f800f082a00042878029065a006401e8ab30f6a1eec37987030076015c025836d1526004423c80588077085c01f929b00223b1c23c8477045d0066014800f082a02340418417003100a601d800f80e607fc325806d005200f4007853708aa2f7c02b80c3073500a604b832d009e01cc001802f006a000403681ff0c96010c53c82230106154c42d8029012a09ac14b404380862ddc1e18feb0ece00fc3b992671eee107c56b8016812f013c0398003005e00d400081ff0c96088411380970202003a04bd2671eee107c08080328073013c039803900e6120402c81ff0c9601b45ad839b17be3d2c7f584ed0a6e1d9c01f803d0f1e3fbc9a38493108a004204ac0550d15024629e8874810b026c02c8057010a00fc322877100920574840407f8a02008200cc01904f9014603f80588033014400c4007800e07b202dc27f00b502260508018801f001c0074033800e00ca041c27f07690206003820e80fb09fc3ee407b8bae006203cc7ef003101ce0038cfa80db001c677405f800e33e202cc0071905015e0038bf280a7001c6754047800e33fa022c00719c1010e0038c3c807f001c668403d800e33c2014c2370031005e0038cf2802b038c00c4011800e33da004c0a50c52025a003c003000e002400b803d00220f9417182c10a92015a008c0b10022001c5e580148023001c0088013091e00a2008c007002e0202003c009000e02c4021848d002e00f406d8ce6800f010c2468007002e0042003c03f0086001c004826b091a011400b803d19ce0844023820700b23e12022c017007a0e62003c2770452010c24680170d4a00fc0eb803d19ce084402380131c7a07641e287710e1a080c1b283050162001c1c6823700e600643ac804502d1010e01f8043036e005c01e80530a0e08441e5403f8042002601e8009044e07fc009801501622f2a00ac0171b260adc6d14009801207fc01f848d0162005c00a40098012014e00b822f036e2a7201fc48b007d011e00b807a807f004c00480171539002601e80b103fe005c004803f091a1e2424680b1002e2cf4399876f164238f201fc009016207fc01f80b1007a026c86a87330ede005c59087ca8013105c023848d0012005c01e8ce680a3022c05140098116011c24680170002002435240478912010a01fcbcb007d010e00b822e807f005c01e8182802f005c01f80130086008c0594043807e004c0148017007e004c011c023065d005e01f8489007e005c245855e802f00fc009803d044e088c0218017082e011a00bc62b05da004c2418113093619c43938017016d010e01f8013007a089c11182ed008604942408147012227b44324047807e004c01e822704460bb404581ff01622f8c04e872d1d06) (q (ReplayFast.packedGroup 2 0x600181ff01620014182808b0002002c00981b70432087403680471a4600fc02b803700920024858808504ae02f40039263000607241d78557011e192c0068091139100260db84810cfe0022005c003000a0c14058808f13920194043890723a61d743a68077000602c4045808f00e600bc01a8065060a) (ReplayFast.packedGroup 0 0x10162013402b800301b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29922 : (runProg 6 (evenMask 217) (s29922,get4 s29922 0) p29922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h96 h100 h102 h106 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R (R Z5598 u36 36) u96 96) u100 100),Z972,Z972⟩,⟨(R u102 Z1957 102),Z6767,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2911 u88 88),(R (R Z7564 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4568 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1141,(R (R Z5974 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7034,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3118⟩,⟨⟨Z390,(R (R Z4936 u76 76) u126 126),Z390,Z390⟩,⟨Z1392,(R Z6190 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z7215 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3352⟩,⟨⟨(R Z693 u46 46),Z5196,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1516,Z6406,Z1516,Z1516⟩,⟨Z2700,(R (R Z7410 u24 24) u88 88),Z2700,Z2700⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4118 u76 76) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R (R Z5712 u36 36) u96 96) u100 100) u109 109),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1978,Z6824,Z1978,Z1978⟩,⟨Z2961,Z7641,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R Z4730 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),Z6024,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2218,(R (R Z7084 u24 24) u88 88),Z2218,Z2218⟩,Z3188⟩,⟨⟨(R u65 Z434 65),(R Z4988 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1409 26),Z6252,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2551 49),(R Z7243 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨(R u79 Z749 79),(R Z5266 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6472,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,(R (R Z7501 u24 24) u88 88),Z2755,Z2755⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4234 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1059,(R (R (R Z5767 u36 36) u100 100) u126 126),Z1059,Z1059⟩,⟨Z2039,(R Z6905 u82 82),Z2039,Z2039⟩,⟨(R u127 Z3056 127),Z7692,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4795 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1295 26),Z6084,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u106 Z2271 106),Z7121,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,(R (R Z5043 u76 76) u112 112),Z512,Z512⟩,⟨Z1465,Z6314,Z1465,Z1465⟩,⟨(R u49 Z2610 49),(R Z7282 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨(R u15 Z767 15),Z5350,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6564,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2806,(R (R Z7519 u24 24) u88 88),Z2806,Z2806⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4458,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1094,Z5835,Z1094,Z1094⟩,⟨(R u106 Z2113 106),(R (R Z6950 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3099⟩,⟨⟨(R u79 Z344 79),(R Z4890 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,Z6144,Z1356,Z1356⟩,⟨(R Z2477 u46 46),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u63 Z3269 63)⟩,⟨⟨Z583,(R (R Z5127 u78 78) u96 96),Z583,Z583⟩,⟨Z1497,(R (R Z6368 u24 24) u88 88),Z1497,Z1497⟩,⟨(R Z2671 u36 36),(R (R Z7319 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩,⟨⟨Z938,Z5405,Z938,Z938⟩,⟨(R Z1814 u100 100),Z6688,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2871,(R (R Z7539 u24 24) u88 88),Z2871,Z2871⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4034 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R (R Z5613 u36 36) u100 100) u112 112),Z979,Z979⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z6793 u24 24) u88 88),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u49 Z2926 49),Z7568,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4578 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),Z5982,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z7042 u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3122⟩,⟨⟨(R Z400 u88 88),(R Z4946 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1396 26),(R Z6204 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2538 113),(R Z7226 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),Z5202,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6422,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2719 49),Z7429,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),Z1023,Z1023⟩,⟨Z2009,Z6836,Z2009,Z2009⟩,⟨(R u26 Z2978 26),Z7647,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z258,(R (R Z4740 u76 76) u96 96),Z258,Z258⟩,⟨Z1280,(R Z6036 u82 82),Z1280,Z1280⟩,⟨Z2237,(R (R Z7088 u24 24) u88 88),Z2237,Z2237⟩,(R Z3201 u46 46)⟩,⟨⟨(R u65 Z446 65),(R (R Z5006 u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z6268,Z1413,Z1413⟩,⟨(R u113 Z2572 113),(R Z7254 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),(R (R Z5274 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1629,Z6490,Z1629,Z1629⟩,⟨(R Z2776 u38 38),(R (R Z7505 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4262,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R (R Z5777 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u102 Z2059 102),(R Z6912 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3063 127),Z7717,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4836,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1299 26),Z6108,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2317 u46 46),Z7135,(R Z2317 u46 46),(R Z2317 u46 46)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z6344,Z1479,Z1479⟩,⟨(R u113 Z2624 113),(R Z7291 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6600,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2834 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩⟩,⟨⟨⟨Z158,(R Z4498 u112 112),Z158,Z158⟩,⟨(R Z1100 u24 24),(R Z5886 u82 82),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z6954 u24 24) u88 88),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3106⟩,⟨⟨Z354,(R (R Z4905 u76 76) u78 78),Z354,Z354⟩,⟨Z1364,Z6164,Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z589,(R (R (R Z5144 u78 78) u96 96) u112 112),Z589,Z589⟩,⟨Z1502,(R (R Z6376 u24 24) u88 88),Z1502,Z1502⟩,⟨Z2680,Z7336,Z2680,Z2680⟩,Z3633⟩,⟨⟨Z949,(R Z5410 u109 109),Z949,Z949⟩,⟨(R Z1894 u38 38),(R Z6731 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z7544 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5648 u112 112),Z986,Z986⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z6799 u24 24) u88 88),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u113 Z2943 113),Z7581,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4584 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,Z5992,Z1174,Z1174⟩,⟨(R u106 Z2186 106),(R Z7047 u82 82),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z404 u88 88),(R Z4953 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1400,(R Z6228 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z7230 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3397⟩,⟨⟨(R u15 Z741 15),(R (R Z5212 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z6438,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2733 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4186 u78 78) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1039,(R (R Z5748 u96 96) u112 112),Z1039,Z1039⟩,⟨Z2022,(R Z6884 u82 82),Z2022,Z2022⟩,⟨(R (R Z3013 u90 90) u126 126),Z7666,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4749 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1286 u90 90),(R (R Z6048 u24 24) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,(R (R Z7093 u24 24) u88 88),Z2242,Z2242⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6290,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2594,(R Z7263 u82 82),Z2594,Z2594⟩,Z3491⟩,⟨⟨(R u15 Z759 15),(R Z5307 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2782 102),(R (R Z7510 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4276 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R (R (R Z5781 u36 36) u100 100) u109 109),Z1076,Z1076⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6918 u24 24) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3086,Z7762,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4860 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),Z6118,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1483,(R (R Z6355 u24 24) u88 88),Z1483,Z1483⟩,⟨(R u113 Z2635 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5374 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),Z6636,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4514 u36 36) u96 96) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1122,Z5930,Z1122,Z1122⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6971,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3110⟩,⟨⟨(R Z374 u24 24),(R (R Z4915 u76 76) u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R Z6172 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1507 26),(R (R Z6390 u24 24) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2688,(R (R Z7399 u24 24) u88 88),Z2688,Z2688⟩,Z3641⟩,⟨⟨Z960,(R Z5416 u126 126),Z960,Z960⟩,⟨(R u102 Z1907 102),(R Z6748 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2896,(R (R Z7549 u24 24) u88 88),Z2896,Z2896⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z5670 u36 36) u100 100),Z1005,Z1005⟩,⟨(R u102 Z1969 102),(R (R Z6805 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),Z7621,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4638,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z6002,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2203,Z7057,Z2203,Z2203⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z415 1),(R Z4964 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),(R (R Z6240 u24 24) u88 88),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2547 49),(R Z7236 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3437⟩,⟨⟨(R u79 Z745 79),(R (R Z5248 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6448,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4202,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1052,(R (R (R Z5763 u36 36) u100 100) u109 109),Z1052,Z1052⟩,⟨Z2028,Z6896,Z2028,Z2028⟩,⟨(R u127 Z3045 127),Z7672,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4786,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1291 26),Z6062,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2261,Z7106,Z2261,Z2261⟩,(R u63 Z3241 63)⟩,⟨⟨Z470,(R (R (R Z5018 u36 36) u76 76) u100 100),Z470,Z470⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6298,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7272 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩,⟨⟨(R u15 Z763 15),(R (R Z5317 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6534,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2792,(R (R Z7514 u24 24) u88 88),Z2792,Z2792⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4426 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,(R (R Z5786 u36 36) u100 100),Z1084,Z1084⟩,⟨(R Z2105 u42 42),(R (R Z6946 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3094,Z7824,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4865 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1308 26),Z6130,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7181 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z574,(R (R Z5087 u78 78) u126 126),Z574,Z574⟩,⟨Z1493,(R (R Z6360 u24 24) u88 88),Z1493,Z1493⟩,⟨Z2665,(R (R Z7313 u24 24) u88 88),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u26 Z879 26),(R (R Z5379 u36 36) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1808,Z6656,Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R (R Z7533 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩⟩,⟨⟨⟨Z179,(R Z4546 u96 96),Z179,Z179⟩,⟨(R Z1126 u88 88),(R Z5962 u82 82),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2171 106),Z6980,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3114⟩,⟨⟨(R Z379 u24 24),(R (R Z4926 u76 76) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3325⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),(R (R Z6396 u24 24) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2696 u100 100),(R (R Z7404 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3647⟩,⟨⟨Z966,(R (R Z5465 u36 36) u100 100),Z966,Z966⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6754 u82 82),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R Z2907 u88 88),(R (R Z7556 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4010 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z5606 u96 96),Z973,Z973⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6768,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2912,(R (R Z7565 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4570 u36 36) u100 100) u109 109),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5976 u24 24) u88 88),Z1142,Z1142⟩,⟨(R u106 Z2176 106),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3119⟩,⟨⟨Z392,(R Z4939 u76 76),Z392,Z392⟩,⟨Z1393,(R Z6194 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7216 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨(R Z694 u46 46),(R Z5197 u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u26 Z1518 26),Z6410,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2705 49),Z7412,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4122 u78 78),Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1983,Z6826,Z1983,Z1983⟩,⟨Z2965,Z7642,Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z4733 u76 76) u78 78),Z244,Z244⟩,⟨Z1273,Z6026,Z1273,Z1273⟩,⟨Z2223,(R (R Z7085 u24 24) u88 88),Z2223,Z2223⟩,Z3195⟩,⟨⟨(R u65 Z437 65),(R Z4989 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1410 26),Z6256,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2568 113),(R Z7245 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R (R Z5269 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6476,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2757,(R (R Z7502 u24 24) u88 88),Z2757,Z2757⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4238 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,(R (R (R Z5774 u36 36) u100 100) u109 109),Z1063,Z1063⟩,⟨Z2040,(R Z6908 u82 82),Z2040,Z2040⟩,⟨(R u127 Z3057 127),Z7696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4797,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1296 26),(R Z6102 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7123,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5047 u76 76) u109 109) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,Z6316,Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z7285 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨(R u15 Z768 15),(R Z5352 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6566,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7520 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4466 u126 126),Z141,Z141⟩,⟨Z1095,(R (R Z5859 u112 112) u126 126),Z1095,Z1095⟩,⟨(R u106 Z2119 106),(R (R Z6951 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3100⟩,⟨⟨(R u79 Z346 79),Z4892,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1357,Z6148,Z1357,Z1357⟩,⟨(R Z2478 u46 46),(R Z7191 u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u63 Z3270 63)⟩,⟨⟨Z585,(R (R (R Z5128 u36 36) u78 78) u100 100),Z585,Z585⟩,⟨Z1499,(R (R Z6370 u24 24) u88 88),Z1499,Z1499⟩,⟨(R Z2672 u36 36),Z7321,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3619⟩,⟨⟨Z940,Z5406,Z940,Z940⟩,⟨(R Z1815 u100 100),Z6713,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2881 u24 24),(R (R Z7540 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (R Z5614 u36 36) u100 100),Z980,Z980⟩,⟨(R u102 Z1962 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2929 49),Z7571,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4581 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5986,Z1167,Z1167⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7043 u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3123⟩,⟨⟨Z401,(R (R Z4948 u76 76) u112 112),Z401,Z401⟩,⟨(R u26 Z1397 26),(R Z6208 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2540 113),(R Z7227 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3378⟩,⟨⟨(R u15 Z728 15),(R Z5204 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z6428,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2727 113),Z7443,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4146 u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5739 u96 96) u112 112),Z1025,Z1025⟩,⟨Z2010,Z6847,Z2010,Z2010⟩,⟨(R Z2986 u42 42),Z7649,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z261,(R (R (R Z4741 u36 36) u76 76) u100 100),Z261,Z261⟩,⟨(R Z1282 u90 90),Z6040,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,(R (R Z7089 u24 24) u88 88),Z2238,Z2238⟩,(R Z3202 u46 46)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z6272,Z1414,Z1414⟩,⟨(R u113 Z2573 113),(R Z7255 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3467⟩,⟨⟨(R u79 Z755 79),(R (R Z5275 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1630 u24 24),Z6494,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2777 u38 38),(R (R Z7506 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4266,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1072,Z1072⟩,⟨(R u102 Z2060 102),(R Z6914 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3071,Z7725,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1301 26),Z6110,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2318 u46 46),Z7136,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R Z5054 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z6350 u24 24) u88 88),Z1480,Z1480⟩,⟨(R u113 Z2632 113),(R Z7292 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5369 u96 96) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6612,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2837 127),(R (R Z7524 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩⟩,⟨⟨⟨Z162,Z4502,Z162,Z162⟩,⟨Z1110,Z5890,Z1110,Z1110⟩,⟨(R u106 Z2164 106),(R (R Z6956 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3107⟩,⟨⟨Z357,(R (R Z4908 u76 76) u78 78),Z357,Z357⟩,⟨Z1366,Z6166,Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z590,(R (R Z5145 u78 78) u96 96),Z590,Z590⟩,⟨Z1503,(R (R Z6380 u24 24) u88 88),Z1503,Z1503⟩,⟨Z2682,Z7340,Z2682,Z2682⟩,Z3635⟩,⟨⟨Z950,(R Z5413 u112 112),Z950,Z950⟩,⟨(R Z1896 u38 38),(R (R Z6734 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2885 u24 24),(R (R Z7545 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,Z5650,Z990,Z990⟩,⟨(R u102 Z1966 102),(R (R Z6801 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2946 113),Z7583,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4586 u36 36) u100 100) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z5994,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R Z7048 u82 82),Z2189,Z2189⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1401,(R Z6230 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z7231 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3399⟩,⟨⟨(R u79 Z742 79),(R Z5236 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z6442,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2738 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4189,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5750 u96 96),Z1046,Z1046⟩,⟨Z2024,(R (R Z6887 u24 24) u88 88),Z2024,Z2024⟩,⟨Z3018,Z7667,Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4758 u36 36) u78 78) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1287,Z6050,Z1287,Z1287⟩,⟨Z2248,(R (R Z7094 u24 24) u88 88),Z2248,Z2248⟩,(R u63 Z3234 63)⟩,⟨⟨Z455,(R (R (R Z5015 u36 36) u76 76) u100 100),Z455,Z455⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6292,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2595 49),(R Z7266 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3495⟩,⟨⟨(R u15 Z760 15),(R Z5308 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2783,(R (R Z7511 u24 24) u88 88),Z2783,Z2783⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1081,Z1081⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,⟨Z3087,Z7766,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4862 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1305 26),Z6120,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7176 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5077 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z6356 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2636 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5376 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),Z6648,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R (R Z7529 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4515 u36 36) u96 96) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5934,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6975,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3111⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4917 u76 76) u78 78) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1375,(R Z6176 u82 82),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R (R Z6392 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2691,(R (R Z7400 u24 24) u88 88),Z2691,Z2691⟩,Z3642⟩,⟨⟨Z961,(R Z5417 u126 126),Z961,Z961⟩,⟨Z1913,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1913,Z1913⟩,⟨Z2897,(R (R Z7550 u24 24) u88 88),Z2897,Z2897⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1006,Z1006⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6806,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2955 113),Z7626,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4706 u109 109) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z6008,Z1181,Z1181⟩,⟨Z2204,(R (R Z7068 u24 24) u88 88),Z2204,Z2204⟩,(R (R Z3175 u109 109) u126 126)⟩,⟨⟨(R u1 Z423 1),(R (R Z4980 u76 76) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1406 26),Z6242,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2548 49),(R Z7237 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5258 u36 36) u96 96) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6450,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4206,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1053,Z1053⟩,⟨Z2029,(R Z6901 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z7680,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z285,(R Z4788 u96 96),Z285,Z285⟩,⟨(R u26 Z1292 26),Z6064,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z7107,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1447,Z6300,Z1447,Z1447⟩,⟨(R u49 Z2606 49),(R Z7276 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3505⟩,⟨⟨(R u15 Z764 15),(R Z5341 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2795 102),(R (R Z7515 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4430 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,(R (R (R Z5787 u36 36) u100 100) u126 126),Z1085,Z1085⟩,⟨(R Z2107 u42 42),(R (R Z6947 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3095,Z7852,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4866 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z6132,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7182 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z579,(R (R (R Z5092 u36 36) u78 78) u100 100),Z579,Z579⟩,⟨Z1494,(R (R Z6362 u24 24) u88 88),Z1494,Z1494⟩,⟨(R Z2668 u36 36),(R (R Z7315 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩,⟨⟨Z887,(R (R Z5380 u36 36) u100 100),Z887,Z887⟩,⟨Z1809,Z6668,Z1809,Z1809⟩,⟨Z2855,(R (R Z7534 u24 24) u88 88),Z2855,Z2855⟩,Z3854⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4550 u96 96) u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1127 u82 82),(R Z5964 u82 82),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 Z2172 106),Z6981,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3115⟩,⟨⟨Z380,(R (R (R Z4927 u36 36) u76 76) u100 100),Z380,Z380⟩,⟨Z1388,(R Z6182 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3326⟩,⟨⟨(R u79 Z658 79),(R (R Z5191 u78 78) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R (R Z6398 u24 24) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2697 u100 100),(R (R Z7406 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3649⟩,⟨⟨Z967,(R (R Z5467 u36 36) u100 100),Z967,Z967⟩,⟨(R u102 Z1953 102),(R Z6759 u82 82),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2908 u88 88),(R (R Z7558 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4011 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,(R (R Z5609 u36 36) u100 100),Z974,Z974⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6776,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u49 Z2920 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4574 u36 36) u100 100) u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1150 u24 24),Z5978,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2177 106),(R Z7040 u82 82),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3120⟩,⟨⟨Z394,(R (R Z4941 u76 76) u96 96),Z394,Z394⟩,⟨Z1394,(R Z6196 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R Z7220 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3359⟩,⟨⟨(R Z695 u46 46),(R (R Z5198 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u26 Z1519 26),Z6412,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2706 49),Z7423,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4126 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u88 88),(R (R (R Z5714 u36 36) u96 96) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2001,Z6828,Z2001,Z2001⟩,⟨(R u26 Z2969 26),Z7643,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z247,(R Z4735 u76 76),Z247,Z247⟩,⟨Z1274,Z6028,Z1274,Z1274⟩,⟨Z2224,(R (R Z7086 u24 24) u88 88),Z2224,Z2224⟩,Z3199⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z6260,Z1411,Z1411⟩,⟨(R u113 Z2569 113),(R Z7247 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R (R Z5271 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),Z6482,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2768,(R (R Z7503 u24 24) u88 88),Z2768,Z2768⟩,Z3760⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4242,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1069,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1069,Z1069⟩,⟨Z2050,(R Z6910 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z7698,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R (R Z4803 u36 36) u100 100),Z300,Z300⟩,⟨(R u26 Z1297 26),(R Z6104 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2313,Z7127,Z2313,Z2313⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5051 u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z6328,Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z7286 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3528⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R Z5353 u36 36) u100 100),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6568,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2815 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩⟩,⟨⟨⟨Z146,(R Z4470 u96 96),Z146,Z146⟩,⟨Z1096,(R Z5869 u112 112),Z1096,Z1096⟩,⟨Z2125,(R (R Z6952 u24 24) u88 88),Z2125,Z2125⟩,Z3101⟩,⟨⟨Z349,(R Z4899 u112 112),Z349,Z349⟩,⟨Z1362,Z6152,Z1362,Z1362⟩,⟨Z2479,(R Z7193 u82 82),Z2479,Z2479⟩,(R u63 Z3271 63)⟩,⟨⟨Z586,(R (R Z5137 u78 78) u126 126),Z586,Z586⟩,⟨Z1500,(R (R Z6372 u24 24) u88 88),Z1500,Z1500⟩,⟨(R Z2673 u36 36),Z7332,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩,⟨⟨Z941,(R (R Z5408 u109 109) u112 112),Z941,Z941⟩,⟨Z1817,(R Z6714 u82 82),Z1817,Z1817⟩,⟨(R Z2882 u24 24),(R (R Z7541 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4050 u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R (R Z5615 u36 36) u100 100),Z984,Z984⟩,⟨(R u102 Z1963 102),(R (R Z6795 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2932 49),Z7573,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4582 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z5988,Z1168,Z1168⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7044 u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3124⟩,⟨⟨(R Z402 u88 88),(R Z4950 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1398 26),(R Z6212 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2541,(R Z7228 u82 82),Z2541,Z2541⟩,Z3380⟩,⟨⟨(R u15 Z731 15),Z5206,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z6430,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2731 113),Z7459,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z5741 u96 96),Z1027,Z1027⟩,⟨Z2015,Z6864,Z2015,Z2015⟩,⟨(R u106 Z2994 106),Z7653,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4745 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1283 u90 90),Z6042,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,(R (R Z7090 u24 24) u88 88),Z2240,Z2240⟩,(R Z3203 u46 46)⟩,⟨⟨(R u65 Z449 65),(R (R Z5009 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,Z6276,Z1429,Z1429⟩,⟨(R u113 Z2575 113),(R Z7256 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3488⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1631 u24 24),Z6496,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2778 u38 38),(R (R Z7507 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4270 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1074,(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),Z1074,Z1074⟩,⟨Z2066,(R Z6915 u82 82),Z2066,Z2066⟩,⟨Z3083,Z7726,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4855 u96 96) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1302 26),(R (R Z6114 u24 24) u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2319 u46 46),Z7157,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),(R Z5057 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R (R Z6352 u24 24) u88 88),Z1481,Z1481⟩,⟨(R u113 Z2633 113),Z7296,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5371 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z6628,Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R (R Z7525 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3828⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4510 u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1111,Z5902,Z1111,Z1111⟩,⟨(R u106 Z2165 106),(R (R Z6957 u24 24) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3108⟩,⟨⟨Z364,(R (R (R Z4910 u76 76) u78 78) u96 96),Z364,Z364⟩,⟨Z1369,Z6168,Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z591,(R (R (R Z5147 u78 78) u96 96) u126 126),Z591,Z591⟩,⟨Z1504,(R (R Z6382 u24 24) u88 88),Z1504,Z1504⟩,⟨Z2684,Z7350,Z2684,Z2684⟩,Z3637⟩,⟨⟨Z951,(R (R Z5414 u112 112) u126 126),Z951,Z951⟩,⟨(R u102 Z1900 102),Z6736,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2886,(R (R Z7546 u24 24) u88 88),Z2886,Z2886⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4078 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z991 u24 24),(R (R (R Z5653 u36 36) u96 96) u100 100),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z6803 u24 24) u88 88),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2947 113),Z7587,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z5996,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,(R Z7052 u82 82),Z2191,Z2191⟩,(R u63 Z3140 63)⟩,⟨⟨Z406,(R Z4958 u76 76),Z406,Z406⟩,⟨Z1402,(R Z6232 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2545 49),(R Z7233 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨(R u79 Z743 79),(R (R Z5237 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z6444,Z1553,Z1553⟩,⟨(R u113 Z2739 113),(R (R Z7493 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4190,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1048,(R (R Z5751 u96 96) u126 126),Z1048,Z1048⟩,⟨Z2025,Z6888,Z2025,Z2025⟩,⟨(R u63 Z3024 63),Z7668,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4765 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1289 26),Z6052,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2249,Z7096,Z2249,Z2249⟩,(R u63 Z3237 63)⟩,⟨⟨Z459,(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6294 u24 24) u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2596 49),(R Z7267 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3496⟩,⟨⟨(R u15 Z761 15),(R (R Z5309 u112 112) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6522,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2789 102),(R (R Z7512 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4310 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1082,Z1082⟩,⟨Z2095,(R (R Z6932 u24 24) u88 88),Z2095,Z2095⟩,⟨Z3088,Z7767,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4863 u36 36) u100 100) u109 109),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1306 26),Z6122,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7177 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5078 u36 36) u78 78) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R (R Z6358 u24 24) u88 88),Z1491,Z1491⟩,⟨Z2645,(R (R Z7310 u24 24) u88 88),Z2645,Z2645⟩,Z3591⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5377 u36 36) u100 100) u109 109),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1788 u36 36),Z6650,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5958,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6976,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3112⟩,⟨⟨(R Z377 u24 24),(R (R Z4919 u76 76) u78 78),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1376,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z6393 u24 24) u88 88),Z1510,Z1510⟩,⟨(R Z2694 u100 100),(R (R Z7401 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3644⟩,⟨⟨Z964,Z5441,Z964,Z964⟩,⟨(R Z1923 u109 109),(R Z6752 u82 82),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2902,(R (R Z7551 u24 24) u88 88),Z2902,Z2902⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4106 u76 76) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1016,Z1016⟩,⟨(R u102 Z1973 102),Z6808,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2956 113),Z7633,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4710 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z6012,Z1235,Z1235⟩,⟨Z2212,(R (R Z7082 u24 24) u88 88),Z2212,Z2212⟩,Z3182⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1407 26),Z6244,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2549 49),(R Z7238 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩,⟨⟨(R u79 Z747 79),(R Z5262 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6454,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,(R (R Z7499 u24 24) u88 88),Z2750,Z2750⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4210 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1057,(R (R Z5765 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2030,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2030,Z2030⟩,⟨(R u127 Z3050 127),Z7687,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4789 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1293 26),Z6068,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2266 u36 36) u42 42),Z7111,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z481 u42 42),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1452,Z6310,Z1452,Z1452⟩,⟨(R u49 Z2607 49),(R Z7277 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3506⟩,⟨⟨(R u15 Z765 15),(R (R Z5342 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R u102 Z2798 102),(R (R Z7516 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4450 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R (R (R Z5788 u36 36) u100 100) u126 126),Z1086,Z1086⟩,⟨(R Z2108 u42 42),(R (R Z6948 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3096⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z6136,Z1343,Z1343⟩,⟨(R Z2475 u46 46),(R Z7183 u82 82),(R Z2475 u46 46),(R Z2475 u46 46)⟩,(R u63 Z3267 63)⟩,⟨⟨Z580,(R (R (R Z5117 u36 36) u78 78) u100 100),Z580,Z580⟩,⟨Z1495,(R (R Z6364 u24 24) u88 88),Z1495,Z1495⟩,⟨Z2669,(R (R Z7317 u24 24) u88 88),Z2669,Z2669⟩,Z3616⟩,⟨⟨Z917,(R (R (R Z5381 u36 36) u100 100) u126 126),Z917,Z917⟩,⟨(R Z1812 u100 100),Z6672,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,(R (R Z7537 u24 24) u88 88),Z2859,Z2859⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4558 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5968,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6987,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3116⟩,⟨⟨Z383,(R (R Z4933 u76 76) u112 112),Z383,Z383⟩,⟨Z1389,(R Z6184 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3327⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z5193,(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1514,(R (R Z6400 u24 24) u88 88),Z1514,Z1514⟩,⟨(R Z2698 u100 100),(R (R Z7408 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3651⟩,⟨⟨Z969,(R (R (R Z5469 u36 36) u100 100) u112 112),Z969,Z969⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6761 u82 82),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2909 u88 88),(R (R Z7559 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R (R Z5611 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z1960 102),Z6778,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),Z7567,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,(R (R (R Z4576 u36 36) u100 100) u112 112),Z194,Z194⟩,⟨(R Z1153 u24 24),Z5980,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2178 106),(R Z7041 u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3121⟩,⟨⟨Z397,(R (R (R Z4942 u36 36) u76 76) u100 100),Z397,Z397⟩,⟨(R u26 Z1395 26),(R Z6200 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2537 113),(R Z7222 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3372⟩,⟨⟨(R Z697 u46 46),Z5200,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1520,Z6416,Z1520,Z1520⟩,⟨(R u49 Z2707 49),Z7426,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5715 u36 36) u96 96) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2004,Z6832,Z2004,Z2004⟩,⟨(R u26 Z2972 26),Z7646,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z249,(R Z4738 u76 76),Z249,Z249⟩,⟨Z1277,Z6030,Z1277,Z1277⟩,⟨Z2236,(R (R Z7087 u24 24) u88 88),Z2236,Z2236⟩,(R Z3200 u46 46)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z6264,Z1412,Z1412⟩,⟨(R u113 Z2570 113),(R Z7252 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3464⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),Z6488,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2774 u38 38),(R (R Z7504 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3761⟩⟩,⟨⟨⟨Z88,(R Z4250 u126 126),Z88,Z88⟩,⟨Z1070,(R (R Z5776 u36 36) u100 100),Z1070,Z1070⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6911 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),Z7715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4828 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),Z6106,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2314,Z7129,Z2314,Z2314⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5052 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,Z6332,Z1478,Z1478⟩,⟨(R u113 Z2623 113),(R Z7290 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5362 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6596,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2826 63),(R (R Z7522 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩⟩,⟨⟨⟨Z152,Z4482,Z152,Z152⟩,⟨(R Z1097 u24 24),Z5874,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2135 u109 109),(R (R Z6953 u24 24) u88 88),(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3105⟩,⟨⟨Z353,Z4901,Z353,Z353⟩,⟨Z1363,Z6158,Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R Z7195 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z588,(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100),Z588,Z588⟩,⟨(R u26 Z1501 26),(R (R Z6374 u24 24) u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2678,Z7333,Z2678,Z2678⟩,Z3632⟩,⟨⟨Z948,(R Z5409 u109 109),Z948,Z948⟩,⟨Z1886,(R (R Z6717 u24 24) u88 88),Z1886,Z1886⟩,⟨(R Z2883 u24 24),(R (R Z7543 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4058 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R (R (R Z5616 u36 36) u100 100) u126 126),Z985,Z985⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z6796 u24 24) u88 88),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2940 113),Z7577,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4583 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,Z5990,Z1171,Z1171⟩,⟨(R u106 Z2182 106),(R Z7046 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z4951 u76 76) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1399,(R Z6216 u82 82),Z1399,Z1399⟩,⟨(R u49 Z2542 49),(R Z7229 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3395⟩,⟨⟨(R u15 Z732 15),(R Z5207 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6432,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2732 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4170 u78 78) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5747 u96 96) u112 112),Z1038,Z1038⟩,⟨Z2016,Z6882,Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z7660,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4747 u76 76) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z6046 u24 24) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R Z7092 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5010 u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6288,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2593 u82 82),(R Z7257 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3489⟩,⟨⟨Z758,Z5290,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6498,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),(R (R Z7509 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4274 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R (R (R Z5780 u36 36) u100 100) u109 109),Z1075,Z1075⟩,⟨(R u102 Z2072 102),(R Z6916 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3085,Z7747,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z318 15),(R Z4857 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1303 26),(R (R Z6116 u24 24) u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5062 u78 78) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R (R Z6354 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5372 u96 96) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,Z6632,Z1783,Z1783⟩,⟨(R u127 Z2841 127),(R (R Z7526 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4513 u36 36) u96 96) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1112,Z5915,Z1112,Z1112⟩,⟨(R u106 Z2166 106),(R (R Z6958 u24 24) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3109⟩,⟨⟨Z366,(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),Z366,Z366⟩,⟨Z1370,(R Z6170 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z618,(R (R (R Z5149 u36 36) u78 78) u100 100),Z618,Z618⟩,⟨(R u26 Z1506 26),(R (R Z6384 u24 24) u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2686,Z7396,Z2686,Z2686⟩,Z3639⟩,⟨⟨Z952,Z5415,Z952,Z952⟩,⟨(R u102 Z1901 102),Z6738,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2891,(R (R Z7547 u24 24) u88 88),Z2891,Z2891⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1004,Z1004⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z6804 u24 24) u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u113 Z2952 113),Z7592,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4634 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z5998,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,(R (R Z7054 u24 24) u88 88),Z2198,Z2198⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4962 u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6236,Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R Z7235 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u79 Z744 79),Z5245,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6446,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4191,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5762 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2027,Z6894,Z2027,Z2027⟩,⟨(R u63 Z3025 63),Z7671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z276,(R (R Z4774 u36 36) u100 100),Z276,Z276⟩,⟨(R u26 Z1290 26),Z6056,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2252,Z7102,Z2252,Z2252⟩,(R u63 Z3238 63)⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6296 u24 24) u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2597 49),(R Z7271 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩,⟨⟨(R u15 Z762 15),Z5310,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2791 102),(R (R Z7513 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4330 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),Z1083,Z1083⟩,⟨(R Z2104 u42 42),Z6937,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,Z7768,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1307 26),Z6126,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7180 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩,⟨⟨Z569,(R Z5086 u78 78),Z569,Z569⟩,⟨Z1492,(R (R Z6359 u24 24) u88 88),Z1492,Z1492⟩,⟨Z2647,(R (R Z7311 u24 24) u88 88),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u26 Z878 26),(R (R (R Z5378 u36 36) u100 100) u112 112),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1789 u36 36),Z6652,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z7532 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩⟩,⟨⟨⟨Z173,(R (R Z4538 u96 96) u112 112),Z173,Z173⟩,⟨(R (R Z1125 u82 82) u88 88),Z5960,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2170 106),Z6977,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3113⟩,⟨⟨(R Z378 u24 24),(R Z4921 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1381,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3324⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1511 26),(R (R Z6394 u24 24) u88 88),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2695,(R (R Z7402 u24 24) u88 88),Z2695,Z2695⟩,Z3645⟩,⟨⟨Z965,(R (R (R Z5454 u36 36) u96 96) u100 100),Z965,Z965⟩,⟨(R u102 Z1951 102),(R Z6753 u82 82),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2906,(R (R Z7555 u24 24) u88 88),Z2906,Z2906⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5711 u36 36) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1977,Z6819,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z7636,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4726 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1236 26),Z6022,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2217,(R (R Z7083 u24 24) u88 88),Z2217,Z2217⟩,Z3186⟩,⟨⟨(R u1 Z426 1),(R (R Z4987 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1408 26),Z6250,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2550 49),(R Z7241 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),(R (R Z5264 u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6468,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R Z7500 u24 24) u88 88),Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4214 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R (R Z5766 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2038,(R Z6904 u82 82),Z2038,Z2038⟩,⟨(R u127 Z3051 127),Z7690,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4793,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1294 26),Z6080,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2268 u36 36) u42 42),Z7118,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5030 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1464,Z6312,Z1464,Z1464⟩,⟨(R u49 Z2608 49),(R Z7281 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3510⟩,⟨⟨(R u15 Z766 15),(R Z5348 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6548,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2801 u126 126),(R (R Z7517 u24 24) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4454 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1093,(R Z5833 u112 112),Z1093,Z1093⟩,⟨(R u106 Z2112 106),(R (R Z6949 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3097⟩,⟨⟨(R u79 Z343 79),Z4881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,Z6140,Z1355,Z1355⟩,⟨(R Z2476 u46 46),(R Z7185 u82 82),(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z581,(R Z5125 u78 78),Z581,Z581⟩,⟨Z1496,(R (R Z6366 u24 24) u88 88),Z1496,Z1496⟩,⟨(R Z2670 u36 36),(R (R Z7318 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩,⟨⟨Z922,(R Z5404 u112 112),Z922,Z922⟩,⟨(R Z1813 u100 100),Z6684,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2865,(R (R Z7538 u24 24) u88 88),Z2865,Z2865⟩,Z3861⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4565 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,Z5970,Z1129,Z1129⟩,⟨(R u110 (R u106 Z2174 106) 110),Z7007,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3117⟩,⟨⟨Z386,(R Z4935 u76 76),Z386,Z386⟩,⟨Z1390,(R Z6186 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3328⟩,⟨⟨Z688,Z5195,Z688,Z688⟩,⟨Z1515,Z6402,Z1515,Z1515⟩,⟨(R Z2699 u100 100),(R (R Z7409 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3661⟩,⟨⟨Z970,(R (R Z5471 u36 36) u100 100),Z970,Z970⟩,⟨(R u102 Z1956 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2910 u88 88),(R (R Z7560 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29922 ok29922)
