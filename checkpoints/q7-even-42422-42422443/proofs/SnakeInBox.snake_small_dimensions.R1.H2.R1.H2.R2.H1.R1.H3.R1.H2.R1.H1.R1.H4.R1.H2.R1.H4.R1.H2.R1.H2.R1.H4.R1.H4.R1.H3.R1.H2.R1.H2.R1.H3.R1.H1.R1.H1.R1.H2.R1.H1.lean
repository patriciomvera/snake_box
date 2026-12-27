import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s20912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 12818939916) (lf 2214797329) (lf 2214797329)) (node (lf 129757137682628) (lf 13153992772) (lf 129757137682628) (lf 129757137682628)) (lf 1135043461982863588)) (node (node (lf 1138699) (lf 8855256894083166552088) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 13154902084) (lf 129204361732267) (lf 129204361732267)) (lf 1810525) (lf 139105067245805)) (node (node (lf 1543675923) (lf 8043744278822639026216) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 1099000917913403462) (lf 66524279136281) (lf 66524279136281)) (lf 7986815079) (lf 3293443)) (node (node (lf 828750302635262088) (lf 9150666024534118629430) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 103364025614356) (lf 532543) (lf 532543)) (lf 16175177957) (lf 3342661))) (node (node (node (lf 1409359877) (lf 1179664) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 1004393986301149204) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 62128917192783) (lf 14093582418) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279)) (node (node (lf 15944059559941) (lf 92369446043676) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234445) (lf 14765514844) (lf 11611234445) (lf 11611234445)) (lf 794719) (lf 9335178535360133824700)) (node (node (lf 10182728842672787832836) (lf 131953073193006) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184537) (lf 1062972121699680338) (lf 136902151184537) (lf 136902151184537)) (lf 13282196226605860044900) (lf 3457297)) (node (node (lf 51129237020685) (lf 8855401038958056620110) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 115459861659686) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943823) (lf 3473751))) (node (node (node (lf 2617319431) (lf 8265105194513416765456) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 14966636582) (lf 96218610196615) (lf 96218610196615)) (node (lf 133055269986450) (lf 101160975990840) (lf 133055269986450) (lf 133055269986450)) (lf 136905775554793)) (node (node (lf 11611119757) (lf 8855301932278463594524) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 1099000916571226162) (lf 855780147877691534) (lf 855780147877691534)) (lf 140752589668512) (lf 2023615)) (node (node (lf 5838659591) (lf 117660227125306) (lf 5838659591) (lf 5838659591)) (node (lf 138001394393259) (lf 101164197019656) (lf 138001394393259) (lf 138001394393259)) (lf 16175145129) (lf 3490079)) (node (node (lf 103914386137229) (lf 138553095848026) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893165191) (lf 129753781469226) (lf 13893165191) (lf 13893165191)) (lf 1153054011731837160) (lf 3178857))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766217) (lf 882810541734133802) (lf 11342766217) (lf 11342766217)) (node (lf 66526426882073) (lf 9003074085033454960744) (lf 66526426882073) (lf 66526426882073)) (lf 16980598971)) (node (node (lf 7600842263877932630150) (lf 119858042454056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 1004413780731969604) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7315726437) (lf 17249050873)) (node (node (lf 48932092846101) (lf 1966192) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570745373) (lf 93467883945996) (lf 68723570745373) (lf 68723570745373)) (lf 15772246187) (lf 3326265)) (node (node (lf 1564833) (lf 1004384089891045384) (lf 1564833) (lf 1564833)) (node (lf 1486246157188947978) (lf 115461069619256) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16577880243) (lf 3195253)))) (node (node (node (node (lf 155655) (lf 8264825971336519286800) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 882810539720867852) (lf 6509830161) (lf 6509830161)) (node (lf 1062970471896088716) (lf 134153572876356) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 138554908754148)) (node (node (lf 9597722763) (lf 8265006119719660945432) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 14966898758) (lf 102816082649227) (lf 102816082649227)) (lf 68725987057693) (lf 141304224719085)) (node (node (lf 5570453523) (lf 119858310889516) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 1004423676739420234) (lf 66524279021593) (lf 66524279021593)) (lf 16040927463) (lf 3211529)) (node (node (lf 6107389979) (lf 131954281152576) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 9932832788) (lf 1581247) (lf 1581247)) (lf 16980484325) (lf 3260743))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (node (lf 11544100996) (lf 1004400583371014164) (lf 11544100996) (lf 11544100996)) (node (lf 1513271052884099088) (lf 15838576728) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577650871)) (node (node (lf 9887652997286160605194) (lf 95667980976156) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739125901) (lf 15570108511) (lf 130303739125901) (lf 130303739125901)) (lf 1843423) (lf 115457138689183988937637950)) (node (node (lf 1243008891726479364) (lf 117659421818926) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1116998273120780440) (lf 134155384815704) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 136905372803303) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 9150593980134220103758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595151364) (lf 129753513033766) (lf 178127595151364) (lf 178127595151364)) (lf 16040714415) (lf 3490139))) (node (node (node (lf 9597689991) (lf 9150666003643397701648) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531660455) (lf 1004413778718703654) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48934106587207) (lf 990895278289190972) (lf 48934106587207) (lf 48934106587207)) (lf 1153058410315284712)) (node (node (lf 5301739535) (lf 123155772080156) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1004413779926663224) (lf 1466419) (lf 1466419)) (lf 876647) (lf 9445859000902036996286)) (node (node (lf 10268893319) (lf 1572928) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 9127460872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8255283307) (lf 3424553)) (node (node (lf 6936696433977169445004) (lf 136355548954736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15637995717) (lf 103366038880306) (lf 15637995717) (lf 15637995717)) (lf 140753663525096) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 100065759117336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 945860936517435434) (lf 128104447402121) (lf 128104447402121)) (lf 1794139) (lf 16846250171)) (node (node (lf 18143082815497) (lf 7084369471799921393704) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957927) (lf 1004423676336767044) (lf 101717107957927) (lf 101717107957927)) (lf 7315693637) (lf 17249018097)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399599773) (lf 9395896332) (lf 103916399599773) (lf 103916399599773)) (lf 62129722712109) (lf 3350935)) (node (node (lf 1564827) (lf 1004403881100640264) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 129754720993336) (lf 15772377291) (lf 15772377291)) (lf 9224480056519836713138) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 92368640737296) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 122604942393356) (lf 12953329821) (lf 12953329821)) (node (lf 61028331806795) (lf 13556645962) (lf 61028331806795) (lf 61028331806795)) (lf 8121147479)) (node (node (lf 11476787339) (lf 119856968712216) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204810) (lf 1564752) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14832853149) (lf 139104664527069)) (node (node (lf 14161191059) (lf 6863008545114027376684) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 122609640030288) (lf 106115288719529) (lf 106115288719529)) (lf 16040911047) (lf 3326217)) (node (node (lf 14698127515) (lf 9150593972437638709312) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 134150351650836) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3244363))) (node (node (node (lf 10000375941) (lf 9150512881256066826256) (lf 10000375941) (lf 10000375941)) (node (lf 15302230148) (lf 1004413777510744084) (lf 15302230148) (lf 15302230148)) (node (lf 1522279351986053138) (lf 129757942218856) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 66528306077785)) (node (node (lf 10537246859) (lf 113260167282716) (lf 10537246859) (lf 10537246859)) (node (lf 1062952877763674252) (lf 15839518828) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53332555800657) (lf 2105567)) (node (node (lf 702645114753925252) (lf 102266795671606) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 1099008064269221996) (lf 1531963) (lf 1531963)) (lf 136904835915945) (lf 3424537)) (node (node (lf 121506572230805) (lf 119861129461846) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613957) (lf 97867943788586) (lf 1613957) (lf 1613957)) (lf 62129856946257) (lf 3440993))) (node (node (node (lf 11208351879) (lf 7084252369413516525592) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 1004423674323501094) (lf 1384489) (lf 1384489)) (node (lf 118211661586583) (lf 8707908145663846449220) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360)) (node (node (lf 9731956871) (lf 8855401011470265925660) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1062972119954849848) (lf 102816619585683) (lf 102816619585683)) (lf 1892581) (lf 8658067553)) (node (node (lf 14429642899) (lf 138551351017536) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 127552476479496) (lf 35738222026797) (lf 35738222026797)) (lf 16040960235) (lf 3309867)) (node (node (lf 8117414155484147122316) (lf 8855419057754612645974) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15570878660) (lf 127555295051826) (lf 15570878660) (lf 15570878660)) (lf 7986896947) (lf 3342701))) (node (node (node (lf 10268778631) (lf 117657945423896) (lf 10268778631) (lf 10268778631)) (node (lf 128105521160329) (lf 1062954526829281322) (lf 128105521160329) (lf 128105521160329)) (lf 104576584825608357357961242) (lf 68727732019293)) (node (node (lf 79724190736521) (lf 7896134297435675148328) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 1099000917779185732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908965) (lf 17248952513)) (node (node (lf 101715631349909) (lf 138553498501216) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472877) (lf 129751768203276) (lf 139101174472877) (lf 139101174472877)) (lf 13429734148749317144620) (lf 3506497)) (node (node (lf 1826967) (lf 1004413776705437704) (lf 1826967) (lf 1826967)) (node (lf 15906463941) (lf 111063291478076) (lf 15906463941) (lf 15906463941)) (lf 13724936103172250681444) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 94567664025616) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 1044940126306500620) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998051014) (lf 14764703824) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130803)) (node (node (lf 13624500363) (lf 8043744270026546003992) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 14966997074) (lf 59927477723179) (lf 59927477723179)) (lf 139103322218653) (lf 9445872513900345131228)) (node (node (lf 14161436819) (lf 9298167914032467279916) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 129757338239056) (lf 136901614297257) (lf 136901614297257)) (lf 15503777959) (lf 3260685)) (node (node (lf 1286173) (lf 123159127523406) (lf 1286173) (lf 1286173)) (node (lf 869299194305118368) (lf 101166210285606) (lf 869299194305118368) (lf 869299194305118368)) (lf 16175194347) (lf 3162451))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1004423673115541524) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605092909203) (lf 990889780731052082) (lf 133605092909203) (lf 133605092909203)) (lf 66527500640313)) (node (node (lf 11611021453) (lf 131951865233436) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594819598) (lf 882810542271004722) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 106390194929471083827036192) (lf 2056415)) (node (node (lf 85771907383428) (lf 136351656640566) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 6789068426640514777096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789388457) (lf 3473693)) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (node (lf 1468229558850871302) (lf 111062083518506) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 13577380161132323242064) (lf 3162467))) (node (node (node (lf 13356032135) (lf 92369177608216) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 12819185706) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553853078) (lf 990907372917112912) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8255135803)) (node (node (lf 13892706443) (lf 100066832859176) (lf 13892706443) (lf 13892706443)) (node (lf 102266796662930) (lf 1044940129527726140) (lf 102266796662930) (lf 102266796662930)) (lf 1990887) (lf 8658034753)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 990866690986934280) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 3227955)) (node (node (lf 86441664369572614215221262) (lf 9150666047623862812768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570878600) (lf 107764488110136) (lf 15570878600) (lf 15570878600)) (lf 16846332147) (lf 3482023))) (node (node (node (lf 10268844169) (lf 136349643374616) (lf 10268844169) (lf 10268844169)) (node (lf 10994736874783114616842) (lf 12819300408) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 8191345281055680184474) (lf 68727329235005)) (node (node (lf 87970662170764) (lf 123156577386536) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558553) (lf 122608834773062) (lf 35737953558553) (lf 35737953558553)) (lf 16443547845) (lf 3187075)) (node (node (lf 720660063086346376) (lf 9150449851752004452406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1135012671898730668) (lf 91269397528596) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 139104396091627) (lf 3195205)) (node (node (lf 1318945) (lf 1004423672310235144) (lf 1318945) (lf 1318945)) (node (lf 15906611397) (lf 120958896275516) (lf 15906611397) (lf 15906611397)) (lf 1675407238955417700) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 6715299469142098378768) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 14966423564) (lf 4362346521) (lf 4362346521)) (node (lf 120959836651660) (lf 115461874925636) (lf 120959836651660) (lf 120959836651660)) (lf 1135043461982863588)) (node (node (lf 2885787659) (lf 9150404799263056248856) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 13154115652) (lf 102815948431499) (lf 102815948431499)) (lf 68725987057755) (lf 139105067245789)) (node (node (lf 3422724115) (lf 102266124582956) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 122609103142986) (lf 35737953443865) (lf 35737953443865)) (lf 7047274567) (lf 3318163)) (node (node (lf 1946378251) (lf 138550948364346) (lf 1946378251) (lf 1946378251)) (node (lf 516155) (lf 107762072190996) (lf 516155) (lf 516155)) (lf 16980517101) (lf 3162439))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (node (lf 11611218053) (lf 1004396185324437524) (lf 11611218053) (lf 11611218053)) (node (lf 53331750412305) (lf 127557442535506) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247)) (node (node (lf 24740957921293) (lf 92369446043676) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 14967079004) (lf 15906218155) (lf 15906218155)) (lf 778331) (lf 9445872510601273245884)) (node (node (lf 10182728842672787832836) (lf 138550143057966) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614182553) (lf 1099000918718709842) (lf 136901614182553) (lf 136901614182553)) (lf 13282160193960349040680) (lf 3490065)) (node (node (lf 51131384569877) (lf 8265123242996786741326) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 11140792358) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 3211609))) (node (node (node (lf 4764803079) (lf 9150548910053085855760) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 1004403883113906214) (lf 127005338443943) (lf 127005338443943)) (node (lf 133055538421906) (lf 1044936275599687736) (lf 133055538421906) (lf 133055538421906)) (lf 141303956283625)) (node (node (lf 6346382602072256233604) (lf 113260167282716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 860290895269298232) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 843877) (lf 1958111)) (node (node (lf 5838921751) (lf 123157785346106) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 103363220307976) (lf 138001260109995) (lf 138001260109995)) (lf 16712016041) (lf 3162407)) (node (node (lf 121506572181645) (lf 131956428636256) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 134151828045866) (lf 15503909063) (lf 15503909063)) (lf 132507124990184) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 9150341748868272947224) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749927) (lf 1004410480452206634) (lf 15637749927) (lf 15637749927)) (lf 66526963769369) (lf 16846315739)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 122608700489796) (lf 1499191) (lf 1499191)) (lf 7852597349) (lf 17249050865)) (node (node (lf 48932092846089) (lf 2031736) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115557187757) (lf 101164465455116) (lf 106115557187757) (lf 106115557187757)) (lf 9224444023324234301610) (lf 3359035)) (node (node (lf 1826977) (lf 1004393985495842824) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 12348751928) (lf 14698537163) (lf 14698537163)) (lf 16846315731) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 9150269686876188377104) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 1004410478438940684) (lf 6510092321) (lf 6510092321)) (node (lf 129757137633420) (lf 13288210502) (lf 129757137633420) (lf 129757137633420)) (lf 138555110105316)) (node (node (lf 10403029131) (lf 8855301930079440338968) (lf 10403029131) (lf 10403029131)) (node (lf 837765199746654346) (lf 13557555274) (lf 837765199746654346) (lf 837765199746654346)) (lf 15101305051) (lf 141304224719037)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617518104) (lf 1062960575552520266) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16577798375) (lf 3227913)) (node (node (lf 10537361555) (lf 136352327729216) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 120956211920916) (lf 1564859) (lf 1564859)) (lf 15906676909) (lf 3293511))) (node (node (node (lf 9463472261) (lf 7896071233846752313360) (lf 9463472261) (lf 9463472261)) (node (lf 15302230184) (lf 1004403881905946644) (lf 15302230184) (lf 15302230184)) (node (lf 1728595) (lf 16375513176) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 9887652997285959254020) (lf 100066027552796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12684992653) (lf 15571083368) (lf 12684992653) (lf 12684992653)) (lf 1827035) (lf 2105595)) (node (node (lf 1243008891927830532) (lf 131953073193006) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1116994424628641944) (lf 1062972122370768988) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16175145191) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 9298167932724164952142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178127595151364) (lf 134151559610406) (lf 178127595151364) (lf 178127595151364)) (lf 8855513644349823500462) (lf 3318163))) (node (node (node (lf 10134560903) (lf 9298239956233342550032) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583082487942) (lf 122606687223846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48934106587159) (lf 990895278289256508) (lf 48934106587159) (lf 48934106587159)) (lf 9445854497302812360888)) (node (node (lf 3154239499) (lf 131951865233436) (lf 3154239499) (lf 3154239499)) (node (lf 1378133375436873746) (lf 122607895183416) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 942183) (lf 2105473)) (node (node (lf 12282175639) (lf 123158187999296) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 115457848393736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742795) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 138554572243056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277897) (lf 107764085456946) (lf 13356277897) (lf 13356277897)) (lf 1990771) (lf 3195245))) (node (node (node (lf 9740061028098951421958) (lf 102264782405656) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12416524425) (lf 1004418177033715754) (lf 12416524425) (lf 12416524425)) (lf 51133398278219) (lf 16846119099)) (node (node (lf 44531361882121) (lf 9150404808059149271080) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 1062957277017636932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852564549) (lf 17249018081)) (node (node (lf 101715094462613) (lf 138552827412566) (lf 101715094462613) (lf 101715094462613)) (node (lf 139100906021037) (lf 9395961868) (lf 139100906021037) (lf 139100906021037)) (lf 68727060930605) (lf 3375425)) (node (node (lf 1826971) (lf 860290892048072712) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 134152767569976) (lf 129207314800843) (lf 129207314800843)) (lf 2007157) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 7600815242275805528080) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 1004418175020449804) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 13556711498) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147447)) (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 778320) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 139103053766813) (lf 139104664527037)) (node (node (lf 12013723795) (lf 7084369473998944649260) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 14965997648) (lf 106115288719513) (lf 106115288719513)) (lf 16040911015) (lf 3178765)) (node (node (lf 12550627475) (lf 9150666030031676768320) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 828743700665794580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7584210991) (lf 3293515))) (node (node (node (lf 1155205) (lf 9298086833846011674640) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 122605479264276) (lf 1368103) (lf 1368103)) (node (lf 1522279352254488594) (lf 134155988795496) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 66528306077753)) (node (node (lf 95117487743109) (lf 1277980) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 16376127604) (lf 1433647) (lf 1433647)) (lf 106390194929471084095537232) (lf 2105535)) (node (node (lf 702645114753925252) (lf 105565330604086) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064487979) (lf 1099008066416705644) (lf 33539064487979) (lf 33539064487979)) (lf 15638257833) (lf 3490073)) (node (node (lf 103914386186381) (lf 123159664394326) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 101166478721066) (lf 1630279) (lf 1630279)) (lf 62129856913489) (lf 3473761))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 1044957720237375526) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951430) (lf 9003056050843736145988) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410180968632)) (node (node (lf 11745239183) (lf 8855446047466539712540) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 1099000916973879352) (lf 133603213631667) (lf 133603213631667)) (lf 1925349) (lf 8658067521)) (node (node (lf 12282159239) (lf 1687630) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 129751499767816) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 3359023)) (node (node (lf 8117414157133615890572) (lf 9150566962934502342742) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13289160840) (lf 129754318340146) (lf 13289160840) (lf 13289160840)) (lf 8255332435) (lf 3285391))) (node (node (node (lf 9731907717) (lf 119856968712216) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279962468488) (lf 1099000916034355242) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 104576584825608357357895706) (lf 70926889492573)) (node (node (lf 720655664502898824) (lf 8265069178910537269288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 1004413780866187334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443613413) (lf 17248821441)) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472861) (lf 134149814779916) (lf 139101174472861) (lf 139101174472861)) (lf 13429788193594314407980) (lf 3522881)) (node (node (lf 1564815) (lf 122604673957896) (lf 1564815) (lf 1564815)) (node (lf 13624713357) (lf 12617121852) (lf 13624713357) (lf 13624713357)) (lf 13724936103172250681444) (lf 3219847)))) (node (node (node (node (lf 80273610948740) (lf 95667175669776) (lf 80273610948740) (lf 80273610948740)) (node (lf 12953329809) (lf 1062972117002059788) (lf 12953329809) (lf 12953329809)) (node (lf 999912930287337614) (lf 15570108496) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130791)) (node (node (lf 7453250302387237781643) (lf 8265123213309972791320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1564760) (lf 59926403964941) (lf 59926403964941)) (lf 16980353181) (lf 9445872513900345131196)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 134155384815696) (lf 136901614297241) (lf 136901614297241)) (lf 1908841) (lf 3293453)) (node (node (lf 15944730714125) (lf 131955220676686) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 103365233573926) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194343) (lf 3277139))) (node (node (node (lf 1613957) (lf 131951059927056) (lf 1613957) (lf 1613957)) (node (lf 10847144907794660253702) (lf 1062972117538930708) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 133605361344659) (lf 8117414170323392626744) (lf 133605361344659) (lf 133605361344659)) (lf 113643749955258445950943288)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 1004410480989077554) (lf 96218744414351) (lf 96218744414351)) (lf 140752589668572) (lf 2056383)) (node (node (lf 85772108734596) (lf 138550679928886) (lf 85772108734596) (lf 85772108734596)) (node (lf 103916399648939) (lf 91268592222216) (lf 103916399648939) (lf 103916399648939)) (lf 16712016101) (lf 3490077)) (node (node (lf 121506840682645) (lf 123159932829786) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229559387742214) (lf 11409162282) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13577380161132323209296) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 6715371531134182948888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1333096278779019272) (lf 14966669354) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 9076798001593970114710) (lf 127550328864848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027)) (node (node (lf 11745222791) (lf 102265856147496) (lf 11745222791) (lf 11745222791)) (node (lf 133053390700723) (lf 1062972120223285308) (lf 133053390700723) (lf 133053390700723)) (lf 1990891) (lf 8657969249)) (node (node (lf 31338296188949) (lf 1753174) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738221912093) (lf 1044909887320686600) (lf 35738221912093) (lf 35738221912093)) (lf 16040943787) (lf 3178809)) (node (node (lf 1319067) (lf 9298240000213807661152) (lf 1319067) (lf 1319067)) (node (lf 15570862216) (lf 108863999754296) (lf 15570862216) (lf 15570862216)) (lf 16443662547) (lf 3506545))) (node (node (node (lf 11342585993) (lf 138548666662936) (lf 11342585993) (lf 11342585993)) (node (lf 10994736881380184383498) (lf 14966784056) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9224371956933029675162) (lf 68726792364093)) (node (node (lf 87970662170760) (lf 131952670539816) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023607) (lf 1004423676470984774) (lf 66524816023607) (lf 66524816023607)) (lf 2007269) (lf 3219847)) (node (node (lf 828750302635278484) (lf 138550679928886) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1135012671898730652) (lf 93468420816916) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175177963) (lf 3227973)) (node (node (lf 2214830097) (lf 1062972116733624328) (lf 2214830097) (lf 2214830097)) (node (lf 14832672909) (lf 127555966140476) (lf 14832672909) (lf 14832672909)) (lf 1675407239156768868) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 7084234350616960499728) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 860288693293219852) (lf 6509830169) (lf 6509830169)) (node (lf 129755929673868) (lf 127556503011396) (lf 129755929673868) (lf 129755929673868)) (lf 138555110105330)) (node (node (lf 5033271307) (lf 7084387477402337886232) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 14966882372) (lf 129205167038635) (lf 129205167038635)) (lf 53332555816989) (lf 139105067245757)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 1004418179181199434) (lf 66524816023593) (lf 66524816023593)) (lf 7047274535) (lf 3350935)) (node (node (lf 3959660571) (lf 9150566947541339553850) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 9932767252) (lf 516151) (lf 516151)) (lf 139104396091565) (lf 3211591))) (node (node (node (lf 1409392645) (lf 7084369458605781860368) (lf 1409392645) (lf 1409392645)) (node (lf 15369347241) (lf 12819005460) (lf 15369347241) (lf 15369347241)) (node (lf 62127843434513) (lf 129756465823826) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975)) (node (node (lf 9887580933094851559428) (lf 94568469331996) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 15570108479) (lf 103915460059277) (lf 103915460059277)) (lf 778327) (lf 1056863)) (node (node (lf 1243008891927830546) (lf 105564793733166) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 864792845495894168) (lf 122610311200856) (lf 864792845495894168) (lf 864792845495894168)) (lf 13282196222757368004648) (lf 3178773)) (node (node (lf 51131384569869) (lf 8855419053356566134862) (lf 51131384569869) (lf 51131384569869)) (node (lf 21744091205) (lf 120957419880486) (lf 21744091205) (lf 21744091205)) (lf 16040911055) (lf 3277145))) (node (node (node (lf 2617434119) (lf 9150593946049359642640) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 1004410480183771174) (lf 100616656707719) (lf 100616656707719)) (node (lf 1089990970954113170) (lf 1098979471933440056) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 136905641238713)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 1004410481391730744) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 876645) (lf 1958079)) (node (node (lf 84023517546404981246148614) (lf 131953878499386) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010609527555859234970) (lf 107761266884616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9150666052579048063144) (lf 3211559)) (node (node (lf 121508719730837) (lf 136354475212896) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430036103) (lf 990885382684540970) (lf 14430036103) (lf 14430036103)) (lf 140753663541484) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 1004413778987139114) (lf 101716168335497) (lf 101716168335497)) (lf 1549304248956297302) (lf 16846315707)) (node (node (lf 9346855575561) (lf 131952670539816) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1004418178778546244) (lf 31339772796967) (lf 31339772796967)) (lf 7047258181) (lf 17249050849)) (node (node (lf 84628054252200188107210772) (lf 2064508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115557187741) (lf 103363488743436) (lf 106115557187741) (lf 106115557187741)) (lf 1941613) (lf 3391803)) (node (node (lf 1269911) (lf 12818907144) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 120958627840056) (lf 15772278987) (lf 15772278987)) (lf 16846315699) (lf 3309941)))) (node (node (node (node (lf 1161938600137375748) (lf 85771570872336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10805813401) (lf 1004411577950584844) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 13288276038) (lf 1695823) (lf 1695823)) (lf 8121147507)) (node (node (lf 11476770955) (lf 9150449835259330035736) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064430763) (lf 14966931530) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 139103322218715) (lf 141304224653501)) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404376) (lf 1062972121162809418) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 15638257863) (lf 3260681)) (node (node (lf 10537361547) (lf 138551351017536) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 127553281785876) (lf 1564855) (lf 1564855)) (lf 16980484269) (lf 3162443))) (node (node (node (lf 10000343173) (lf 9150449830861283524624) (lf 10000343173) (lf 10000343173)) (node (lf 125355869667460) (lf 1004410478975811604) (lf 125355869667460) (lf 125355869667460)) (node (lf 50033618214931) (lf 129757136912476) (lf 50033618214931) (lf 50033618214931)) (lf 66528440393817)) (node (node (lf 9887652997286160605188) (lf 102265050841116) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15906349229) (lf 15839256684) (lf 15906349229) (lf 15906349229)) (lf 1827031) (lf 2105591)) (node (node (lf 86321931657363) (lf 136351119769646) (lf 86321931657363) (lf 86321931657363)) (node (lf 9150449853405433495704) (lf 1099000919389798492) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506789404841) (lf 3326229)) (node (node (lf 86322065875085) (lf 9150666037728258162766) (lf 86322065875085) (lf 86322065875085)) (node (lf 178127595151364) (lf 8117414160427787976742) (lf 178127595151364) (lf 178127595151364)) (lf 1974385) (lf 3375457))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981128999046) (lf 1004418176765280294) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 103367511432038939215151126) (lf 8560280145480326545468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284664)) (node (node (lf 5301985295) (lf 136349911810076) (lf 5301985295) (lf 5301985295)) (node (lf 1378164161762451474) (lf 105015709204536) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 942187) (lf 8658067577)) (node (node (lf 14429659287) (lf 131954281152576) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 9127526408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315742763) (lf 3195179)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15637995657) (lf 11946033202) (lf 15637995657) (lf 15637995657)) (lf 7852679251) (lf 3244397))) (node (node (node (lf 9740061028098951421956) (lf 105563317338136) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15637881001) (lf 122606955724842) (lf 15637881001) (lf 15637881001)) (lf 67626206978131) (lf 2072701)) (node (node (lf 10035389081661512728588) (lf 7600923341861002149928) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 1062972120760156228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906709733) (lf 17249018049)) (node (node (lf 101715094462601) (lf 123159932829786) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021021) (lf 120955675049996) (lf 139100906021021) (lf 139100906021021)) (lf 13429788193594314408036) (lf 3408193)) (node (node (lf 1237135) (lf 1004410478170505224) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212746) (lf 107764756545596) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 68727597867123) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 92368640737296) (lf 1138823) (lf 1138823)) (node (lf 10805780625) (lf 122604942458892) (lf 10805780625) (lf 10805780625)) (node (lf 113813078204559) (lf 14093533264) (lf 113813078204559) (lf 113813078204559)) (lf 7986798647)) (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 1826896) (lf 1417261) (lf 1417261)) (lf 16980386013) (lf 139104664395965)) (node (node (lf 12013756563) (lf 138550008840236) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 122610311200848) (lf 136902151184567) (lf 136902151184567)) (lf 16577781959) (lf 3195149)) (node (node (lf 12550627467) (lf 117661569302606) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 93469628776486) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7449927727) (lf 3490127))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 1004418175557320724) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361377491) (lf 134156257230956) (lf 133605361377491) (lf 133605361377491)) (lf 66528305946681)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049810471) (lf 16375513183) (lf 61026049810471) (lf 61026049810471)) (lf 106390194929471084095537184) (lf 2056439)) (node (node (lf 85772108734610) (lf 1490998) (lf 85772108734610) (lf 85772108734610)) (node (lf 32439015923739) (lf 76974940848136) (lf 32439015923739) (lf 32439015923739)) (lf 136905372803301) (lf 3375389)) (node (node (lf 121508719730843) (lf 131955757547606) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687948871) (lf 103365502009386) (lf 56630687948871) (lf 56630687948871)) (lf 70926084186217) (lf 3490145))) (node (node (node (lf 11208417415) (lf 8855139800492854706200) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 1062972118746890278) (lf 57728185999399) (lf 57728185999399)) (node (lf 999917328870719638) (lf 9003074065242245660740) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389615707)) (node (node (lf 13892722831) (lf 9298239962830412316700) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 1004410481660166204) (lf 133602945163411) (lf 133602945163411)) (lf 1990885) (lf 8658034801)) (node (node (lf 14429642887) (lf 117661569302606) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 134149546344456) (lf 68723839311931) (lf 68723839311931)) (lf 15906726091) (lf 3522863)) (node (node (lf 778273) (lf 8855446081551400173658) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 134152364916786) (lf 127556637982856) (lf 127556637982856)) (lf 7718199347) (lf 3375473))) (node (node (node (lf 92919001325701) (lf 123155503644696) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 12819251250) (lf 1400875) (lf 1400875)) (lf 121510733439179) (lf 68727329366109)) (node (node (lf 720655664502898824) (lf 117659019165736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 122608834707526) (lf 1515577) (lf 1515577)) (lf 15906676933) (lf 9482761497348356702400)) (node (node (lf 101715631349897) (lf 8265006136212335362102) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100905906333) (lf 828739303156154380) (lf 139100905906333) (lf 139100905906333)) (lf 13429788191944845590572) (lf 3547567)) (node (node (lf 1826959) (lf 1004418174752014344) (lf 1826959) (lf 1826959)) (node (lf 15906611403) (lf 115461338054716) (lf 15906611403) (lf 15906611403)) (lf 1675407239156768882) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 1098983321835044876) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 15838576720) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130775)) (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 778328) (lf 59927477723149) (lf 59927477723149)) (lf 1135030266232520860) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 1425454) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 122609640079442) (lf 106115288604825) (lf 106115288604825)) (lf 66528037642343) (lf 3326221)) (node (node (lf 18143888187405) (lf 136353267253326) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 107763280150566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175194319) (lf 3359063))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764806) (lf 1099000914557960212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133055538446547) (lf 882806687403638840) (lf 133055538446547) (lf 133055538446547)) (lf 113643749955258445950812216)) (node (node (lf 10537246853) (lf 100066027552796) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971407) (lf 1004418177570586674) (lf 131403384971407) (lf 131403384971407)) (lf 123709958095008) (lf 2023663)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 93467615510536) (lf 103916399648923) (lf 103916399648923)) (lf 136904835899561) (lf 3522845)) (node (node (lf 103914654638221) (lf 131956025983066) (lf 103914654638221) (lf 103914654638221)) (node (lf 14430101703) (lf 11409227818) (lf 14430101703) (lf 14430101703)) (lf 132507192107241) (lf 3260771))) (node (node (node (lf 1122313) (lf 7084306412609045069848) (lf 1122313) (lf 1122313)) (node (lf 1333122668064743432) (lf 1004403883382341674) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 66526963769431) (lf 134148203937872) (lf 66526963769431) (lf 66526963769431)) (lf 16980599019)) (node (node (lf 13892706439) (lf 105564391079976) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 1099000917242314812) (lf 133053122240658) (lf 133053122240658)) (lf 133056612319460) (lf 8657969217)) (node (node (lf 31337759285257) (lf 1785946) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 81373255860236) (lf 68723839311917) (lf 68723839311917)) (lf 16846250187) (lf 3277113)) (node (node (lf 1319063) (lf 14965932095) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 111063023042616) (lf 1663051) (lf 1663051)) (lf 16443662515) (lf 3539313))) (node (node (node (lf 11342651529) (lf 7084369463003828371480) (lf 11342651529) (lf 11342651529)) (node (lf 102816082665643) (lf 12819333180) (lf 102816082665643) (lf 102816082665643)) (lf 9224371956933029609626) (lf 114852675792889672658288700)) (node (node (lf 87970662154376) (lf 136350717116456) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772715033) (lf 1062958376529264710) (lf 31339772715033) (lf 31339772715033)) (lf 1876165) (lf 3227907)) (node (node (lf 828746454143238280) (lf 8265123229802647207990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135011022429847708) (lf 97866467393556) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16980484331) (lf 3260741)) (node (node (lf 4362346525) (lf 1004393985764278284) (lf 4362346525) (lf 4362346525)) (node (lf 15906414733) (lf 129754989428796) (lf 15906414733) (lf 15906414733)) (lf 139104933028083) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 7895891089861657165840) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 1004403881369075724) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682572) (lf 129755526299716) (lf 129757137682572) (lf 129757137682572)) (lf 136355885498596)) (node (node (lf 5033517067) (lf 9297996766251510611992) (lf 5033517067) (lf 5033517067)) (node (lf 129204227498123) (lf 13289119814) (lf 129204227498123) (lf 129204227498123)) (lf 68725718605853) (lf 139105067180221)) (node (node (lf 5570224147) (lf 1409068) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023577) (lf 122609103208522) (lf 66524816023577) (lf 66524816023577)) (lf 6912794663) (lf 3178761)) (node (node (lf 6107144219) (lf 113262583201856) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 115458653700116) (lf 516143) (lf 516143)) (lf 16175177901) (lf 3227975))) (node (node (node (lf 4630618117) (lf 9150404794865009737744) (lf 4630618117) (lf 4630618117)) (node (lf 15369314437) (lf 14966489108) (lf 15369314437) (lf 15369314437)) (node (lf 62128917192721) (lf 15570108504) (lf 62128917192721) (lf 62128917192721)) (lf 16577781943)) (node (node (lf 9887652990688889487364) (lf 9297933718055750565916) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884139) (lf 15570821224) (lf 130304812884139) (lf 130304812884139)) (lf 778319) (lf 974943)) (node (node (lf 1243006692703223812) (lf 113261375242286) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1116998273120780456) (lf 129757338239064) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 13282196226605860028456) (lf 3195157)) (node (node (lf 85835946946058649289785356) (lf 8855446074954330406990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 21743837188) (lf 127554489745446) (lf 21743837188) (lf 21743837188)) (lf 16040911023) (lf 3359067))) (node (node (node (lf 4765048839) (lf 9298167898639304491024) (lf 4765048839) (lf 4765048839)) (node (lf 819750800968704134) (lf 1004411579695415334) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1761367) (lf 1062950674377670712) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 3154255887) (lf 119857237147676) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1004411580903374904) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 942181) (lf 1827007)) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 111059801817096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925227) (lf 3309863)) (node (node (lf 121508719730829) (lf 138553498501216) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442438) (lf 101167015591986) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140753663541480) (lf 3342697))) (node (node (node (lf 9740061023700435124228) (lf 95667712540696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 122606955659306) (lf 128105521160359) (lf 128105521160359)) (lf 1549304248956297240) (lf 16846250203)) (node (node (lf 44531361898509) (lf 138549740404776) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 122608700555332) (lf 31339772698647) (lf 31339772698647)) (lf 7852630117) (lf 17249050817)) (node (node (lf 84628054252200188107210760) (lf 119861129461846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 107761535320076) (lf 139101174472891) (lf 139101174472891)) (lf 68727060930667) (lf 3506491)) (node (node (lf 1269903) (lf 14966390792) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 127555697705016) (lf 13893197963) (lf 13893197963)) (lf 16309182643) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 1004413776973873164) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 129755660517446) (lf 44535523139655) (lf 44535523139655)) (lf 8121147495)) (node (node (lf 13624254603) (lf 9298023787849274884120) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 655423) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 16980353243) (lf 141304224522429)) (node (node (lf 12013707411) (lf 138550008840236) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 1099000918181838922) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15638257831) (lf 3293449)) (node (node (lf 12550643867) (lf 8043744292016778559552) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 129752305074196) (lf 1564847) (lf 1564847)) (lf 9298240007368016167084) (lf 3195211))) (node (node (node (lf 1122437) (lf 113259361976336) (lf 1122437) (lf 1122437)) (node (lf 15302197380) (lf 1004411578487455764) (lf 15302197380) (lf 15302197380)) (node (lf 1522266157846519826) (lf 134155183489116) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 66528440295513)) (node (node (lf 95118293049483) (lf 105563585773596) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218125) (lf 15838576735) (lf 15906218125) (lf 15906218125)) (lf 1827023) (lf 2105583)) (node (node (lf 86321931657349) (lf 138550143057966) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116998273120665752) (lf 1062977068226936936) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16712016103) (lf 3227927)) (node (node (lf 103914386186389) (lf 9298239990318203011150) (lf 103914386186389) (lf 103914386186389)) (node (lf 1876165) (lf 891803991053746214) (lf 1876165) (lf 1876165)) (lf 62129856946281) (lf 3408225))) (node (node (node (lf 13355786375) (lf 6862891440528599253016) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 122606687289382) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511432038939215052822) (lf 9003002003250161090620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121531563521933496)) (node (node (lf 9731956875) (lf 138548935098396) (lf 9731956875) (lf 9731956875)) (node (lf 1378164162030886930) (lf 122607895248952) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1594336947366314084) (lf 8658067569)) (node (node (lf 12282159251) (lf 136352327729216) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 120955406614536) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3244331)) (node (node (lf 8117414157133615939724) (lf 8265123247394833252438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637979273) (lf 11946098738) (lf 15637979273) (lf 15637979273)) (lf 7852679219) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 1245208) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749897) (lf 1004423674591936554) (lf 15637749897) (lf 15637749897)) (lf 104575551798932480008470554) (lf 68727732084845)) (node (node (lf 10035389081661512728584) (lf 9150449844055423057960) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 1098986074036666436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443580645) (lf 17248952545)) (node (node (lf 88520954912905) (lf 131956428636256) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557073053) (lf 127552744914956) (lf 106115557073053) (lf 106115557073053)) (lf 110016824881924623630630956) (lf 3440961)) (node (node (lf 1564823) (lf 1004411577682149384) (lf 1564823) (lf 1564823)) (node (lf 14832722117) (lf 108864268189756) (lf 14832722117) (lf 14832722117)) (lf 68727597867109) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 8264898028930557345808) (lf 1204359) (lf 1204359)) (node (lf 12953329817) (lf 1004423672578670604) (lf 12953329817) (lf 12953329817)) (node (lf 131405532684431) (lf 720976) (lf 131405532684431) (lf 131405532684431)) (lf 7986667575)) (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 14094426194) (lf 33538124898317) (lf 33538124898317)) (lf 15101304989) (lf 139104127525053)) (node (node (lf 14161240211) (lf 9298140892434703007788) (lf 14161240211) (lf 14161240211)) (node (lf 101717107875993) (lf 129755190755408) (lf 101717107875993) (lf 101717107875993)) (lf 16577781927) (lf 3244301)) (node (node (lf 14698373275) (lf 119860592590926) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 97867675353126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7449731119) (lf 3211601))) (node (node (node (lf 1220741) (lf 119856431841296) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 122605479329812) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410953375891) (lf 8117414167024857743410) (lf 120410953375891) (lf 120410953375891)) (lf 70926621024313)) (node (node (lf 10537279629) (lf 123155772080156) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 16376389748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 106390194929471084095471648) (lf 2056431)) (node (node (lf 83572884127876) (lf 131953610063926) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 81372987424776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175145189) (lf 3391773)) (node (node (lf 88521223348365) (lf 136353804124246) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 107763548586026) (lf 47834057990151) (lf 47834057990151)) (lf 62129722695761) (lf 3514795))) (node (node (node (lf 13355901063) (lf 9297861658262689251352) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 1099000915765919782) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951382) (lf 990902974870585418) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675)) (node (node (lf 11745222795) (lf 95668786282536) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 1004423675799896124) (lf 133603213598867) (lf 133603213598867)) (lf 1925351) (lf 8658034785)) (node (node (lf 14429905047) (lf 119860592590926) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 846751502642413576) (lf 68723570860077) (lf 68723570860077)) (lf 15906726059) (lf 3162419)) (node (node (lf 221199) (lf 9298239996915272777818) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 103366441533496) (lf 127556637982856) (lf 127556637982856)) (lf 16577896691) (lf 3457393))) (node (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (node (lf 32438747504683) (lf 14966734898) (lf 32438747504683) (lf 32438747504683)) (lf 9224371956933029675210) (lf 68727329366077)) (node (node (lf 79724123619464) (lf 119858042454056) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 1004418178912763974) (lf 35737953558569) (lf 35737953558569)) (lf 1941733) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 8855301946572114755638) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864795044787617948) (lf 990868890010124300) (lf 864795044787617948) (lf 864795044787617948)) (lf 13429788193594314358828) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 122604674023432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722061) (lf 12617187388) (lf 14832722061) (lf 14832722061)) (lf 1675405039932162148) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 105562780467216) (lf 872488965) (lf 872488965)) (node (lf 15101075617) (lf 1099000914021089292) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 16375513168) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130743)) (node (node (lf 15944059559947) (lf 9150666008041444212760) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992683) (lf 1826904) (lf 12684992683) (lf 12684992683)) (lf 1826911) (lf 9445872513899808129212)) (node (node (lf 15944596496403) (lf 123156980039726) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184553) (lf 1004423677276291154) (lf 136902151184553) (lf 136902151184553)) (lf 66528037642281) (lf 3408145)) (node (node (lf 33537050976269) (lf 138552290541646) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 11140726822) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16175194287) (lf 3424599))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (node (lf 100617059377319) (lf 12819152934) (lf 100617059377319) (lf 100617059377319)) (node (lf 119861130453138) (lf 945857082321141816) (lf 119861130453138) (lf 119861130453138)) (lf 113643749955258445145505848)) (node (node (lf 11610988677) (lf 105563585773596) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 1062972119552196658) (lf 131403384938639) (lf 131403384938639)) (lf 1153045214564941984) (lf 2023647)) (node (node (lf 5838675991) (lf 1523770) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 97865662087176) (lf 103916399583387) (lf 103916399583387)) (lf 16712081641) (lf 3359007)) (node (node (lf 121508719763613) (lf 136354072559706) (lf 121508719763613) (lf 121508719763613)) (node (lf 15503843527) (lf 127554758180906) (lf 15503843527) (lf 15503843527)) (lf 1153054011731837160) (lf 3309923))) (node (node (node (lf 22541129293831) (lf 7600815246673852039192) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524455) (lf 860290894329774122) (lf 12416524455) (lf 12416524455)) (node (lf 53332287348761) (lf 1099005860212703312) (lf 53332287348761) (lf 53332287348761)) (lf 16980599003)) (node (node (lf 13892968591) (lf 1376296) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 1004411581708681284) (lf 133053390676114) (lf 133053390676114)) (lf 1876069) (lf 8657838145)) (node (node (lf 48929945329673) (lf 1835104) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 91268860657676) (lf 68723839311901) (lf 68723839311901)) (lf 16846250155) (lf 3309881)) (node (node (lf 1319055) (lf 860264503768612872) (lf 1319055) (lf 1319055)) (node (lf 1486246156383641610) (lf 12348686392) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16577880275) (lf 3178869))) (node (node (node (lf 6198790635083801870468) (lf 8264961083723387158552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218878664843) (lf 14966816828) (lf 96218878664843) (lf 96218878664843)) (lf 9224371956382669815962) (lf 114852675792889672121417788)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1062972120894373958) (lf 66524279136297) (lf 66524279136297)) (lf 1892455) (lf 3285391)) (node (node (lf 828750302635278472) (lf 9150593966940080570422) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1135012671898615964) (lf 101165002326036) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 15906726061) (lf 3293509)) (node (node (lf 6509830173) (lf 860280996711710732) (lf 6509830173) (lf 6509830173)) (node (lf 15906611341) (lf 134153036005436) (lf 15906611341) (lf 15906611341)) (lf 139104933028069) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p20912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116222bc4ad08ad0bae1c682ea85df0e341774c7f871631fa229c4ad08a51156256845487370e241cd439d87120e721ccc389073111fe255847e88f712ac23d4479895611e223ec4ab08f912f625484bc897712a425d44bf895212fa6b6c31b1ad923be27b88ee9b2313ec6804d0d84223432657c4ad195d32ee1c68cba8c0713bc3014d8f8b3e171a3d8c0fb00a2092a398c7b10a271fb439842c5848e093428982c491d3320c692813b11d20f5a6c6c17307b5362e44681289b1313bc2a284d90c051d263f687489b0f063c0e44d85848e092400784d1045d360e2fb83ab1b031dfc3f24d7f820635926bec211073d35ee10b839e9af31cac3f24d7780a235bc1254d758a2e143c3254d73843205fa329c04d0ca50afe36482bf03ed35c602c8519078d35be06d80d7003535b61c6861f02960bba6b5c4a10dbe12d25c5cb8b17f2067c5b64d69829a25e2474c02f1abe1344116487d830a06a239ec7750e7912e625084b88b37166c2cc84dc8fd71fb43f5485d90fa23a442e82fb10b523a6183830111d121f618482ff060a21f268bc4fd1a2d359e35686b50d3135960148127111b34641d544418bce1102431c88d10c5358e0c680af039125e6256862507861162220c119088123be01982af04590d261c5834891d7076c0f28176911b223418182f911d5223647782fd12f1218e441886305ee22326b0c1110885357e026824c887b12ac256843c9abb145c28986c89ab708340bb4d598cc20d226abc54d0532332266cc6e319b135563e2870f8f561c3a672c50f04911e3606383850b261b6c2138ce50b761d4e3c687529aa7031c15c434b87160d2a6a8c38b0cc20d2a6a7c18f039d35362b08099052102d610780b501f10b1e1c782c69a970e2410883989a9313ec1184d3b9a7635026a3cb6116ca0a645b84d4589ca14926a1c2c30b4f169c2d184dc9a83020c13d44c18dde13021d6c29b07590e8637983a09a7f13941d54d3d84be0bbc1274d3b992e1c4a4a7cb4101d62d8a49ccb7f1682057c5f1487990f2253c49983071271253e17c8301129d21e643c886905f621b269cc037026134de35a86ab0ca134d6367867c9a672e7412b8c049a63053422b4d2f871617642ee834c8e07153c3818d289a5b009c6834d2b83b607940bc4347871617642ee83469a53021c13d474b8556347a1d6c4e90a9a020c013827b0e960eb23bfc7ab0efd349e0ed81e502fd349627e803b045d348e27d86028e571eac3954d21806608a268fc033046134760d08d1b996a335468cc7810e5b1da43964d17807608b2641c519190534561c486f3043e0e72689c6f3043e0e7a688c593070e031c15b4d0f81a603e2686c3730dce0e7a685c4a10db6109c25b4d0984360e7a683c4e9075133360418ccc8ec3139c3b04d0599d61b843644d03895e12b41e342158de608523abc08704f103f63f8875681ef03f40ef80f69a0300dc11742158952087c2604181842a035407a417d82fa07740c04cff8232111267ec7090ef133ee278822c99bf0e0466f4cf980460ea267bc05301be0f1a67ac2e91905225e22f889699e7006c64482d505dd33c6019822c99df1fec3a947378fee1cda676c14d02fd33ae32e865b09b933a61c483a099cf164c2dd4ce58b2608d415c441d895e037c20e4ce38942082c66f84b719c31dc43dac7b70f69337e105839699bb00c4650801a99b70e2c3348cd98b321b2266bc5e702320b720e9c5d709ba186c30341d183a2076c0e94cc9899e33242ba4cd5820604a21ddc507008e0eea384c7f30e11334e2cf85c48ca701641eb464f8ca61ab43274cd18dc61a62667c6750ae9333600f80eb014d332e2678cc98f921fc43dc4cc78b6e33162a585709987153414d85709983030c0d681b703ed32fe1d48575197b1dec3e6c7e70f9932e633b85f88e9732e43a54cbb8c52055c1774cb98fe21dda65bc16f02d207da65ac4eb196700a41d64cb1820a04a2657c62902ae115a656c1ff03b212d439f87fb0f591c7e07787f50fee1c7a394c7d30e5132ae32086430d9132a62ce85c4994f077c0ee82c70d7a0bc2652c65f08f504ee278822a826b04ec00981348b9302340614577895213022b9c055049913162bb84c50ae5170e2e186af0b91328e2a585749943043408581f6993f097c1144c9d8eae1fc43ef441d8b521072351c38f05891a8635086ab0d45326e0018750993312bc20e478b8f561e2a3eac6a90b761fe43c6c7fb0fa91e0e3f8878c8df31be43c14c978fe21d2a3cdc7850f1d1d8633b85748e0b1c143b046ff8dfe1e6a64ac0011927140c1dc47c38a4a1bee37d87c28f0b1bec3c247518a960f7a381c3df0e061d423c9c5750f1a1fc43e447458fe61d12160c38f05811c0e38187928e871fc43a14c918eb21d3e3f3874e991f14142924c8d822204e23d9c7b30e431f643904c8b82a2055400d4c8982a6053c00d4c878292051c00d439f87120e7a642c65f032211ea641c0590499320625583e3083931fe1b28211073d0e561c083948c17043c16e46058c1613543024c7d907a20e422e883498f7043c63cc5dd05b931de0ee81e5039d31d6106814b02fd31ce35986b1036206ec0fb4c7183be079c0e74c6f8d661aac0c7834898db2ff42db8bfa98d71acc3588c6980a201540fb4c67806204e2632c29d05322d82631c20b0725) (ReplayFast.packedGroup 6 0x816102873082cf08140b3463d8c2218f26ddc18b039136060e78d4f031a0a424ecc38b031e07da4d6c18f069526a64ce84231079212605b80f6906320c44ec8849084626b2418c831084e10944d44831908a108441847658b52037c20f433989d60ea46c085f0831309dc1a88659031236ec19c87650ed935460468d509c7f38fc1d44d518aae0a3a673c36d1aa111ce32c84728e73063c6ac47358bba181a390c593018e1cd439c8cef0e421f4c6734e6b808208f272bc5a91cad39a62af82909ccf195433f47678ece06a2175c14f05d539960608e6386d2353a730c0c10391397e08782d89cbb055c22c4e5b829a116272ccd6f058d395e06f82c69cab0f8c35586af08fa079c64c49858cae19544c247678e761d9a729c0410a0a0032728c0310185393e13f86a29c9b053466a4e4b8df61d02723c23f05860b0435e8e469c9308fc1638e4783da0bc26fbc3631bed369606f8da49c8b029c721c71d0f0139063c083a89c7f149471ec6fb0ef138ee2c387d69c731aec34f4e37877a107a3d7c7af072d38d6016804b003538ce1de84189b3b367425a4e3189de181a717c5850b8938b60a5817a9c57134c26d86069c5313ec1154e27845208ac00884d3051d0b4614182d09c4b13c468f4e23805e388627b82309c3f161c70ace151b5e170a70ec20d039d386e1ca81ab1c331cec3b84e1789a6347a70ac26f0b8533063778cc09c271b8c2c28cd29c2313c41368d009bef37e413e839f03b6077c6fb42d185a2006a6fac1851be9383e0c5818d003537d61ac8df49aa3063c6a84e0d8d5a1ad434f4e0b8e3a1f42704c2631b21165e31086c88827165c2094e078bc21b22702c2111a9d380e01b8d489c0300dc1184dff804e02aa6fec35f0da60e5219bc359066d37ee3738d7a9bf309f435586af0696079c6f24ce799ce1fb412b80ee9bef379435b834a9beb195c19c4df38aae0a326f8c6d31bdd365e3778d969bdf0e5433f8ded8f7e1db23ddc12f025a006a3cac7950f75126637284989b5736ac2dc473189721cc40b34deb8df61f2a6e7c2c1058e168c14848638502158a1c9c3930f5f1ccc0b347638dca373a39bc66b08fd185e10b831d19d1185630b8143089d16562c385c2866f195c0c2838309121b440ff84a10f5a1ebc3b187370f7e0ce419b81a9035619fc33e8863010615342e781030ae21f2464b80fd0e7e09e416686150b2a1ee26dbc4271b6d37a60a582ee81db0e5439180ec9bcf19940c982d70699379613e86a29bc7161c6f0c5410b85377e1f684049bbb01ec07b4473831211ca6edcc8702f102d606980b49bb3077c0f681789baf052c1784dd5809a092a6e9c28f06993746287824a9b9f125425d44998426126425f4dcd89ee08aa24bc497042612f26e5c65508e5372605b820f1b79371e1de841f0d7a11626e2c21d0aed370e05c80f89b8307f46dfc6dd072936f606a80f88e471c8c3b84dbb8dbe0e526dcc02f045d36de36f84b7072936d60be814b064d12de67084b69b6736041d24db19b0217ea3eec7730fb936be0178d829b5b125425f4dab9b4e12e2399c7330ee136a625b8da78f6a1f6a6d2c5a90d45368e1558d209b431bfc3be4d9f83da05fa6cec7bf0f5d1ece68587b301dd366e69283da843f0e2410f4d99843215da6cbc2130aed36563bf872e9b2700dc6c1c4f1045d35ae02783d09aa70f1c1ea404b8092012c0fb400d801a1cba6a1c4ed0a8934f62ce841e9a3b005403f4cf389d6360a267c7bd099d338e27883da99b316742df4cd5877a1162667c02f045133365b78c3105362efa660c58719a532b608c85e705bd329e2cf87d698c7003c00b813890c719f4273867e857f0e3c15f485d806233023ffcd3d04951ff61c68cf28ff7128465647f9871e350a3fbc4e7199d1fd61c08ce28fe7008c69f47f18cba3362381c0870e051fb61c38d528fcf217443147e3805234723abc54f0ead1f6614d8ccc8faf1bc42e247b783c2329a3d5c02919a90e5e1c08396856f0e1c15b44b7894212da15cc38705711ea61c08c6287270e041c9477580520e9a237c4a308dd11ce25184728827129c20947738eea1dca3aac7750ea907663db81d88e771edc39d47958f6e1e523b4c7b70f511c8e3db87228e671edc399471d8ed21c72388c7690e2100363d5800c8e371eac38d47d38fb21f5a3cfc7ed0f3d1efe3fb87f48ecb1fdc3b247b98ff61ee2380c7fb0e011e9e3fd87a68f3b1fec3ce47638ff61d8a3dec7d30fc51e963e987a48ebb1f4c3ae47918fce1e4238bc7e70e2d1e8e3f987a28f2f1fcc3cb473f8fe21cfa37bc7f10ded1e663f887988d531ffc35447bb8ffa1aa23dcc7f90d51133e3de84ce8e831eec267473f8f72133a397c7bf099d07663a081d88e031cfc0ec41458e5e0512006c70100191bf637e800c8def1bdc006433787060cda19cc383067111c62518470889b1294226444f894a113a25ac4a1096912ce25084b2994b082c6b544c1895632921d0c4a90981087e10f83a09a6312b46984d598716356267ac51919e9342e1048d0a99bf1b7c66f4d298a9e34a2687c21b1a1d33fe2f38cfe990b124c6424c9f806e327a161c38f058511de2558476883712bc20d4419895e106220fc4af083d0bb61c682ec85e30e3417842f3871a0bca1a6c38b06990d161c5834488b712b422d4459895a)) (q (ReplayFast.packedGroup 6 0x3c8604e8402950f0a6c5434f1f89d232fa78ecd9109f600dc35886bf095612bc09c801907da136c30383230ca13c6e1588e029e3312ac2578f17813215841f64f15821e3c4e2ee82de9e231ca43be83a69e1f00940828d191a593c3634a849c9e1719b424e489189562242784c3cb01e93c1e27d8d1e9e0b12b42558cfe9e070bcc1944f01821e04da77fc1271af335e42fc40ed8846082406480ec920301f44804d199a32048a3d1c7a30ef13bf625684af132a369e21188348e2f1b0c35885c08e171c5c3854d0b8db6109c6858da70b75111608884449df713dc6804ef988c61cc277bc4ad095610fa77ac5db087910fe088843e9de713dc6dc4eef855a3732775c2ad1dd313dc7004ecd919e120c4634ec78cd6065c1a5488586be0d644424def8da619546f74c9589d2325275dc217064233a274ec31705e13a3e71e85229c371394421c63904aa1492420c841108536162718eba9ac3011c11d4d418a1e2cba38cc7290e3133966658ebc997318c42904c9381d602b255cc085014d1d4604287508fcb2ae40cf87e50e5632c2219c4330dfe324a598c54d05363502597c2e904992bae2828e6a95b3140c2924793878e013c1ed43df810a152c3c983de958711d46b04a6986b217e2530cdfd0e021daa52fc1fd1c35286627986089413057c0344a0580160b3a4ffc54d0ae924161aa89048fdf1dcc3f749eb9a8a1f144efc77f074924ee2a1864892470e2c1c68389126224cc1a988aa8f9f1e24172838d126917ce26582cc85932cbc3e7857484732c5c559838b071a0b6c26a82390e96280211ccb0b162e28241c6838b05b6136c1c782d900320a4c4ef8a250b9603fc2b282c913261aec359869b047229845348aeb14bd08e62a682390cee29f211cc789071a0e3c1c4892312a224ec11c82fb0e7e1f7c2f949df961628941c5838d05b20b6c26a84db071e006414985cb01fe3a745048b170592264c54089df0e9627ac54b49df8f1228144ff826b04da15344ef8b31143127ae2b287890d761acc34d8aeb1586297c135826d0a9a27ac56c8b318fe614146ca4aeb80520e2c1c486771572251c4a887e506a63b32504ca09155928761508eaa94133acc50042c9859213ac2738a091d662baa164c38b071a0b242748eb5143a3acc5984c9b8a9a15c264ac3ab197a15c2597c77f19692c5e1c5838d1d692ae62e68cb885930b2455c4b0b87160e3472f4afd8c6617da543c54d0fed29c628185b70a4528fe0b081268f1328fc747878915fa2c2c6728a3f1d8e2a1c53883f307a92a1e6728aa694e328fc7638a8b150e29c43c48a910f37103c64d879b19292c2e7478a3e94e31e245388a3f1d1e2bf64f2801f140129c60018ce5147e3b1c6c283f307fa2c5c5858b2f15fa103c64a87870f220f7c2a78a7105423b0a6c2ca3f1d1e3ba23c4ceeb0f123614764ca8107fa2ab26c2c7891b0a09447758ce5147e3b1c7478aa7150e2a044f283f300863bcc5488a8b0f82103c76447899b0a33947778aa7155a28fc74782511dea1f143878ef713ca2804021878900cd3bde51f8ec7150d3bd651f82511d8e2a1c779c5031de3138429185b715213b5676a87ca9bd7138428185b70a4637ac2b84eef9b0a3bac6728aa715020fc451f8e8f04a23bbc5008a3f1d8e27943c480670e0e1be45438a911516103c6494eef947e3a3c76389e500862a1a776c79b07bd361651f838f071a3612775ca3f1d1e28fc1d18ee999ca3b1c1ea4ce5947e0e341c7826319c93b9e2ed84dc9dcb096401187810ef21c4437d806906023512771c17710f13b0e1c5838d071e0a34761828a9d6f0a8c75b4e8f84c23a3a770c1090ded3b7e2e787bd0bed3a5e74b88d89dbb18cc4b14ea982b23aa276dc02707523b6672188ba9d2b003c00b813695df0e341c48e9495730e2c1c68aef1d6a2ae276bc083014d3b5637d85229da7158404c82929da3392c2924ecf8a9a1cfa766c72b02513b2e2a783de908b097c680478981d62a4237fc6ff0f11210623084631081210e421880b08be2112402c38d07120c92401c80305f62012764c6f919253b1e1c6838f1d8b146402c824e9d87135c00a824e9d8338640d44ebf82c601a275ec5b70ae13aee31885f69d73176c300499387160e3408c85e705c125de4c9830112ed3aae1c5838f1d553ade1c5838f1be53ad62ee82da9d6713dc1578d1e9d630d4c4a34eaf8666251a45dc083015522be0e18c66915b22bc456835511753ab631889629d5702341454ea98c560ca2753c07d02fd3a962ea810908613a8e08881369d4303ac4004e9f8cda06641bd4e9d87160e3416d82d909aa004c1174e959d2a0c9a74dc5cf0bed3a662ed8d609d2f3a5c17b82fd10d93a5e42c82f911b93a5635986c10c913a4e0178e9189f608ba747c38d071e01341234e8d8b2616e2226c461089939860ef81e71cc13a2e36e820701d93a263b986a89d0f10e422d4e858de2185a703c5e51c0d3a0e32b867e9c9f006c6b78e4e9d031a8c16382810486137273fc1df193139f606684129cf705340bc4e798d5a1af42e04e77812602242024e75816e083c0e74e73842e0e62738c041004601a467e83a69cdf033c068801a9b5b08643728dac8e471c8c1cb4c6b8d5e31ac1634c7f858e373c3578c7e889b04fc308844c99bb023466e4e6d890e271a398c4611365) (q (ReplayFast.packedGroup 6 0x1dec3e687790df600dc78c863114ce16dc75e8527052a127e128822887072aac55884e1004e100c3e5841307521dec3e687810e3a1ddc64b86c709023c64358849f0d7e12ac041829b0a9a19cc28e8b31014e32fc45d85710e7e19241c18331130a06141ac81fb0b5e16d428081a90e7a1aa2363cef709c23c6426685cb1232009c1d48777192e1b1c2e685d50ce62b04539810f16620cc416f46c789c2009c1d4877b0f9a3c64535829b1d7a2c42306cef71e321b1c48c89a30c1a29aa4d1cf190b9a19cc3068a7292333bdc35c81eb15ca17342ea8af1157628841a58f148d8f138478c86c70f2b298c522829b0a9a339457146c79e3218345364673813a2462306c02709c215d61d4854d0536020c0138574885b38f46a244138f962aac2708f19082618345378a631dee29ac696877d0ef21ef437d842d0b9a1b1a216cf19155629cc339842d1b211b1e33a85f08ce30cc41d6460d8f962a1455587cb1dee183433984e10ce2172c3638b230baa0eb456083311e811b1e27d89d70c1119ce78c8aab0d8e1b0c0fa81f10d7e12ac25784ff0a0a140c77e84fb13ae182426d85dd07da00546818a470d461ffa338c54d0ce118362a684e10c1a28bc57d8b1f0b9a19c66ca8d2c8c1b153414d84e115ca29143388ae888271f2c55584e11e3218ac77b860d0826298c5728a4515d22bc414d854d0ce319d42e68cc888273c641ee841314b518364eb86048827009c14d8a8713ba153414d8083004e1384254849f095612bc65f851d075219cc338860d0eee1e043bd8c970e3a1f34598827911763b5c75e85710706121c24480c70b5e268c3ca841293bb27745964a878536009c77b8a2f163e173428e4a2f950e32f469649dd8a9a18ac2708cbf0a3a19b42e58d228a3b153427083a90eee1dec39f87cd0a3a15c23e5ca2f0d861ae435883ef0d3216fc27e803707de3bdc55584e11e320f7436181f51a4a08c412882951c823a043e58a73163637ac2a685b71d7a141476a47cb89c212a424f84ab095e3c2c2a687cb13ba2c4458a85cd0cea24bc4cf89c7138233244e585931cfa1b6c23685010f291f2e27085b71d7a1f2c37d852315f619d44b94f0b94de299c33a85b71395390635c86bf095612bc26c84db0bd20fb40878015026e340c03e83d89bd729cc58d8efd0a9a37aa517c4fd006e07c40f184ab095e36441f789d70c12181426d83ed003204dc1918ea693af380c35c86b10d3e0dd478e81349233288478d49178f021c7476b48f793ae12144ed479b9232121448b4131821e04c2201c403144e23dc013879b07f22a123cdcaab003e009c517879b19c3009c542479b951a2a5400f879b13ce0f2c5444a2f961a2bb44fd8a2f163123de6708ab1144e23dc14a8ee893f329fc14b8a5a91ef100c51383f911ee2a1477b8aab09c627e2534c40f077127e65468a99010a173477583ab14fe1ddc3c0877d192e1c743de80ab1dd20a8c52d8a691a5123de6708a2708062aac55883f9156e2a14701829509ca27e447b4ce195561b0c35885650b822584652c5b7152915d625484ab0f021dec38e857496533d0c3bc45758f9a02ac2ba8a6583323c2a11dc5050082095c11d4a2f9dee2c841e58aff1e622c9a510c1c5095212ac78649f18aae0a4247bc4a909561a4424e8199015622ec0428f3f14c9224610586df072e33846524403813a078c0f588f7080628e40e58890937f12b425785050a0628846b88a2e912328f455586b109521afc51b86490c6226fc4e284851199100e47b84031e4227c44488ef70d621afc25586491652390425489c509622c42784c9f507962bda594c4ab1c822c72448c40311ee3c844f88ef7095212b4255889116523c245914891813a2aac318889116392b4e56986330c622b3a569cb290c722b4a4f8cef713e13ce603180a4948b12b425785050a0629146b88ade937f12ac4df4f37895a12bc5278d7115f13c2623589bb08ba26c277ec4ad095e295c6b88b009c8311ac4df4445895a12ac222442d84a23512201caab1dee2c7c584840315d210b45924403813a0e8c2014afb895a12bc282850314a235c457d48f791ee3c82579c027015627e638e8e4091ef3bd455589f111ee2c9458f842d962a021425684af15e610b479b8afa885b2c5404e81f5095a078c25584af1ae20f2c52880f513f2010412b8efd003e03ac03388370e0e10b437b4af3962a02740fa84a9095a078c4d9844915f60f2c07a8f3913f123de77a809d03ea12a40f184af11ee2c7458884b11332103c57b83cb01ea3ce44fa48f7813a224623581f50952078c25584af132e26ec44884b1081e108c57c8f09106d224625484ab137612b44d88aab0d621afc2578b130892117422f8af5137e22446b883cb0ca2292c4f9832304ae23da4f8c09d03ea12a425681e3160a2c1c5848b03096226cc2248af3079603d479c89f09e871bec2904f41821e0b7a79fc2a31c053cf61358db89e7713ec01782309c870a6c45d8e431a0d3cc6224840f1e753be677c84a9095a3cc44db4ef9895212b477c4f3b895a12bc4ca4f3981d620e279bc449081e26521dcc0470a0e0ee279ac4a912bd3cce256895a9e63117c4e246fd8dfa3cbe3c887509e5b066409a4f2b85563c1a794c04f1a053c9e0e3869a9e4b02740f181eb095604740d081cb08d6231a791cf11024d) (ReplayFast.packedGroup 6 0x8441ce489d85f60be444e4871961e3c6453947cb8b9e0b32235c72703c607ac28d88711dea11ac3e58a15163a0e0c08e88f70396146c1c18b2503421b0c35884a9095e3c9446488c3160e0fc458985bf0842232a47bc6c30d6212bc28d83ef07f22c1c59385bf11ab23dc58947cb90e23bd439386c30d6212bc28d87cb11aa2c7c1f783f9160a2c842df8b1111ef103c2db899a91eb047418848d58e4e20c62248f328f971c9c235851b0f96112424084a9095a078c0f58831118a072c08e8383136612c45084831889212a425688f5090a26ca3e5c48108d63bd425481e303d6146c5098383034204740e58831162111ae4388ef50e4e0fec46a83f30d861ac425684af0a360ff42df846b162a2c7c5848b2b0c1b16dc2078449134111ae36186b10a3616fc25484af11ee18342358b050f962c42235c4ad089211ac4da85b7160523de47a86c30d62146c2df84a909562c8458885b70962275247ac4ad095611244d848d590e20fec1f98ef50e4e12ac257851b160e2c9458e846b07fa1c5c5938b130b6e103c4d242a5838202341528e50914f23d422e88f88fd33b34464463d8c7a1e743f4489589f6097c11748759336270c211883a8f37293c3cd88718e4e0ecc28d83d08f9712c42db840f134d1e6e4388a490e4e1e6c3e58a508f371e6c1fc8a548f37146c4388a490e4e12b42b2879b1dea293438b8449149616dc4da479b8e4e1ac435f84af0a3619243cd899d081e292a438c7270766146c43883ef07a121c628d8727076621d44fe8871070521d61f983d090e31c9c1d9851b07a2047452884a903c607ac1f989fd039606845258831896223223e5c4a9095e292c20784b113311e6e52b8631149d1d061b6869c8e5f043c09c4727951212bc2568d7114811b1e25484af1df2271444a80791351185e0828a3e898709847494265802e0b7201ec5030a0a3cdc2818505007a1b1c77e403d8a06141401e8ef50e8100f625484ad007a257c22f895a807b130c27c86170a06141427f851b04ca1cbc188803b045e097c082802104a2291c093803d0e121c9a132c6170a0614141e58a4704ca3492261ca450a36130c18844cb8ef61f342b644c38986132c2548105005235941d587770f3210c422f895e8c2f146c18881f103c604740bd85030a0a3cdc30b81610d7e146c35886510c7222523a0c4ad095e29346b88af68e6312bc4a9403d9a0600f4034472f895a12bc4f78d7113c51b1e2f585030a0a1ac435f851b0c923ab479b4617895a12bc5638d71148515d60188136893f02341474445895212b4201c4030e6221d2201c45d08c621c2188caab062211140198403137e127c27d83fb145a13941ff8a3b07ee28c451985b7046208bc14a82511daa331a24fc403147a100c24f8aab09c626fc222831107ee0fec1ff8a31145a28ec2a589df0e5d127e25684ab0b9a173c51a8cff1451100e222831107fe2aac18884450c2e15d401986c30d6212a435f84af07f616fc363879b0c96100c3a08ad116322ccc3198831074a02e43bc86fb093e35123cdc3fb0386364409a84ad095e01f43cac3d51ae209ca201caab088a0c4430b85750d8e1b0c35885bf07f60fdc77b874108061e5435886bf0c96111418883fb00662aac25484ad095e2b4c1e883db0f26134441880b900f608b23cacb110b9a2c6a3a0c4ad095e13fc39ec79307a1100e2018b1b161e16dc2a587410df62b4c2904403994a0e943bb87790df61484319840315911b1e1fd83f71556185c77b8aed148a2b145728ae115c616dc2a586c715e218cc2e6873f0f821482363c3fb038612a42558e0314420a8424e8ad514c624643368d568c2f138427283fb15d915d61888445038604d41fd8d8c8ad317542818cc8888b0e0c50144038a961cfa1bec4e11d9d0c461c186b90d62100c18886990d3e13ec3a58a028623289c2018383088a15a4501831115622a8c33d8a7e86231b0c35c81f50d6207ac15581c10e96368c64f82c706fe0df426984d50c2e0c4469c860b0032374a2b4ca030d7e1ac42ba86510ad119ce06081348aeb00dc35881e31a921b1c35881e30ae915a635881e3055633a42b486050ce51b1e1ce85690ce72ccc596867b15b915d60e08ce906fd15a62ba86750cf2286c2b48ada8aeb285c595867715ae15a615581c106fd147616e834c888b289c201838315561b0c35885c1088a12a42558a0315622a8c060857515291116358803715561afc6a484450c962adc53d86331399111601b8d49193e380411484df09a6135427e8251088a2a8c55b86730a3a2ac45428a4115320e9428285cd0eee1de439f86fb0ad2148a339c1f50d860b1c5018ab114822a640e080b10a0a173453f828f1aae296a306cb0d08d62c822bac5b711ee235228ec4a909561e6c453440387063acc501438388060e0c1f88a2719c212ac257855507da02041f883f51e322aac5428d3f0f021c7477589f9015629fc0d28aa287070e0c28e8a368a4f16dc075883a8a3b100c78c838314462aac55884e10a3a0fbc51680270ae914761c18a3915620e0c55586c30d6212a42df8a330b6e140625889c2882712244dd438395562ac427084031e321f2c20986c70f2a2aac2018ab10f96104c363860d0706138401383a90ef21bec3be87bd1e3219cc53986310be2140426485670a41140627080270752)))) (q (q (ReplayFast.packedGroup 6 0x3b4c64c47eb8bfa17fc2d047b5871a187c3644535843212f2294c5350a5213723cfcc69049d1d9e31284588bc70d047344185830a1d9c6fa45df8bc6177c364463f8c421b242f1845a8ba70a7c2d9c26d0275144e2ec85d70d9112e60fd8361014606aa236c4fb0c111136330834c88672b3c56681f682cf1b7c10583970ede1fac308863f0ee21ed425c813f02ce0c1c30886df041612841c084210b6622441cb876f0ed6144c3cf87b902ca31ac22685d308da0414021843282cf0c1c0b34f558c36186426e4f538546391a077c20701dd337e18d8dd68e670ef466a872383da107a077c72301dd059e0b3873319bd31ae09f846118d53d463998eba9e9f0ef43b24f4d898a382c05446978d2e072a6bcc5fd134101b630e845880d701b4000806a8f5713ac3d585cf1af13d2e37584ba8aab15541f64f4984d634927a3cd2b03953d16097812d071e35bc0fb8f43831a1eea6cec06f1b393cfe18b8c749d17081c1ca4905884a3a2a481c903120a243a3c5c78b072d3cde1ba858d0d413cce35b86ab0b813cc635b86ab0a5a1702792c52b0a6e33aa58fc157144632bc58a8b1e9e4303040e84f1d98da2fca78dc6b70d56171229cc14b065d14b6296853919d53c362358aaa825708643758576824b04ac00281249e1706840d28b809dfb00841d547e5804a1f920c4c20b031128e60118a389b8b1bac6e24baf8c522eba58ac5191629291e0a88a468e730db439c44b58dae12d265eccbd0749245e48b83a89df33a3c31a863918653bde01789b49aa335446574ed582da07da4e1c3bd1445224e44989c29b6313ac0148db0936b13dc1164893936a224a6d4c6db1b5216e23eec7dd1d753a765a08be704ae2e623eec7dd1d393b2e0438eca9b6336c41d44ecf820a3592766c3fb0d311146228847e9d7b17342fc4cf3969a309c12b8ba298cb321c0bf4bc1805233ca221c5e7088525fe5da829b17f9227614b8c65178121fe44e897f060e21fa75dc6dd072d3a7636e85b89d1f2f8c6138633185536ae36d8daa9b7f1f746df4e8781721012741c655030e121c2384e81822217a24bfc89d12fd39f62a0827298bb07940f6809b190d011e023823c965b0dd435b86af09362cb262dc72d0f8d310e6218631188931066208c5d0c66316a596c58d0d3d110e08c8442905b258c40f83071001209e40f896305f62072412cb2d0aed200e4138803060e0c044124827905a202c17c88269047208c1af880c908305644204e6d8782016a6decce903ba0bc2659c4891965087610e8dbc9c3709ac13082f09303025472e45118a220f1a445ce1b1299220644082fb111525de4c089769cbb156c1494e5580320b7a524c1dd1491091600a800f048a322402d4e4193ba1ff271fc0b901ed3866158834905252bde2748af6834f38640d34e1b91720d4c4a24dfd8b1a1a6a6f5c34d06f5348e2ee8d228117022c04481f69ba70b7c1794d5182ae35441794133803204ca6d7c1dd1b5d373e00a80db1b9d172601985c88b57136426d85aa9b6f122c23d4cf199e208b401780f682a70bbc1768153049536be0f680f88b4b076c1cf45a18b4a16826cec24100b5363601881329ac30c8c35786bd1a7135462f384dc8f6f08fc3db4d398a861942681cc8b08b133de2ed860699cb08641d04ce18322110a663c07901ed1ea622c87a908a532fe048828e996736747414ca38a6e328a652c5370b851ec66ea87b0994716042e14c9f82ae0bca649c6af0d7a1922642c48b0975260618382f913011ea60a88442896f1b7c25b87a898d7184422749b588be26d25d7c15705e12cc664b8278965f141c6b04b2d83ba11620e3c1c713450cf608a833c965735c467b82c0964b11fc24e4b2380fa21e240bc421102d0e4e1018392963f32b41794b1d84d6333a247c48f0d310036081800c962b01641254afd81ae2bf23c5c7ef0c7d0cf619e82de8e8f1d1c3c583ba961b0cfc1484b098a9a3c7a57ec08d058129260f680f28187006406140ad847e2922054c0ad000602a257bc02315ed2bee6ca8cb495ef019c575ccfd19f12ba601485cf19e52b762e78adb82060b3a56bce8f07512b56282852295a7152c78f4ac9806e08a23e5c1030f9509961748265165d2b1e2728e3e8b4f169c7404a338c4228ca560c4e315f91f9627387e4950f007c6494a7389c23af2538c4e5196529be2828e1a94d7009c1d54a6789c229c252bc4e9194529562708cc694a712147364a5181b631aa526c2091b6d09e614d827893bb054c4ee4a4b84ae2baa524c14b1d39291e3108e86948b07f46fe47a98dbe1ea24fcc02f13f1290e1548d50948312ac642479b8f36294a51fc1db03ce03e251ec5030a0a2eba51dc37906fe063c1a642798106153413c4a3989d60eaa51ac037038a04e2519cc8b00360f1422c4a31994204e2514c3e701b2106a511c6291cb91426284850b0d9128862788272942f023404486a293fb170c1fe80f693f309bc67d49ef832211ea4f1c1e503ba072a2acc55907d9277e02981f693bb091417849d7982e27565a680eb16d526fe1378dae9377381c16f49a9895e03540fb41658406059245bc353116d16862d084dc934f122c1f18e55097e076c0ef847d0d6e32623fac6df0fe92696046829093471abc35b869893431b8432449998dda3aea4c2c21d01f1246610d8dc291ef) (ReplayFast.packedGroup 6 0x17bc2f68afa9d831ad434e45b9884e16e243ec35910f91ea61af87a8859f17541674d298dba16ea648c76b1d75297e7608e8a835307f40c381a88cfb1954369867c8147028c52f42ed8c3e0bb2642c64f12c50b3e0848333059e32446944385831e0d12185c38507020c2a376c6ed1a1122b64568c849eb7085424e4dab8dda0e6a6d4c263049935f657580688a0f1ad4355864c808f141c0234d5986ca35f2373c2091b51081622f82048b4b08246d543678dce0d9c2d28d589eb31bdc79bc70700d13b9e0a684549d63167420c4d7d98de35f2260cf13195a04542604e2d863638b26c3c20d13b122b61af88ac990b3ac4456455386d2361a1e1c3c31dce32122a8c5510aa61b226a8c3c30c523542785c4f312450e4e2c5857f09b906164458185072517a635585e89d7f1b843284eb988ea1272430c86108c623f2753ca9d023232ba739c1df0d5e1a8a4a6c93710ee0be44a64e45803204da469c1511909234632886e10c1117fe35e86af0ca117f62fe85ff09b921561b78d4a8727234c42a88c111a204fc22f8392830b25cc0c28944882b10542024e378d2a11b230ec29f1639145628a861d078d38ce1358e929bf7380c3274ded86e237ea26bc3c709ae0fb26c5c5571b1536de2758d7e939f136c4e744398786054422b843909b9363e37185c6893f0a8424f4a058666281413d4d8b93e20a3404882c699f72c546418da5197635c266fc0291b1533566568cba961319dc5844ca581a60b1a64fc14d190b187422b4c818936102a630c96d01ed0aa62ab82a913492f0e374853f1b1d2dce17f8932955f052c2b942cd8b9e0b32446c88d024922761a7889d1a8d2a763148c9e93a710b43f949d1986a2dcc14d8bc2939f0a043fc48438a0a210a4dac04113691a963528d70936b094c75f49b19aaa14924c7c4f90c1125f610c814b062e3a9a4bcc61f19bd0c7618e8e7292db00cc7598de1194a08ba4acc4d309b6182234bc0c1039d0de61c581e103d20e2415683770d2e0de2491c5db0c11241617289228b2f12b42cb49018dde161c2e2489f8e720d24332860891372ecc5e3833317ad22664bb889e8fdf00b47ac47a98da6061c2438a5e8f4703244824737865e0bc2391c4d109b21822379c1091e6d1b96298853d09b91a9e27484e509d63182352ccaf190518065118b15175d12ee30f82ee894f00940cf80aa894b32840168a31026e06c465b448d9e162d740d18b64859b141417282550a4a1f043a180fd047a0024166447d806e33ea22dc2a3136910de04186f6886b1c6409343eb879e2aaa0eace4519f1023e21a83eb011e0754245848d09f212f425d81db0dd63ae422d41d583aa3d6a047c1d5094e128c4cb843507d6180427984ef0d4a076c0ee86a70976116c35686ab08fa129421b845908160f6c1e2808e8d4f122c21a46a5886a122c25e44a583aa129c25289948c03075425384a50c0226541f585d70bb6176421a845703ca36da300c4350c021236372848d097518061f584350c0212863758c8488b711ec35584ba886b128425381d512b1023e015808e882f08340bc41d5882e1ccc54e89a7082e10d437287a90c56116c1f5860107d613bc27c8417086a1bcc0ea87a909461294399898f0e6e0c1448083da88a3086c1cc4435882e1ea40ea84a3094212944e782f50d5e1ab41de8e4d086a226c22187a283ab128c250896d0f52129420b86ef09461c8c4e886f3131e07541f5845109e62aba228c4170dca1ea4315845b0c020faa0eac3eb0bd61a9c0ea86a50b6e11423d4c4170e46128c25284a1139e1bac4e947238e66105a22dc45b1362105c1f585db0d5e1ab41de843488b70fac2ed84170d5e1aac1f1845a872b37b41ca445b88323d7c64c443588b6107a20bc4170e4610d239bc4a3094a263c18388988e47128c25289a712cd19ae1f18736832f065c3358348886b2a7420bc41712fa10d431dc1df0aed11461cb87ef0c75105e20b83e31c65105e21a81ed0d7a105c22c443587d610d471b84510bb611961de8f5c88a31af41de87a8886b320435b843503ca0f8c228841a886b1af466a43eb8e460fac6428f6507d61c8c23286ab1ece12f40ed81dd08fa11ec4bc84351ec13d9e391848b07d51cce35786ad0e653d9625384a5132a0fac4d38722953b1294250896887d72a7425284a11eca0fac54e84a509423d9a1f5ca9d0e46119425284a11eca129425089b3086a0faa7b3cf5d13653d961de89b29ec70ef472686bd08313d861f484dc87d7168420c841f07d607b43b384dc9ebf079c20a847e9ebb115422981ed0d7a107a391c7231363128c25289b08e4725f425384a30e460ef44ab4723894e128c39181dd03be116435e841f132d1c8e2bb86ad0d5e11643918f5b894e128c4cb4ab587ca137222dc1ed08b51cde0cb8736953b128425389588ccf198c33384dc9507167464c497d894612844b647a3860232ec4be4133802204ca285c50b0c421372232c3af15062ad47ad84df153a12942508631074a1e8c2324f5b89e22aa2047c08f00353d66088801a9eaf1bbc25d4f378baa0b32772c49b1e6d0f862a583e09cd3007c0334df58a0a01043bb8ee50e8639aa6eac03b09fa08c2634c13b13f213c4700826d02f92936244835f149915be33b84e70add2b3e6dc84d11ba912de213842512b1082e10584b6959b)) (q (ReplayFast.packedGroup 6 0xfec1fc83ef079e2aac786871705ce100c1ce8af9164e23545834403808601747848b0516222c84534840f1e5e1e1a1cec04301da2a8c1e78ef507960fec1fc83ef15561c5c1738383023a07c425484ad03c620c457a8aff0b6e224c1b7ce3302f50c2e224895a85cf12b42578a151436283c5088a130c1a2832105c0ed07ee2a8a0f5c95f08ba256a0c1c3d30a1a1512090c4a9095a257c4ad845f10dd03d63e187e081e7173c17287cb193a2b02021c0f303e2078c0bf86b103c603cc02188f509e200dc1178ce90d7e07c47b682f10a8621e407a404383c607c4079817700861ac425484ad0d7e193466c8a2b10dd010e02180f581e629ea021c0f500862aac07981f103c605fc4378ea5145503d6079804315563a9407981f103c605fc0218aab11fa21ba021c0f30a360c4447a81eb01da2a8c36181f50d62078c1058043158a0fec1fc8a07159603d42df852715a1010e0f181f101e6146c47a8177062207ac10580ed15463bd40fa815d00862b941fd8a1301ea3a84588404388d6095c28d831102ba010c01080690e1a1ca40768aa3095212ac08286170242060c0cc84e1093a1a445934183820a057423582570086008401e80ed15461ac425481e3095601a4383870d0e221d0c37b87290eba1f1c525823b01960484185852505ce0bec0cc81830c6e12743fd8695073a2222105c0f30a360c4447a81eb01da2a8c0fa81e313da0fec1fc871701ea27cc2bd89fa83d711ac77a820b09ca146c12b840303ea07c40f181eb090a10ca105c02913d227d44fb8a6f18b6185a079c20b04a209b4188825f0f3603cc1d1880881e72a14105826d15560dbc55886b10d8617040768aa303ea078c1fd80f3152a15ee2db8abe896b0a8469043718b9a0df2105cd2504160f6a1b7c0ed07f22a8a140c57b0b89082e278822f0066004c09d8d2519fe0a042e98eef04161b0c358836f0b8a13642a2436f81da2a8c25484ab06de1ae41b8849c866f0cdc25a46b981da2a8c0f884a90d7e12ac1938dd306d612721b7c1f103c61afc1b785531ba60c9a105c1e303e21afc322817904160dbc2a9832513ce0bcc2e582de8417078c0fa80f305ea0d3c0768aa3095212ac257849d1042257c4a983710846082c4a445d389e208bc019813b19fe03b455186b903e21ac425481e303d612ac0e4839f02f20cbc3228dfd09390a060f181f509e208bc007813b1a4a33fc36186b10a1e374435185d305020e7c26e85cb03e2078c0bc832f0c8a279e3158ab7144e2f0454249b184da3492201caab008600f40f884a9095a078c51381791412100c4d8480b84ce3502404caab13ce2a1454f804109ca3bf467e8a08900f2024403845d10153dc6007824a9edb13c41318d008153018c0544f3585ca1bca788c4ad095e35e26d4c50f1b513a960f886b103c61afc6c88e090a8609bc178817f19d221e26bcc50d078d1bfe22483bb0dfe3a92515c1f503e2078c0f58a2a99ff384447a4cb9807a32e2446c029111904a60148f1102510eee22483ba921703ac0ea49099216242255fc4a9095e21d2485c90b0906243a51bc4ad09562afc67f8b208bf317e42668760945710cc4fb815d146d278629984dc91fb12a42568cd90c8a23f4515816313c123f60af816113d1229e25484ad0e4f229c47e46df9192231422e88cc890b35e43f940ed81da12a4255895f12ba1214459437389a608c2076cf6d090207ac0f18727039602dc04e8f35095212bc4af80ed12920dcc4b240ed869e1b7c4a980ed10413db6254895f09563dae241895c957b01c400d443d8b9617342e7843d15791c9e7b582950e4d3dae255895d1ed63db44b24f6f88ba27327b6cf3506ea241a7b5c4a90906257a79acf6b1e6a3db424189649edb12ac4ae4f6b8902078c0f581cd039e030435c86b11c061a72717c40f0e611c9e70084f111e9010e02080430e4d2aee2e685cf110b2b947828aba90a31b8c717484f910a213c1aa88508b0315ec2c084dc9dab15f42c48f54940b004400a809500fe05d476a486190c223e23efc5cf09ce19dc2a685f90fbe325c07e8a049ed309b468b4f6789fa3802218c105086114e629c82f2891f197c24746638cc610ec4f749df89de182229dc05713bd14be29d852f09b93d9670781ca9ec302642b0828e8f67037400d4209884e08243d94817884a205a7aec5b717e53be60008009024d3aee35e86af0c9539d61ba81d08e8f00e475140478e8e011a6fac29f1ba928260108a0899b3100c4b14205827e1b7c10246d18dd23362248c491080907fe0ff86d09b3b0d7c7ae4d298b2634a2456c39111590de67598378874f009c1d34d7984a637d206dc0db1b3929ae2758a6a9967081c75d4acf84c22b3a30cc6191af12a4e0478a928da31b446594e6d85ea3be2720c6231c811ff631187fc9657037473647539b4a2caa248c40b09220fb236dca3f1ce916e62c986db1a221d4c2dc45678ace1cfa7afc6110f71331e05c8cc6889b2f341998bba86ef11341bb4cd98a7e33627aec4870cf912d60ff84890969357e28782691abd132626484ca971700a45c54d1992be109c4104b8b9a320eaa294c6650cd214a2246c48d17153d463f7817a9afb25941af88b2969b05740b08b4c82cb080c7a881649a73150c1394afb8d6e1a72375c6eb1a7129861c0818714c117be0118d7c8bdb) (q (ReplayFast.packedGroup 6 0x202637185c086830d04146480787ce32621b9c28b051a00441b947fb99aa32ba3f8c01901c101461c782c30d4601440fb824c8c4b199426e45978b2e189426e42f9903e200417c881c8f0b25d43c28990890720dc241883e8fc3379c1a687c98cd213723e1c82f084220e223ac4751e2d1ed675c84048c4f189c31184dc867f0e3c144833f190e03b23cfc841100d1e6e6c582c28f1f046c6b747878d0e1a3407a4785860222223bac09101c11d7610681c8859b18cc27182cc8ea3098c09d46c38dc63c9434d458f8d86163a398c6e10d351c6675980f68e2f079c0ef81cc8d931ad4355864a8d8f057c77e8b8b0f0200243888a0880ab023402a8e50861734644b0422d8de235ea02ac08d045a06dc02a830a85af0b5c26e46c39eaa07c2344c68907d51afe2728ad6811705d40b6808a8d7305d40b680ec81f3086c07c46b19c1e03b231fc10f003518de6518cf08c2f19d433d8bfe8c1b13e449145ed9a763b5a2efc1e103e603e22e9c66708ed16fe35686bd0b89049660c8c11024a2da22bdc977110222622b6cbf716d630ac61487e51841157636086b30c99154604b809307390a062cc82808a773b5c21b87128a4f15741f64125810a068401280ab0e320492291c54b09ce17346658cc48a430e2c29480f4886b009421a8ab88a2706540c9801a8a130e340a580ec89ff0cec65644cf80aa014407644af85423c1a218c5cd086112b6011890a8957138c64744a9876a06b4076415188ae34c40a88136894b025407641578c52055c58f8ea7003639bc0ca80ec892723644b182fb11b90036006853a890b0034502446b801a154222ec00d1b0d116e00684a4888b003431f443d801a26ea219c00d1e89022e006808a880700342ef43eb801a144a1dcc00d0f3d0ede00687b4876b0034518439d801a32da1c1c00d0a110dbe0068e06862300344ec430b801a337215fc00d1c69012e006804a84d3003415f422d801a2172105c00d0fe107de0068d5c83e3003468241e3801a32aa0b3c00d19b504860068ca081eb003436440ed801a07da021c3750322124c70e400580160014053403d89c603d42fb400d801a0c2c188400d8616059c006802901da2a8c55584e51a7e1e043be877b0e5a1ef43e681e307ba3c641fa820b03e2095402181210079010e00684e5152a010c116826903ea2ccc7198ad084d3010c5038e33143d08b602188711c6629720f8c1e3041603b455183f507ba2a540068029155634fc3bd87cd09ca3c340f88b33143e21c40fac5b7198507c655581e3041603b455183f51e3200340148d3f0ef61f34272816703e200f601e851f0c622c9c5368cc3142900f60768aa303c60fd454a800d00522aac69f87790df6139401e8521178216dc2e78a3683c72a340f18043005e2a540068029155634fc3bd87cd0ef21bec272803d02ce094455885b714aa152c2b68521052a08b427d85ed156d078e0068029155634fc3c0871d02ce09440218a8d11de3bdc5018295055a02142538a7e82cf059c3ba800c82cf010c4df836f04d21de437d877701fa0034555803d09ca148c54a8aab0b6e18ac02180ed1546059c135826115622adc53d879b0d223bd46918a991e6a29da0b3c043005e2a542db81671dee08b427d8b3282cf12bc2548a9503ea078c0b388f31b86205a0b3c4af152a010c0fa84ad084e1084478881308ba01e448c885f11da0c1c0b3436f8ef21bec006830b155600f46a2430b937e010a134c043137e09a2173c1591b6d09a63bc86fb04d22a240068a95155600f46a28a670c661ddc3c18ab1008600bc54a80ed15460fd45468a7b081e09ac765845b14b509a600684eb00863ca40278f1109fe2aac2928631153d07c600684e514e21e043be872d0f7a0486006802901da2a8c25484ab1962299475e40c9809a09a46e8400d81da2a8c00683f9001a010c1e580ed15460fec1f780c903e22be45938a15160e103c3a8878f0f061e143e481210772293a090c54b0242010a0f8c0c9001a03b455183ef00860f2c0f882e7160238bc58742e7819200340f880430d621afc1e78aab0c9218c4363412184c2345c14a8a7307d5032600680ed15460fbc0f88b1b16322c0c58984e70a9604840648b108243003402183cb15ea11241f581f116361ac425686bf0a3618c432489b68193010c782843d16260f3c555803d099e3612006cae703e22bc455d804300ba03b435884a9095a1afc257800d15561924271863119b217dc4e2899d0fc201e437d8c7d19720324104400d95c6010c1e682e7001a0482173c1f115e2010c35886bf158a193431a86c6801b07c457880ed15462b7c398840f15c20fd457684e70416282c78c8a630106153402184a9095a05cc5168079004a00346d389b2801b2b7c0f88af1157611241da83b7001a22120f8c04305ce07c4505820b15c20c2c1e68adf1c5e2b8a185c2e706160dbc5628aab1e1a095457380430d621afc328807d114d0dbe71980428617010c71982e715ce0b9c0f88a0b04162b8477a8ae500861ac425686bf095e11144b18651079a2b7c2248955081e2b8a0f8c1f107060b9c5738ef515ca010c1e6883115bd07c61738ae7095a3bd4572804303e20f341858ade83e304741738ae7008607c425484ad03c60e741b78cd8873b010c35886bf1c661942173c0ed15463bd402184af0796) (ReplayFast.packedGroup 6 0xbf449944559c5204ec32744538c8619040f883eb13bd092609d89f4848f32bc641845308aa145c2b941558c02091c58a824902aa1d9a08ac115069520ce08982de8f87168420c47b592860d544b844919afa2522224c4910f69011e224804688431f0c2108847084a26aa210c421084e20ca420cc59178a315c1678c388f27271c44b89b888df061c23743bf877e2ad20f2c1e513cd06fe20e8d70836b06fc0da80ec809f0fec25f402b809e1e4c0158d828fc300a4584419383261f823c9cd250f25205643a8c2690271af4409430192c60bfc4b188d9060221623ccc4b717bd1e4e3c9804f01721e623e1c84b13b6108c4d74799809e00ac50547939a42013a325c92318520a645de4113822623f2324cb8117da2ffc4e78bc88bdb1b04359864a8613236c3e188e285ff0c2417f447593ea3212217cf1705610876090813683f331e42ee80f9822a044c47682da80e722dc5d9404f9a4a03e40278a1316d230040138a1101c6343c039845103f22eec7798c1d09d20a6c48b4073937e3bcc50880e3009e306c6008c1d09d22da460b8ccf1c660a5460f863100e5086e370864a81f303e417a802f08ea23c207cca1101c6013c6008b6917be0cbc315802f1b06333c7798c1b052a307444480739c66307c01383ab0f021df43bd871d0f7a1f3476b8bbb0c3a2fcc3b08677099a17c2027cd25009e01cc07c8a1080e7013c10a897f1435013e5088073009e11d4508842f01aa36bc6e3821d009e086a217ca11009e01cc21784759b0636e427d864e885f28440278a1311e22f8c5ec8b63004e3bcc5f48d070eee1e043cc871d142a2f645b1802701c63b5c0028bb30ac23c5c23a884108d22f8466c8447085d086e478891883f33d841b18ed2830b16ac1f541319196203c21388c8809f013c1c4897f042a04c451f8daf043626a450d413192fe013c10a830a81f3035407c411b91f223ec2138814809f26fc02740b58a4e15641db404f865e013c6e28a10809f349402740a792be22444a4404f865e0c9430f838d05ea284c4bf805d142228fc6d78073199e3bcc6dc8e330816134426a8a051342192424086cb009e04745618caf0e7a26a46e481f902620bcc43f8acf056237e413a8185115a31b2027c32f064a187c71989a1192636e426a84df09a23bcc2058ccf052a28446d7807301c60f440278a13016a0bcc652811b02ae17b400d82df0102026419880a68bdb3a9c24e83e30e79055e4f68029004e2d72053c0a707522d9c6038bb70a9a17b2053c7810ef61c743e680a716de2dc45b085b71935046e1078dc902ae1e4a05ac32f064a187c71989a11926333c7798daf147e013c5678cf51c9e02d4503811a90eb16dc61447c391ce07fc45044b790ea12dc3e14a1b92a6257c210896091e323c442c88dd060e258a50ac295199d22b64568948942728446678ef31a4a3a1a508c02f1b0634945054a0f93ea258a17fc2ff10d111ae1c6861f08d5261633d81a51e9921062058985019e2102506cbe917be16dc5f34a0b9ad601fa503cdc50f69281635a86ab0c9111d620284750815280e420840a93fb079c35146ff973e302c5e686ff182927ee0f081c893ef326439e49f59cda3a3c5f3863117d527ce2d0841e93db2d9c0128b828a332c5428c875293d3139459483aa93cf07740e440559d860152290c6e90a4107d627081f493b3052c6e944a383fa128a219c20d0865273e0148d1a938b134c4e748b7804e390a44fc8b714f1172615085c88daf1b5436b43799dd60de206dc14901b50cee19d84d5053e134c72a829083ef08cc0fb43c383f6297a036c3c300d9075601181d48947128c530435b831e227a051c35b014526ee6a88a22936718a458f4991841a3d1a4bfce151c3e3bda207cc0d177a305c609840f174525de0088d1c92eb124c5f142d783260b5a47ac54d11e925560148f22924730a45e78c2b0fbe2ef21ddcba9181e0eec61244858122121248cccd917c5242e64482ee90ff0a7c6f5478590fe1e1216bc2d7069523f608a80ec916f1e2412989e48a3b147463045959572382c662451d937e16520cac019032a147231bc94b116e250a16bc28505ae0d222cbcc8b08ad158e2cd8562812b025414945958b2a18da1acc59701e907fe1ac81fe88f70fdc23d48318a6e137234fc6b70d3d1ebe09f87ae86ff1ad44184157871a055a1bbc37706fd23d62748cbd0ae1224e119824903ef1e240fb4637912618da331c1e5013632222aac3f50cc61552479c2dd14750e962728b29074923c64b18309060a21b2476c38b01d923565d98bdf17322f742078bda8bfb17f434d405780ae05341e3454f845608a42688f70881f153c043840f1dda29a2249c49312c60c145b948a797f62d0c12b8b9a913b22744bf8d4690af213c42b489994b20a64556489380f615044fe807b0a820f6a444c4e509c2301a442cbb317d20a6c5b148818c4e0bba438c1ed03be05ea42fc5410275217604a8b0c8f6b1ed420548418916377a231c96308c6257a2b1c56309b91f265198439148d1b5e36b86cd13b50d361a686650f911d2e2788e008c9b1af4357864c8cd313c43a546258cca19a43724167871603d40b3862488b31b040f784589063158c28548138d6a204a218cb93187e311461e8cb51b4210c240bcd750c96187c12743418abe0d02409c5630c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x2de2092c05b014e0a54207815907e20ff41fc82cf02ea12f41858124859f0ab42c680a707f20ff402d8f21091a0b3a092c1251709103e0c0832e862f0c5c46743c58b42326218bcc1f0cf230620c0c58d014e0fe41fe805b04be0a8c156826b1e42060419442cf892216b44074181891a16940c083c4854f1184308813f0c7a113a138c21902f1084e60c8b4f01d62db202dcefb014e084c1fc82cf0a6a05ac19181710afe0ff41f8826704e213d41e48205062e016c15381eb081d016e4508c7100b50c5e10980a709ea0b3c2bf803907920814299839307f214d4191858d07fa09c409c8317054e379c1bd431783d60f12167c57f014e084c27a82670072142c2a1832884270ab405383fd00720fe4167831704250f164eb84c917ed0c5e0878137027205c418b8e6505b10b3e01c8747022205cc0b8813907b2073c4508191078a10fa109c57f014e0ff41f8803907f213d414a85650546250c10983230a6a117c0f582ce842700e417a8135026e04340e78213091119261208e4e8907120c41c46218c420542023c0471829191e727824e859f2ef45fb8c13179e0b3c610462797f618c45ff4615928a0c9a300c01b090a0cda286c50509ca27aa285c627122d12ce3d9841e88b7006c3d98806814f029c22d807d1de511ae6028b8d186636dc5e8445b814e09ac015443988b6072203dc07b00f200aa18ac7f91bce0cda053c315092e029a18ace3f055a14340538601014e1634689849105d316b441042c585860cdc3a986bd087108162858e5a8303225c42940a7855e38fc1ed80a7071212cc2868647062a0a8c1568d83073e003c0ef82c50582146c3c640a7855a029c1ed82f51c2234ac3ae8180814f38fc15683db09660c94286864708d613b417a80a713762524410895f12c2256c68c88df10de018c10240a787b6143425983250c8a163417a82e91c22192424080a68a1b0f6c28684b384da0f6a184c00f1b05046e430811b1bee0c2219bcd6f058107fe4b181ff066e1b5c30a87a10f3a1f4c3d684b31d1a247a30acc6b0c2a21a2231c46310dd07fe4b5894112d207fc45a48a1914226424b7c2c505811fc663183b50fe204e204ac1cf1a9e02520dfc1bf07a9252e05780bb041a1eec6ed49458c4e14e24a1c037108a248a324c1d1091a124432442fd97f62d0c5f682fd17351e3e16081e703da1e3a49cc1e703be072249ac653049d1226185848892470b0c3fc82c10d7a1adc6b7810f1d0124766b786a288bf0544360845e922f239c09b8c89021e0bca464c4eb11911ece06c87b292031abc57d48fd8d5a3b0247cc1d1115914e629c832691eb223c22b48ed82d603b20ddc1bb036203b22d2ca9d0b4a32ba473c0111c891f7628683da891320844a4891d12c2081c3ee4181891206022f2ce5f0c1617944d648d999120bca464c083095914366a1850d07a522e67b589648913257c45984890b1a259243dcc9f195e0c9a0c0c94912be1fd418581811435117e0a684570d5a22e2053c949014e257c43787f508be286c4e1895a90db21ac43d835510d91ed63da894a8fbb164c3ee48b98d6a1af41ac48a19e86073a2d2c5a508850cde4b788b912e60cdc4a2478d926a257c48e88df12c21e3441045a59d8e32b208dc11b11ca238c40888d70b26169244bc875119922460138ed8911f1ad435e86c106b103e607c82dc911326e47b789c690471eec6ad481f8cce11fa374c01513e11afe4b1894905f624d2222c14d0889198e675869a8b8b00340768091003516b65b28bf301d62d0a2b8c6271bad129604884a48187004c06143e388160f8c20240bd817a02c4643421f8cea087a297c52d19a114862cd85c4887b1ba4290843c89972ffc5fe867517f11326411881e898f395c78b4449804e111e2a68c94874307b4331423189aa08c2140c3a909921afa10fc4e90996341a099c3db026615040b3c587049104ce73e85c30a7e34940b38249198204cc0b3821f074233940ee85bf0fce106417841338a6e059c3778249120216fc67282811952365c2cd83d3088e04cc50180311b1a1f2400b8d78888f059c124890107a633042cd86ef0aee07742df828119520a5422484571af2005450185ad093e111a224c5db0bce131a223cbe917b223d45d9416782ce10c66c9817c82cf14fc0b38be311e21bc42df8ca708622c5469283d2886323c46de830082cf10c40b389628863349466c853707a60ef44448d0119b2111c28e85ad04920a545f48bd91b0613a4297801107521dec3e684c50ae219b42a38605089210c44a788209113092405f8d82910f00cc6c1487f8032393a42bc59f1cb10bde17b8e9687c70f8c24e44238846257a427c84f10ae223c1a988868c030ffc7a5455f9272157c30044c79272131a43ac461118921661fd83da80af015c1eb484b87e20f4a423ce510032319a3b3c3c908091c9e0f081ef02fd190639389748c53077c6cf41eb83d6258a300cbe3169a2e2206ec41f01ba37422fdc94f17bd17d61c184dc8ae7189c178455f82c6058459b406580460192297c02300522ce2263cb7f17b22fac6db8bc688ab14bc2ad855f03c5106658a83d2860717ec26385f485ff0fcc20c416791e21bc429b852b10c20bfc66c86010c5232bc65d859f02ce32b2124c45512c638a412442fd8a0a274a17bc2fd10da0bdc43442fd8606) (ReplayFast.packedGroup 6 0x742024c04901c1143624d86a089db1ab42f440b7816e01e409a43fd87fa3b3217cc68d0d0e0be2258c0f7017237541cd449d8cf2185c61a448f985a19dc617448986921ad45028f02847b141411e4483891e149c34c4479835e23b20c2cd8913be190c0c2443f8d5e1adc34d4079998e31a403c843e88bf079c4c08acc887f0f6c71f8dd488770444457442391a2193a0f1c9df0d06078a1e0c04107810b3e5c682cf166d0b662a682c884630b6416d80130461106661d8c37175a313c1668c4c87eb1a9c1fa8c5309ce31421fac4e109c631521f8c6b31c710b2627382c887832bac032405782fa364c68084d100ad0ed66048bb7179617f46034393819210621acc033045d0d1e12b8c3283cb0e6c0f2430192921fd44af42f98afa0d6216bc3bd0f850b164a98423104108260b9802a83cb016c6e6411b84ae2e82053cb3504ae2d7a04dc00f002e0f0202dc2ad00b501b62c380a680b7163402d809b023601b403e81e50c0a358431482a30d45079603e817d0c0a150c69c8d371a4e0a8c1a58f151ada054e76283d880db016c036860d0b0e0fc408d82c50136054c27982a3055e36941fc895914321c8c0e985dd0ba61bac2d0406d82360b142a1809b02a6016c27982a3044636942bf8a1903ca04d409b810b0aaa01b410485ff058508262a18261037d079602d809b0236054c16282a3044628642ee87231e1636942a18f530f1e098412085ff0f2a234c32341538236026c2c3805b09e60794785820907e20ff401c83f912b2181450c87231e0204d409b8f4b0ba6150c2ec8c7102a617fc64c85a0858b181402d420980b6079408d82510136161c279829505460abc01b89590c0a286439181d31e02239c09b862b1b56150c1a386eb1c82005c085824f00da34e402e865104120b5c3da82c503fd082609a819909020fd4639873d018a1034176894d04122fec5f68bb516ca139476d42098f6a082417c42ed97ba2ecc44d870285af2fec5f6850d17350b164a682c5084e0be2162cb9f179a1134172893083ff2f945f184b117bd079602d809b03ca18341f884f305460abc1fc860514321c8c7a58dab068e174c0ff41e580b628642ee811b0c0a150c04d82a3055e0794176826107b5079650c83470c0a150c2ff895909e636ac315872304a224d416288ad11f2079449c83f500da27da162c2c517f614145cd42c582ae2fec5638bec82a7006416b82928237026c02d84f305463a4c157822f1a02003c0be811b071e256450c81d30bba054c0f2893905de25ba0a9c2a300b628641a385dd1e16026c74984f31a0234940be811b0ea618146d288ad17ae0bdc17686a507a5046e02d84f3045e003c74982a30136161c2b2872304960e4c2ee8153068e046c17b889b127d046e6d588551a2a36241808e9d0235026e02d8587014e181404d831f07f23d2c27987230c8a0ec44ac82f50aca0a8c719825f07b20b1424441ff9e42123445687e917f1026e2c387ac80b716342c3805b1a4a07fc2c5805b0306162c6dc405b83fe162c2bf855f063a01f402d822305460abc1da83f107f214d40be86291a4e1bd404d8c63027218fc088834508be11e445685ad18fa120c62543b5855e0a8c11181ff0abe0c7402d807d0b1615fc14a817d0c52349c39383db076a098c299857108761afc21f443b87ea31746b981bb093a1e7421d813883ff161c27681ff0f5b349405344ed83fe0c7c2c3805a83ff1eb436b864f09da07fa3d6c6d71df507fe6dc817d03fd1e866bc83d28b43077425b85a08f3b0fd440f849c8deb08340978c770c6601c40bf46d78a86193a31ec99d107a10944e444f584aa13d22fec2990fbd0d961b28e048ab701ec71f42bd8ab60af21bfc6bd06fd12a601884a88b4b1b842fe4555803215522d0cc4916ee2f1414b8840830306042af8d17030200ac3ee455f830234940c0802b0b16060a0eec8b912bd06060c081dd0abe06040ee82af0c79157e27b8eb31c0216920c0c49703ba3acc0c081d1006e0e24108821c8303077475981d11dd2163437a81810afe00dc63b84f7026e3a8c08788f51102336443c8be2843b31c410e81d0876b13b44f043a18b520e661e0845a83bb07741cc439b84da09ac1ed439987f213dc7008e2307b609b40ffc55f10dd077627b83ff07f20fd42408565052a16342bf80a70546088c2d0821510aa0e6c1cc86d70ea61ab435581db03ba077c1a5809b0742258c25b83b50a6626fc1c983d30f920ecc66c81fe87430e8470d878d84c60f6a2d0c22305460fe4053857f052a13dc1ff83f512c627d44df82630b4221e41d0c3a10ae51e16357891c87830f042594753873639cc1cc41a597e62da40d28c188daf0e6c1cc86af1cfd10fe5eb8b6317ca069421f457b8f0a200c213857a8c7b04d42d246339c1e073a08ac2dd022a0b6a311cf2d0155169624688b28b432f645b18bb316822fac4648bde8837395c65f841a857b0af465f450b9e82182c0a5845c89eb18cc255415389b2188c0a9444d889a2fca25ec0771579113e356888e887f2ecc5b18beb17b22244535440f92c60ed66208c430c6a18e462f418383060f6a18bc8bd119a0bec45f413185ba0b5c16d405780ae05fa092c0370769016e156812500b6103c7a5405b80b6103c79080a707fa16342468131062d103e1fc80a6862f0c5c5f942cf84ae)) (q (ReplayFast.packedGroup 6 0xfec1fb81be8643199c23d847e81b7369403e8ced1ae235e413940af800606b40db80af0f76003406d41f983f238441048d9a8637115c43d86ad1af507e60188d831b22193c0fc427b818222b2092c125068907e66c88a0e83e30abc2e18de30062360a0dac03103470304397417f902637a20b2ce0d0a6607c20a9c07d0a86054c69c404f993e0592001c0030d6607842bb400382fe013c21d81c300061aec35981e907ee0ffc34d8b24809f05fc50e809d009e08e40018aa10d661aec34e838b156629d452c8a7d0cf23aba0bfc09d009e08e415581a2809f07e40da804f02fe000c1f98ab307461aec36281f30d660ff41fd8ec9152232645508675084107e654d81f903de1acc0f086c10aee09ec22b81ea84f7044463380c11ba907e600186b30d8224ea027c6b303c2013a0bfc6c50d6610a42e340039b22000c13689bf03de07840bf8543071a0e242af4003800638cc6c8807d14f21acc1c686c10712194443c40038f1208cc7018d9104e6094415784af071a31ec1c48031154e29d452c8aad00061414270854d02b23a8c1948a970c56175476840039c060a546c88251055e12bc795838d18f61e245538a7513ca29f452c8aad0a0a0104199854d1de21f043e28c970e1e09ec0018068836b01e4402838d07120bdc53c41a39d5607a41c481c106ed02ce46c82f3016629220cac55b00b504961c581db03ce063c0924099806e3c5427d8f010e5e026439a41858346337a0b4c07b0e31052606985ac828f2ea45ca8b5f116e2e7207ac20d00ee01c40b681b51ec902ee106875d1b7612f46954089811225444878351128d0226336890306ae0d7449e4049841a012404480bb137e05e205dc089009202ec634409981120124106864502f602ec0be8e2d1abe07b4277818f071607e439c89590e460d6c304834d08a60f340f6853f00ee321c19f8099083616aa044c20d009202240bd80f5017708341b485531ac602ec64340f5809202243278f3b02f9024604880f4811302240a383691639051e10680490646063c0e48147140a12d44d641479c6602260248089082e051c6ec832106460834716818f11d208ac6908e2909aa1d745028c9306da23cc1638e268113105c0a4820d1296154a024c18f07160834096812f009205cc0b580890b8a0f64024812f060d02260248323063614241b48ac8809304bc096818f0716083402481e3002a142c1ce81690aa202240c289791ada187c16980c90846193c27c84f3081106161c5818f0a160e74024820d025a04bc0f1808918e20da41b287b30aa200540b4843919ce135c1e781950a0e14a43128184832b0e2c0ca8a3b09b2136c26a85dd0bc2193421e858f0811142e21c820d0716063c096812f03c631d428483690492150c26bc64f1a6e34bc0ca4439841a0e2c0c7812d025e078c1418c691bf5078e15f8c64809304bc096818f038a135c28481e3069231ec327864d08720e64024443983860714097812d031e0e2c1068d6f051210e46324049838a1424097820d00920c44643828318d1012603c8629012201220f1c38b0d6e34dc283866503c514260c785e50689135e097812d031e0e2c106807912f231d428484cf1ade1ecc3ba80c91a6e26b2249c07909620cba217c6d9060a1e2a17dc6dd07020bec3098e891965059e2a0851d02ce079402d8f68885314fc2a0838d07120c9c1c4838d092629e2071c04101c62bda20fc079025a030a1f5c26306130c246e843b381d61f643858e68860f09b46c142ef82be2232045c08b12ed0a9e13584b0843b1ab43788538842303042c6804319010596715860703a6176c2cb4095810a295c7058dfe80d71974431406790de258c183894880871634060852709360304203837500722cb40338043025a0e6421740679dca126c060840700720dd4638850b18ee0fc470684f9165a1d1c09b821d1482115c0c5821100ce0f2c158841f1e2d019e4738e951b22094424d80c1080e0dd436d8095165a363c63b83f11c1a04742f5849903320f641d984d7081a0f941df865b0c320fac66c86cb182e258c03582ef0af6311c0338b7480d7097c72b8e1880cf305c14a8067003e01aa033cc17052a019c035cb5916ae2d6c2db89d51309019e0758a87105a1c54384879700ce01ac214803f054e0594415450b8bba142c780443f887e2022178c6e10a6214f433140959dca03041ba849b18ee31c473a858d0a6638342f182b10a86098c13682c705e231ec39c8e2b012917f66008c1d170a30440148ad28a4f0dd429345f583d227ea2f1c37501823b946c8852688bb09b422e41318c3604c204ac0950526083447345d9934a1762122c329048a0cba15ec699057a197432d86e48bb321740e5407397d22d8c0398bd8857b1b2434c40f58bc60af407a43019176382c4ff41d783ae039c0d540f98626085c07c41dd83ba0c022dcc2770b7116f603787ba82d305a4219426589aa134413245798dc613bc34085790b7a1a242fa45d38ba617622f4cbe516fe2d8c5ec8bc70fc62faa11ac235174517661de87330c76107a2e9c3bd0d5e1af4412457f80f237742bf45ad80f200ac07d45a18f420f6a2c5c0790aff00ac07b457d8a9a09ea2b8cdbf1a51157e43c8a788aab1b4c33f45338d5e1a7a22ec26304de04ca02ac2bb00a90a3e6438291051e35bc22e45278936) (q (ReplayFast.packedGroup 6 0x2a843a783f7010e2a2a0cec5df00b5056e15f8a25154e0d3c3c48233071a0b0404e85df02b6067453a817914f226fc17289e502660a6c075881c833b2a041c5838913262c5c54b8ab3020a13ac65a877d0f7a337c74f8ebc82b70b0404e85df144a2a041c48379155a06740ad8993152e3c3c10182011051056e53a8a25058206743c481ef071a05e453c815b05ca22ac43489bf1ab505e61368178858319a450042bf80062a9c5008b0b14ea177c1a78a810f120e341c484f11dd638447008d01155a26fc53c8295053e117427489e505ca296404184ad12660afc40e417983de07841c683891c2226fc0bc8324857f081c14dc38d071e0e2448d89330ae224da14cc55b1ba90a3e2638ed2850322b4174427b8bba263a13bc44f0b2d09160208a090c620912123c0b9002d09166aa822c835b173c65a8bc10eee18ac07e81ad0655090e1238518845b095c25542258b6e03ac2ca408785320ccc043857c842f0a740f941ff83a2123402588ce83e719dc27385f883e3189c4e4407f80f601fa0f5c02b17fe2f241738bec83bb067c53e41d39866173c5e841c38386079402d8d16838723bc2c5418399c6060a0dfcb151ba20f520dac4830811066e435886704ee2192072c3af1706137c6d98b8909be18c40728b89075e2e0c318819b09be13dc5c785eb0a360cec5bd89630bee193c2e68b87195a335c1988319075a368c5ae419b89ee2e3c5c086770605022e04582b081cb3a6c5be403f810613a4256854d033a066c00f8f1f192a33e40ea86cf0eee039464b82790b2616ec3ed81d9020200fc21b41ad85c61f2a0d3c1030b9e3bfa021c0431ba9068e00184a8829305243d8409183e602420cbc023136905fe03d83da82a7138414041258b3a35a47b183bd1c9a1ccc22c83e5088a113c2c085371cf1048e26e83e90ac5042e106863281870a6c5ca40b184ae029c5ca84491739023604685c31d0a34944df8537011a1bc46548e85042e08bc680800f016102f62df8e5a816339ec2d040af80723232046ce851dde08b202ac02507521e04396805515e5022601284a7033e0156005812280a71adc4f78558809f3744099404b899612742474017802e012c2e48e0109a6127c02a8d21009e380c3a5826b036e07040d689a5011a000c0188053021e042c20f8d590911014e6b7828f0036396463f800d19260912027c04b002e3804269849f00aa17240db81c1035a070c4d2874b1d66380c001804f0aea193c350810f02420bac6378349032e037c25f88f71e661afc25b81dc809f06dc0d6808d000600c420f81e28097014c0db81c1035a013c00b874b1a42380c0018031011209ac130804b1a96193c5f180b10b7a0afc31f82eb10f1022602980b1002e06dc0d6874b1baa000c04487bb001a0f5a044c01700a6380c75981c1009e00c4780864b17ed014e00b8846809f005c018804f018604e2027c0170e9634847598e0303860704350804f00a6022424b8462811309446ea862b0c9e097c135831f01120bf2029c1c100623c041c2404f816206dc00b874b1a42375400187bb017a16f4254805307ad005e0fc82ab002e0c7433940178ce60304001801703f205c419180af03e2013c1358e1105420abc155829500621cbc3f8812507b610341f985351ec6054c445863702fe30445dd844d0e0505fe2138c7d1029054e5fe8bfb17ee2fe45f98f5d0a0102be0fc801707f60e6a027c1f9002e09ac12f8e11044a0a8415782ab12860b0c42c85330c0a0c8c3394017818204d406080af002e07e411282a1055e0aac14a8031034619b439781390032042c08881a702fe013c0a98d3904c63b1419f41538c0e175c6988d7302a505fe7208d6d0c0d054e5fb815303d5013e0d3803103f2030409c801918ca086411282ab05421cbc0928017055e18dc02783fb07e607fc0bf81530d7d013e0d3803103f2030409c801918ca086415582a10e5e049431b81f1111618a411280af0222013c63182af052a0f6c28d8f6d0a860bac2d081b507ee1afc0ff41b5881a100464c82ed090216446858826834f01f40fc41a3818202bc00b81f9006218143978c630e4635b4127807d1a71064e27485ee815f030415582a1015e06d40928bc9176a07c404e811d127e20844a4896111660cd436e8e8b040e069a0b2c6d712c502be01881a305420aac09282ab055e24fc4a4835506a62594459806b83861a8200bc2a11b4a0acc0fc822504a20aac14a8031015e248c4e287f905860cdc57e85db03a6136400b810d06420fb40358bb517e22e6c3ab874d0e8a2cbc5f785970a2101ae0578afd138a0a846d281f9044a00c419b810d0ff2136449185db06420fb418a81f1055e0aac14a816500d609ea0b2c031066e04343fc84d91246176c19082c103be005c16185910b962bf418a8e471b4a181433685330902070c09a888b092a036c31b88d5104e342c21386e7147a0d12057c1f90542089415782ab04c6098433982431b4a094401880af02721cbc0888193037e18ac64f8d7100d622b45e48bfd176a2fec5fa8bef0a9a13842ea85031c962b62035c00319d605942d283f70b4601aa0dfc0af006204e412181110e5e064c72383290c521a8c2d385330c4206fa1a2c4e11992355c2a3854b07da2ee219fcbc917fa2ed45fd8bf517de15342708568865322b435f8bd6837f) (ReplayFast.packedGroup 6 0x269c20e80df0b5212044e083dd030e028c48a80870ee21da42398de51305021e079898c804b03540508045004a021c21280cd134e2572066c0cf132d021e06789bc804b1db43df87710ed21cec3b5812b00f2023c0c38655090e372c74184b907ba107431e86cd004a26244cd838106be36742088e670f72183c29140258856121c0fd8425130e36641af81a90d5a1ea46f781d7004a041469884a3010e05044ca40a19b5a125c03c8159101e20fc41d80cf106e085441484c9014201e441f80cd101d033e2458534819b01e406740a1890e19540c381fd0ee21db439d87690f7e06a40d58dcb08e21554082856b086901166d6849700f20284407883f1076206c0688593019a085429a88290992120424581fd148a20dc3b8876b09461ea46f7873b19de15ac0d482b70572009408080450a7502860958dad092e023c10a85351b32120424586cb01a6028446688cb117e22a446788c7084a081c2c9865511860bec2e988bd118a25f430888a30f720c1464840a181a63664365812b011e02844c689cb125e27344e0842501e203ce2488dc081e3267c2e989b90c22061c0518593018e07ec3b8876b0ed2076467787b90286344432c897b0e0625f423788ff0896147c21740a192ba07ec0698d990d9608640c38655014224ac4c480c706be1ea45228def01460f0c25180eb0ede1dc43b6811d027a1d243b487bf04e205ec6e584711b3a01f417a852311f6096c282825c81a70e041c389248143109432a81fb1b321b2c095808f014224b449389250ba60d7c5228def12521dac2d88f5e81431244063818703f6034c4ce898b0ba637043d48def0786128c4db8771014204040a08769010e372a069c18703f60564069876b01ab29144a440d38b26031c32a8cef0f4e1c043dc8d110fda372c23886110c263b2c02281070f220512068cdad00f220bc41f89a7106e195406885d31069034603c883b1036164c1c38dad107e04ac41e86cd092e203c04786110f721dac10a80cf948a20a2059c0370c16397c08781391e0213541068e631c0102ae05580331cde043c07880cf03be01e42588ac9045e368c268814901a20c94249861f0165034603c86ed1a120cac35680b2815702e400181df006639bc08780d101e2035406981e71baa347c3a580f30155056e05c8e0281e713441dc8cbb1aa5025614a809501e234846ea878c815703c46908d1f09e202aa04ac29501e2025469080ab854e09ca04ac2951c490216042854b1ca5021e04286fc8007000c0438a7902f202545538dd513ca0a540558ab309c6156c02d8aad01e60fec1f78a0115162a4400f822481e7000c6ea855b00b602ac35d838b0d660e2434c80f3115a0dec53e40f381562acc001808714f237542ad805b155a2a8433a8179154e138c14a809513ca07840f481990182073c500829f003e0c0452c40ab81e602ac53e80031baa0e2c0f081e90712156c02d83f10d2e22b2079c003010e29e46ea829502f202544f28aa707f60fe41f78a01155a2a2c00f8a9109c20892055c789010e29e40bc809513ca01040018d2504a237541bc8f2b053e2ab45008a5907662a42043c08702b62892043c003010e2a9c1e789e501e602ac55982f50f120e345858a9b0e4e29d431a816305ca220a0adc087154e03cc08e838d071207bc00183cf03c20bd477140f381560bd42ae40ab810e2a9c0558a9b00060bd43c48233071a0f3c58b889f13ca1c9c53a816305ca34e442d40ab810e2a9c17a8003071a0e241e7872710f1021e1c5838d010e29d475a851b05ea02aa043c51b05ea1acc360865101e6021c28d82f50f1208cc1c683891b222c8c13940f381e61e22043c78905ca021c51240f3859a2aca043c51b05ea07bc35981e1071a1b043288a9b02f618e40b0888280071e241c5838d010e056c53c81770472280453a8003143a0b945128a5901e62acc7958a7d066624c20bbc17715662c5c53a815b0f9e29e20bbca81004e056c53c808709ca1e2427a87c50efe0eaa055c0ab1565056e043851b012a1e240438505150213941c6838913ca010412b89d31d5217ba055c5ed1db902561358e3315dd021e043815b15021e241c581e103d20e341c78aa714fa29647698a8b015637cc755828d05162ab450084db00320a741708a75012a0b9453c8e110309025614e838b071a0e24488891306a60d5404a40ab871e0e2c7698a8b14fa2a043c4829502ee000c5008027010a066c0cc80ab0e261c7407e87830fa22c2c0bc8eb714ea29e455682e50a960f843b086f308d22acc74c8a96833705dc7088a7d02ee1e2453c8b0b120a29d20bbc19b02f206740bc8a79144a07bc0f089e5113e05740bb878913ca010453e8a8107160e24427858d03262ab20cec1ef03c205ec137802a833703042fa4087810e07245538aad03360abc0ce419b944a05e453c81ef071607841c789f913ca05dc0ae819a8393021c0ad8b0b00061e241c5838d154e29f45008a75155a05e42ef8297066629e4172805b1221021e13a815b0aca021c00182b1113a380c5858a7d15661f7c53a4185839222940ee8a24810f021c0bc8aa6810f15940ad81ef071607841c68389154e289453e8a79137e021c4f2817714ea057417b88791d6a0bc4436408784ea159453e8899150213a43c4838b071a0ccc172810312220b2c0c282b10eb2)))) (q (q (ReplayFast.packedGroup 6 0x141288ef30b86000c1288005005601c466782951e7a137c1048f491c663bcc017815900aa017c235803f003a368c30e806302ae1ae407a851306f619b4030810317962f4c5ea82d9176101866b28c09034e2f2a00ec209005638cc79e81591e9211ac01f84df199e3bcc017801d00c2006c07f8d651812301c1da8bcb0cee12d40ab81a680c700ac7a480711de601e46d18e7700c5017e00180051e7a1354128802b1e923bcc02f833d0d7239dc032408997760eb460e4065800600ac79e84d5067a1ae46d180711e923bcc03c806381c210541e8405f80060944002802b00e2333c7798175005e018400d805f02250186001802b00f21214045405f818a01541288005005608247198ef305ea01e402e805f00961c5c35089cb131a20fc24886dd18da03ba02fc251000a00ac02a802f00e23d247198ccf052a3cf426a84d31de6082402f84b51cc20fdc0308a0512f20452030c251000a00ac030849117ee3c740f8406180f219b46d6830b0bf9017e05d815705620a4c1a182d1064e18ac398849117f62e6c5f685051e3a27a202ac251000a00ac0388f3d09aa333c7798e3302ea08240178079062637b402a8cd705b60b7407c83630a260064070839f0d560d2c25a80bb03fe19ac7ad4055800a09447a48e33005608240ac846b04a208240158e331e7a00fc4cc831309be3d240ac805512c6147c3188921046a24da02acc091afe2f5201fc0e5172100767a48e33041207ac5c0400b800600ac03c86008013137c79e40078622373a002c251003a34946998005000e2dbc7598da3096a00cc6908c31114e2efc74882950a9a02b433b81f905920b3a003c005003a09440668e9d1a4a001c0698c30800f001c453801d04a23494699829d1a5a1e043be877b0e5a1c743de87cd00120b3c6c8821701590026044819f0151001e04e8005154a2aa45d3801d04a234946998eef186234b43bb80fd000e2b24167800b177e3334004400b84a208a4008822b09a62b241678e29000a0cec14880ab03a60cc456d4009807e22da003cd2d0ef61f343c0871d0eee325c2748041154a2aa40118295053e2efc3ec83ad0a9a09e422389ff086e0cc432b82b5046e1b3c07f87d50e7e17442e582df17a1001600e82511a4a34cc12b84e50fe61ddc3c0877d0ef6325c38e87bd0f9a001c1678ac91df6364414a8ba9015a0024053800b114e0a7c0678b95028e02c40028a2f0fb20eb413c89ff0b6a03a4390887c801719dc3b084c5099a147c2f8400984a2001c0fc82ce800f00741288d251a661fcc3bd87cd04ae0154056800716be3acc6d184b51a422ea44538b95052a19dc2a68db10a3e15ba003c055015a007412880cd1d3a349469987f30f021c74388877709ca095c06888a71dde2ea4003806300be36dc5cb8009020a031c27f8cad0ce22e52004c02304a2033c21b800b0455001e1288eef17520024067822b00c236dc0328b97000e0cec06181d480c3008c128815900c206b421b8b9700170cec5ca40098046002c00480a5023e0192068c7f30f021c742728023033e04a4446800b1e71015600e82511a4a34cc3f987810e3a1ddc272825709f638a41ac8295014e01545d08105019e229c0cf80a91715033e14a8023053e2e5421b805f1dad015600e825109f60d640538e29052a349469987f30f021c7439684e504ae176c679815f00aa2e9471b8089114d01560d08054819b09641298ba6818f046c611401d96a2094459d82551d3a03345aa8e291a4a00740368b52803b2d4412880cd16aa3a4401980a71c520a5400e8d91059e34945a284e51a5a1ddc3c0877b192e1c743e680cf114e0a7c59e88b7075a111c13c8ed713fe07d40fd81a10cae34d4063871e819f09446928b451a5a1e0438e8e29052a13940cf84a70016337a066c25116a234945a285eb019a0b3c06780130066029c06a8b531a5a03443bd84cd0b96173c2e687cd167e2d2c16f8331075a2cf427f88a7053a1d8206acb5104a22cec12a81c31d39034e0368dcc81a32d442f580cd059e033c01980a704a22cec6928b4509ca141469687770efa1dec07e837d0e7e1ef43e68b3d0a962d1c0688d4d04560cc456e8b3f0676085c45340d1852a0342067c2511a4a2d14117822909ee0a545a980cf166a0a841558b3d0fc2229a067c25116762d4411784f716a608a414a8d25168a141469687770efa1dec3de87cd019e0df459e80d1853e07cc45340cf84a208a411784f716a634945a28d2d0eee1df43de877b0f9a033c5a58295099a173c3b08b3f114e32b414f8331075a2cf2066c25116a234945a280ad15923bec14a8b5303f2029c69687770efa1dec3de87cd019e2d2c08880cd099a1d843fb88a7146a2d3a067c29516a2138c59d85050b9a0dc459e829f114e19dc2f8851f098903361288b3b16a234945a2802709c614146798631074e0e9419c85670eed02b65aa8347175502ae5cb8b3f04ae2f42051c25f04ca08ba050cde911cd023e0018031002e01e40558137026a06dc09040878b3a1d9406e40458afe016a012cce5042a0284022812b1b5a125c01288cd119622fc46786cd084a081c46185351b323d3c4d384810d5a23144638611010e0e5c1828317015a228a043c8cf0caa22fc1c0808f0ed61ee42d884911be1009605080451b5a125c012898d13961b74212899f0a6a) (ReplayFast.packedGroup 6 0x92406886f10dde1ab428e813307a6320c02c80d304fe09f415d80d7018202fc110890b0ffa031206bc541005604cc0698bc301a21bbc1e98c830de2147406b80db8f3e23c42fd40d7849209f43fd40d38a82034401581330a1e0f4c3558167048633ec29b85e70246110a068c16719a5030e3aa8026816b193c75640ad82ce171a055c59d1c7502962208baf19ad028612b8244813b00dc2368009027102460ca8e0280e7180c27786e301a61482035c24108650156303861f06320154211400b8d26002c34a86931e56102a005cf2b0d2a177427c806b05be0b6c26080190c0e002c203406f87ca1f0a035c36b1ba901562a18e3080a307dc125400b8d161a141db87eb01690026108800900161a443498e031d660742021c16b0865009e54986a8801700241088f0709360272004cee50936009c005805500a23434336819900d6002435080d100860db4118807310f201bc43c8d1f037a06cc26880ad00fa2882039cbd917d62dfc3d58bc6801337540058027012201ac02a80511a1a01cc34686871d663884711823100de003c00485e9049e34e443c4073804e13dc68f81d080d7009c005806b1baa01cc048cce706da290c0e84073804e01ac27b800b00aa01446868eb31c42388c03781d113c6003c009868d01220b7c26d85730ea2205c0338072812312ec03385e880e7014402a825103322f645f58b7f168213ac3638be280d7009c005805500a234343508d6701a2010c1b6837300d6347c33484d500e62f645d98be517d62dfc5f48be70a9a00a410f85b717bd01ce0398de900cd01ce16f814f00ce386c6ad406b833201bc0338072804f002c02a80511a1a3ba43508d6701a201ac1b680431c02089c1b984d51e82009c4ee80a10121009e70084d109e206e40d780ad144201f443c8026813b010c20540918c7e242a005c05500a2126c05280ab001602742cf809100de04b40978857123a09046a6810b1dd2030a048c00b01220272005c0a5041a126c028837504462404005818b025a073204ec0ab014a126c02a8051013a268c06d80d70585036e0288055014a126c055809d0d423534061806f041a385c2ec40c38382101a055c0a5041a126c0c78ce706da0a2407081cd14a21eea04ec0c301f2030c052820d0936015402886bd0d5e1adc480809d038206bc096812f066e35bc12082690156036c4258c5c813b126c480834f01863694052805500a203a4686806f013a0372037c20d0396278c0f3806f11d503e6052805500a21e6c06bc6a3048207b406b807d1045030e052820d0936155c1548d8110ba3ba40e540a5893601540288211014a1abc4d185a3120203840618e470f6e3ba42ec40c380aa029402880c30a863aea061c055014a343443c85a90b3e03a424c8798814b084424d80510186029407c8f3119a103e610880c30b060292070c6610e81030e24d805500a2392411f8d6711fa0db43cd40a58936015402880a50186034637082bc8187343443c80550932118c5f140a5814a01546868499018621e42c480d11231030e0528ed50185029602a849b00a203a435088fd0302150c10d40918b061b8c02880910a5e14b479340918dc610fc0e385c080ab010c1cd8050804716dc011815280a3178c56485e3027603ec07c836d0bc6343402886ad0d5e1b84346868f1b4608a411580110026134c26a829105be33344e88edd110a0cbc29c820d0a9e27f40e540518936178c114801301f20db411584d505be0044269829109a2003c6e68dd5012201444f18d6705e602946d280548123178c69040518bc6373407080fb01f20db42f18d0d0932014432f80ff000a024416188dd11c6236c470818911ad024635a834101220b1a07fc5e311d1014624c80e90bc603e41b680fb0b8e014424d869880a3159434380c300a200143cd88e31022239446d85b911ad01464498517049a1ba402840fb8bc6241a07cc5e31b9a1432035c1c100d503d60b58171034503ce00687ba81e3056c00b40759b6a105a037c07500de0072077c3f903c903b606a87ee81d301ec4244095812a03ea072c3f308ed038624d89a281bb20844b089490f46254a001c00303c50356001855081a7000c2bc40d180060be2067c00308f1033600181ba818f000c2e240c5800620ca061c0030f0d02ee00184ce801b000c00640b18006100a056c003077102ae001839c8153000c1b740a78006082a052c0030ffd022e001812080cb000c076404f9b063494007804e80c7000c22a40618fd2294c20989c080ab368c1148011036900fe00184a505250076001820d0d61002e3248e588013000c1c181f704e500161288005005600bc02a8e5700c201c40058063058612d430e8209005638cc79e803f01fe13447a480091de605b40ac801d02320c6c1e3806480c700140308e331926018a01fc03f171901960ab856d024e1c9439486f90efa0eec1d58b671812300c3f28bec80c709440028061005e01540158071001603fc6678f3d09aa3d2471980091de6082415981590d5e018c1898df71af60b6c6d1861d08d6055c01f81271aca1c946038b6716622eda031c05504a20014030802f005601c40058f3d09a23d2472b83271d4e1cf2013c3f517ce2e645f58bd916c62f1c5f48bb30a0a009c1d485cf0a9a365202ac05500c311d400282511d25017e1df83c480ab)) (q (ReplayFast.packedGroup 6 0x341ec406d838a0704775840680d301a403e806307b101a603e820d19da01f40318f3f04e604b40978d7107423b12031c07d025a04bc106807900d2018c693800301021d2c00b805b00d902061e48a2880db0f9c202406380fa05ac133806280d3150424b8079096e0002031c12d025e1ecc595801c80bb167422d40598a82021a02bcd2500ad01560b880ce80931bc401e4047812a03da022c6291a79010644385c2807b16740568ca8807307f4103880c806300e401883e2807714ac418403382d605c4032402f8f66006c0178c988043081c010402f812e0192014c0c50191008636983950cf9007e1538d2080170fe40364001805234940178b9f003e307c01484f900022e140108f3d17be002c0524021805200cc60d802f173e1414128801f183e13e40008b85182e2a3c5a48021008228246ea87070e2238fc02d87430f8e307411d84e115aa14942d785b50c5618bc39a8cf70c0e2f3460a85cb1dc21cfc1be80cb0a92030c15b402f80022e1412f8261005d00ce0148033079e2d22019c001170a00cc5ef805d01a100ce4d88029805226fc0194029806600045c28c010052007c60f8c171836139427d8f3d17be03742618b9e80670f6c60b8001170a2d240af8c0101f6007c60f803b179a17740198e291b06004c7898331007a2da4600801f183e01140318088807b01cc0c1403b9802305c0008b851692057c0818954806700045c28033060e00be0688bde803f17ac0008b85182e007c01d8d25005e2d2401e830704be306c0508b9e807b305c2f5801f1a4a2f7c31a8164805f26fc7a480b4803f00045c28c17180200a400f802f137e306c3188d3f15d21de45e686fb01d2028c5cf80050955007e60084eb00022e1460b8b4901f2057c51c8db718361ddc3c08bcd192e1c4400f8b9f032e0f045ef83070b6600cc5b48295182e00045c2815f05de3b3c0cf809f182a2fcc65684ff055a0cc45dd857d1839007e60b8b4914721df43d287bd0f021c142788001170a057c6db8bcd09d6098c1ac8d83061203dc007880b1b522f7c0be801505c618d44008877061a0c0c2338a4d05dd00060248bcd00022d2402a84fd1c0200dc1238b69003e3404128808301022e7c0208091183a011c60f84e7007a3a8c0ac80691dbe1c3201ec047183e01245e685cf00aa13f46808251010602045cf8c170dfe0f2460d85050079012602a84fd1c0200dc1238d01008e307c0008091183a305c3978f010012125c79f805919ae182c72f8bf30c42012433b88888107011c60f8c170c6a18c45ef8e111835020602a84fd008e307c60b884517be18d47b68c8480b3043c01b872f1e0228d479f80b280ab011c60f80011692305c6008a3901f21e0460d87111c222f7c0cb80fc808f00045a48091183a305c6c8825100aa306c7088e0917be2e7c0b18041008e064c600404780aa306c7048b9f1c222f7c6c88251182e02645e683c9008d015670182951b22094427d80011692024460e8037182e03846008099179a03c404e8b69182a1754084805517be22545cf804100b230441f78c19010a02040418bbb1bea15845f981a504ee19ec07f83230a6a181400486de81ff04d400484970f25021600f8f590dee0564389862280b3007c270808480ab03c45b4809d0002146c1ec8099012230742708e03052a13ec6c8803705ea09cc02c840d01fe304420e83df1d8a19b402a8e410c0a35b447340ff806e13ec0708c010002146c1ec809d1b220bd41398059182e18e40488c1d07de0efc1f38c190bae39047628da51bea2fcc33d89631d7e259202cc0591ae218840a885150c0d038600083a301f1000660b89bf183603fc5ef80e11b2209441308b9f0202300453787c10e860414000823d05c60b9463d8bcc820b305c07f8bdf01c236441308b9f137e306c0808c0114de1f143bf80911a0e3072080c0e11b2209845cf825101fe2f7c60b809907962f34023c09d18160b9402340e181fe03845ef40ff84d60822070cc17137e306c60f863105ea3212048c091183e03847088bdf182e18d407f854312c5038660b8091183e306c3188c8509ee38041518bbb1d662da414a8efb04a2305c0488c1f0c623bac4228f3d173e2d24282801f045a03843e283f90e36069445d40b5982e306c05a8c1e813b04442ed809c81ff11f4477804481f7094413180fa81fb3db45cf40fb9ce22e7a07cc51b07b503a65ef85eb0a36193c76e40e19802305c69f8631085903465a4815d05ea04740be886e814b2f34081825105ca02945a4802102ba01040688f36814b09bc60d8bcd05ca094460b81610c720c3c3ad875f0e861cac77c823c801709bc135800b081e13ec39a400b805e02946a485dd09f609845cf826f183609ac5ef807b00b6307427080e104f6015400540e1982e300401480dc801734dc2ee800b02623afa052c62b04c22e7c1378c1b0a0a09ac1288c1f014a30542e6803c81bb210c71e8d3e81b724241098818816f02dc0f2805b1ecd02de05b857e81af00546e840d3822e3382068c74301fa17cc73540c5802a14dc79e4015937e00542a08430802b00542a080d10de22f0c01ac8f117c500562a080d10de21bbc3568bc30b3e147406283c9006a0ec412480d3002a21fa069c02b1a06036a01ac0d1178603141e486ef0d5a167c50b80351a063362062c5410056) (q (ReplayFast.packedGroup 6 0x144a440078046109c4af800f092e081c1c8800b134e00243b186d50c562594012800700ce21bc4ad88b312ba00343d7400f842a2522005c42512a5002621285d312a5001e2128497003e00940058009000e22c442685d310e9002e4d389528013255c43985d308c2259a003ca450ee60d7c36e8381090e37bc0048020800b04ac24b8763094221bc459896512ba1ea40738425116625744a984a30ba604fc4ad400392c201040028ce50005001642f8005007e00ac003853f12da002c195800f042a0d8c4d98cd913ae008a005c005000e010a002c53f007e0cbc00880130a7e0014026800a802714fc01f88f080230ec429b803f045d003607587a8801704cc0258040800b001448c40098c5a004a003c033194d000e00080510006013a002c0070a8200540aa80050265001e2a0802b0a6e15040198053002a0554003800b0266005c004400b80e20f340b78ee71cb6081400680ed050e0dfa003c03302fa0f3405e40038082004400585b3000e000c0be40118022002c01985b30b850046003800310e234f41e680408017010400d8007000605f400381250066378400580590a320a7c007400b8022006c00584db0a6e001c05580331bc2339400186d10b3a185400c80a907321b8c05f807507c5002e29b800700063764005401b815600cc6f0800700061b442ce8077008214dc01483cd1a7a3ac4259887107ca00ec00cc32705aa1852008c011079e0102008c007000637640088d3c800f010401986d10a82001c024832e800f00cc2ce87d7000e3d5c29b80330da2167400c8cd908ca1ccc058801d007500662a080330da200d2003c00707920fbc75840078a6e150401986d10b3a026c0158541004e04ca001c003000d00461e480408007006c01986d1007a1bbc37186f10022006400186ab0d5a167404d805d075e0434088810f0c0a13b41a4800b115a037c0168039008100b6302859d00660fec17f80e51bc22c541e480610a72106200dc033007a1bbc3718003011e0f8a00cc0030061004601b802d000e00f437886e30d56167404d801b01b22a0c019859d013600f435586e30de2001c6f0802d003600643c284b3162a004406a8133008a010200dc0030c7e006c0868dea805b00cc01e86e3000e000c00886ef00aa170c02283e2800f00442ce809b00663784016802f007a1bc437786ad0da200042e185370792009c3998d3d1d6207b439b87e7000e011c1f9894e805f00cc6f0859d013604cc0df80150b85004601e86f100661b44008803f065d004601e80330da2167404d816b02e2378401b802f00ae043c06f821d0022170a022c3cf0792011202bc08b005d00b6016807e807314dc01d806f07ca1d9a00fc01f0071015600f82a480a3007c162404f803e0c2a023c01f0f3d008e410801f804615fc05c801e8047013c011807908a2019c02a855b00f6150c0284023853205a402a802304c62f6402a825100f62e645f480e31681008e0278a0d0ab61474486805508a20004128807b0046011c5eb836106ba083c46040558ab60922029c541049101466ea83da80472f645f38be900462d02027c07b01ee0aac6ea817f09e2347c2bf404d99ca00cc6f0802a809700cc6f080150725010e4df8541009d010601985c2807f3784019c1670b0e00cc71183da8067161c6ea40278a1e035c2a2401d89b60f9416b40178e8e000c05740138b6219bc0134011962a0162007c00f0a820c1c27883eb110e004400985b302ce0ac429f85410b7e005c04683270a72007401d828513b1007626d82d30525005e78d82b1065e0cac378839f0fae076c2cc8e5d0b360b4c70c400f9786003c2d985410a3a005c0b380c519a637e4708832f008201d4140400f8b6616143618541110e003a00bc167194d003e15883070022003c2d986e30a8213bc32285bf1e3621447098073014e014472e85dd06ce1852006c07700e2321c7a8400b80be27ca004cd311dce0f2473c40078fce0cb45f140059a4a378c6ea4003801a002c003812d025e125c10680791b2608bc00b8efb1b221344269800910aa000c019814b155e053432780050c81000e005812f000e08bc26a84d31df601e400b8d25001a04b400e8003035e063406982b10526396472b80530811000e0038009025e3bec03c80171a4a04b4106800308120f9c06a8056803b00240978007045e1344096820d155e35dc032801d031a01346324009825e001c11784d11b263494096816b001235dc329801c8013001c6c98005041a04bc096800b001a01e400b8efb045e134c0b5803302e600246c88d25081223fc02581af00aa0f5c04980f28067071406682b11ade00fa006c00b00f2016c005836900f2003400b82b0801b002c0c78007041a0a0c3dd80bb11be364c002400b9592001e03c8069000e03bc0058dd500d2002c096812f02d6001c0d888af001a05cc031820d07ae031c44e8906801704b4097806902d6001c0d888af001a05cc031820d00160ac406383d8800f01a405b800700c6170a003c00d00d2083403680071cca03040e7840704be064414782b0800f01b4006806902d605cc191812d025e125c106807900121814003804b000210843d9803301ea0c440c8845f113a036a003c06902d604b4097820d1ade010c035800680db02dc034400d80d201540d7817300c6083403680930f76) (ReplayFast.packedGroup 0 0x18001000a008c213895e800b008c0038963042a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20912 : (runProg 6 (evenMask 217) (s20912,get4 s20912 0) p20912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have good : Claims4 f s20912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4737 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z6046 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z3012 u106 106)⟩,⟨⟨Z194,Z4988,Z194,Z194⟩,⟨Z1053,(R (R Z6362 u24 24) u88 88),Z1053,Z1053⟩,Z2348,Z3208⟩,⟨⟨(R u1 Z408 1),Z5298,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z6600,Z1404,Z1404⟩,(R u49 Z2596 49),Z3325⟩,⟨⟨(R Z617 u108 108),Z5650,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7084 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u102 Z2791 102),Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4819 u26 26) u42 42) u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z6108,Z810,Z810⟩,⟨Z2038,(R (R (R Z7552 u24 24) u88 88) u108 108),Z2038,Z2038⟩,(R u127 Z3056 127)⟩,⟨⟨Z258,(R (R Z5059 u26 26) u90 90),Z258,Z258⟩,⟨(R u82 Z1108 82),(R (R Z6386 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u63 (R u15 Z2411 15) 63),Z3228⟩,⟨⟨(R Z480 u26 26),(R (R Z5428 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1439,Z6668,Z1439,Z1439⟩,(R Z2668 u36 36),Z3395⟩,⟨⟨Z689,Z5825,Z689,Z689⟩,⟨(R Z1657 u88 88),(R (R Z7314 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z2846 127),Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4890,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z949,(R (R Z6240 u24 24) u88 88),Z949,Z949⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7668 u104 104) u108 108),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3099⟩,⟨⟨(R u102 Z293 102),Z5145,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z6448,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R (R Z2505 u104 104) u108 108),(R u127 Z3259 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z5526 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1482,(R (R Z6794 u24 24) u88 88),Z1482,Z1482⟩,(R u100 Z2692 100),Z3465⟩,⟨⟨Z714,(R (R Z5846 u42 42) u106 106),Z714,Z714⟩,⟨(R u100 Z1798 100),(R (R Z7409 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z2907 u88 88),Z3793⟩⟩,⟨⟨⟨Z149,(R (R Z4930 u42 42) u106 106),Z149,Z149⟩,⟨(R u82 Z999 82),Z6310,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2252,Z7852,Z2252,Z2252⟩,(R u127 Z3154 127)⟩,⟨⟨Z349,(R (R Z5230 u26 26) u90 90),Z349,Z349⟩,⟨(R Z1287 u81 81),Z6540,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2542 49),(R u127 Z3291 127)⟩,⟨⟨Z581,(R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106),Z581,Z581⟩,⟨Z1520,(R (R Z6932 u24 24) u88 88),Z1520,Z1520⟩,(R u113 Z2745 113),Z3587⟩,⟨⟨(R u79 Z745 79),Z5960,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7506 u24 24) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u113 Z2953 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z6062,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1975 102),(R (R Z7530 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨(R u65 Z221 65),Z5008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R (R Z6368 u24 24) u88 88),Z1063,Z1063⟩,Z2364,Z3214⟩,⟨⟨(R u1 Z426 1),(R (R Z5335 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,Z6616,Z1414,Z1414⟩,(R u113 Z2621 113),Z3352⟩,⟨⟨(R u15 Z634 15),(R (R Z5735 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2796 102),Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4852 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z6120,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7559 u24 24) u88 88) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z271 u38 38),(R (R Z5095 u42 42) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1112,(R (R Z6391 u24 24) u88 88),Z1112,Z1112⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3247 63)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5488 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1443 u90 90),(R Z6688 u108 108),(R Z1443 u90 90),(R Z1443 u90 90)⟩,Z2678,Z3417⟩,⟨⟨Z694,Z5833,Z694,Z694⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7318 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u127 Z2852 127),Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4901,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z965 u81 81),Z6264,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2191,(R Z7714 u104 104),Z2191,Z2191⟩,(R Z3118 u108 108)⟩,⟨⟨(R u15 Z309 15),(R (R Z5174 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z6464,Z1235,Z1235⟩,(R u49 Z2514 49),(R u127 Z3263 127)⟩,⟨⟨(R u79 Z543 79),(R (R (R (R Z5535 u26 26) u42 42) u90 90) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1496,Z1496⟩,(R u49 Z2705 49),Z3510⟩,⟨⟨Z718,(R (R Z5850 u42 42) u106 106),Z718,Z718⟩,⟨(R u100 Z1847 100),(R (R Z7490 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2911 u88 88) u104 104),Z3810⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4966 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1006,Z6326,Z1006,Z1006⟩,Z2295,(R u127 Z3165 127)⟩,⟨⟨Z364,Z5236,Z364,Z364⟩,⟨Z1369,Z6556,Z1369,Z1369⟩,(R u49 Z2547 49),(R u127 Z3295 127)⟩,⟨⟨Z593,(R (R Z5573 u26 26) u90 90),Z593,Z593⟩,⟨Z1534,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1534,Z1534⟩,Z2757,Z3613⟩,⟨⟨(R u79 Z749 79),Z5984,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2961,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z6076 u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1980,(R (R (R Z7539 u24 24) u88 88) u104 104),Z1980,Z1980⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5037 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u81 81),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u102 Z2383 102),Z3220⟩,⟨⟨(R u65 Z441 65),Z5340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R Z6632 u104 104),Z1425,Z1425⟩,(R u113 Z2632 113),Z3359⟩,⟨⟨(R u79 Z648 79),Z5748,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,(R (R Z7094 u24 24) u88 88),Z1606,Z1606⟩,Z2806,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z6140,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z7564 u24 24) u88 88),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3085⟩,⟨⟨(R u102 Z282 102),(R (R Z5107 u26 26) u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1126 u88 88),(R (R Z6396 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2465,(R u127 Z3251 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z5509 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1447,Z6710,Z1447,Z1447⟩,Z2682,Z3434⟩,⟨⟨Z704,(R (R Z5838 u42 42) u106 106),Z704,Z704⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7398 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,Z2862,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4910,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,Z6280,Z970,Z970⟩,⟨Z2230,Z7766,Z2230,Z2230⟩,(R Z3122 u108 108)⟩,⟨⟨(R u79 Z331 79),Z5180,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,Z6488,Z1273,Z1273⟩,(R u113 Z2525 113),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5541 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1502,(R (R Z6803 u24 24) u88 88),Z1502,Z1502⟩,(R u113 Z2727 113),Z3524⟩,⟨⟨Z722,Z5854,Z722,Z722⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z7498 u24 24) u88 88),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,(R u49 Z2927 49),Z3817⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4973 u26 26) u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1016,Z6342,Z1016,Z1016⟩,Z2318,Z3185⟩,⟨⟨Z380,Z5286,Z380,Z380⟩,⟨Z1392,Z6568,Z1392,Z1392⟩,(R u113 (R u82 Z2571 82) 113),(R u127 Z3299 127)⟩,⟨⟨Z603,(R (R Z5583 u26 26) u90 90),Z603,Z603⟩,⟨Z1541,(R (R Z6957 u24 24) u88 88),Z1541,Z1541⟩,(R Z2776 u38 38),Z3618⟩,⟨⟨(R u79 Z753 79),Z6000,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1956 102),(R (R Z7514 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2986 u42 42),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4792 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z6090,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z239 65),Z5042,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R (R Z6380 u24 24) u88 88),Z1085,Z1085⟩,Z2390,Z3224⟩,⟨⟨(R u65 Z452 65),Z5414,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,(R Z6648 u104 104),Z1429,Z1429⟩,(R u113 Z2636 113),Z3376⟩,⟨⟨Z671,(R (R Z5819 u42 42) u106 106),Z671,Z671⟩,⟨(R Z1653 u88 88),(R (R Z7308 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2834 127),Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4885 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z6156,Z935,Z935⟩,⟨Z2125,(R Z7614 u104 104),Z2125,Z2125⟩,Z3091⟩,⟨⟨(R u102 Z289 102),(R (R Z5112 u26 26) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1154 u24 24),Z6410,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2479,(R u127 Z3255 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5519 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,Z6736,Z1471,Z1471⟩,Z2686,Z3455⟩,⟨⟨Z709,(R (R Z5842 u42 42) u106 106),Z709,Z709⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7403 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z2883 u24 24),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4923 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R (R Z6294 u24 24) u88 88),Z990,Z990⟩,⟨(R Z2240 u108 108),(R Z7819 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5222 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6522,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2531 113),(R u63 Z3271 63)⟩,⟨⟨Z565,(R (R Z5562 u26 26) u90 90),Z565,Z565⟩,⟨Z1510,(R Z6874 u108 108),Z1510,Z1510⟩,(R u113 Z2738 113),Z3557⟩,⟨⟨(R u15 Z741 15),Z5869,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z7502 u24 24) u88 88),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u113 Z2943 113),Z3830⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4977 u26 26) u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1046 u17 17),(R (R Z6354 u24 24) u88 88),(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2343,Z3196⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5294 u42 42) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1400,(R Z6584 u108 108),Z1400,Z1400⟩,(R u113 Z2575 113),Z3318⟩,⟨⟨(R Z613 u108 108),Z5606,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1548 u90 90),(R (R Z7054 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,Z2781,Z3633⟩,⟨⟨Z758,Z6016,Z758,Z758⟩,⟨(R u102 Z1967 102),(R (R Z7518 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z2990 u26 26) u42 42),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R (R Z6048 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7525 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R Z3013 u90 90)⟩,⟨⟨(R u1 Z200 1),Z4989,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1057,(R (R Z6363 u24 24) u88 88),Z1057,Z1057⟩,Z2351,Z3209⟩,⟨⟨(R u1 Z414 1),(R (R Z5328 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R Z6604 u104 104),Z1411,Z1411⟩,(R u49 Z2597 49),Z3326⟩,⟨⟨(R u15 Z620 15),(R (R Z5692 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7085 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u102 Z2793 102),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4825 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z902 82),Z6112,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2039,(R (R Z7554 u24 24) u88 88),Z2039,Z2039⟩,(R u127 Z3057 127)⟩,⟨⟨Z261,(R (R Z5066 u42 42) u106 106),Z261,Z261⟩,⟨(R u82 Z1109 82),(R (R Z6388 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u63 (R u15 Z2417 15) 63),Z3229⟩,⟨⟨(R Z481 u42 42),(R (R Z5430 u26 26) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1440,Z6672,Z1440,Z1440⟩,(R Z2670 u36 36),Z3397⟩,⟨⟨Z690,Z5828,Z690,Z690⟩,⟨Z1712,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1712,Z1712⟩,(R u127 Z2847 127),Z3726⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4892,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z950,Z6248,Z950,Z950⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7670 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3108⟩,⟨⟨Z294,(R (R Z5165 u42 42) u106 106),Z294,Z294⟩,⟨(R Z1177 u88 88),Z6450,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2509 49),(R u127 Z3260 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5528 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z6795 u24 24) u88 88),Z1491,Z1491⟩,(R u100 Z2693 100),Z3498⟩,⟨⟨Z715,(R (R Z5847 u42 42) u106 106),Z715,Z715⟩,⟨(R u100 Z1799 100),(R (R Z7410 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2908 u88 88) u104 104),Z3794⟩⟩,⟨⟨⟨Z158,Z4935,Z158,Z158⟩,⟨(R u82 Z1000 82),Z6312,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2261,(R u127 Z3162 127)⟩,⟨⟨Z353,(R (R Z5231 u26 26) u90 90),Z353,Z353⟩,⟨Z1341,(R Z6544 u104 104),Z1341,Z1341⟩,(R u49 Z2543 49),(R u127 Z3292 127)⟩,⟨⟨Z585,(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),Z585,Z585⟩,⟨Z1528,(R (R Z6947 u24 24) u88 88),Z1528,Z1528⟩,Z2750,Z3589⟩,⟨⟨(R u79 Z746 79),Z5968,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2955 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z6064,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨(R u65 Z225 65),Z5009,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u81 81),(R (R Z6370 u24 24) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u102 Z2376 102),Z3216⟩,⟨⟨(R u65 Z434 65),(R (R Z5336 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1415 u26 26),Z6622,(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u113 Z2622 113),Z3353⟩,⟨⟨(R u79 Z645 79),(R (R Z5736 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u102 Z2798 102),Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z6124,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2083,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2083,Z2083⟩,Z3071⟩,⟨⟨(R Z272 u38 38),(R (R Z5102 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1119 82),(R (R Z6392 u24 24) u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3248 127)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5491 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1444 u90 90),Z6696,(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u100 Z2679 100),Z3418⟩,⟨⟨Z695,Z5834,Z695,Z695⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R Z7319 u24 24) u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,Z2855,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4902,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z966 u81 81),(R Z6268 u104 104),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2193,(R Z7723 u108 108),Z2193,Z2193⟩,Z3119⟩,⟨⟨(R u15 Z314 15),(R (R Z5175 u42 42) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6468 u104 104),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,(R u49 Z2515 49),Z3264⟩,⟨⟨(R u79 Z544 79),(R (R Z5538 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R (R Z6800 u24 24) u88 88),Z1497,Z1497⟩,(R u49 Z2706 49),Z3517⟩,⟨⟨Z719,(R (R Z5851 u42 42) u106 106),Z719,Z719⟩,⟨(R u100 Z1848 100),(R (R Z7491 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2912,Z3811⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4967 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z1010 82),Z6328,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2300,(R u127 Z3166 127)⟩,⟨⟨Z366,Z5245,Z366,Z366⟩,⟨Z1388,Z6562,Z1388,Z1388⟩,(R u49 Z2549 49),(R u127 Z3296 127)⟩,⟨⟨Z594,(R (R Z5576 u26 26) u90 90),Z594,Z594⟩,⟨Z1535,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1535,Z1535⟩,Z2768,Z3614⟩,⟨⟨(R u79 Z750 79),Z5986,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R Z7511 u24 24) u88 88),Z1911,Z1911⟩,Z2965,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z6080,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2001,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2001,Z2001⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5039 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2384,Z3221⟩,⟨⟨(R u65 Z446 65),Z5341,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,(R (R Z6636 u104 104) u108 108),Z1426,Z1426⟩,(R u113 Z2633 113),Z3372⟩,⟨⟨(R u79 Z656 79),Z5750,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z7111 u104 104),Z1629,Z1629⟩,(R u63 Z2815 63),Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4882,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z917,(R Z6144 u104 104),Z917,Z917⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z7565 u24 24) u88 88),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3086⟩,⟨⟨Z285,(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),Z285,Z285⟩,⟨Z1129,(R (R Z6398 u24 24) u88 88),Z1129,Z1129⟩,Z2475,(R u127 Z3252 127)⟩,⟨⟨(R Z507 u106 106),(R (R Z5510 u26 26) u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1452,Z6712,Z1452,Z1452⟩,(R u100 Z2683 100),Z3437⟩,⟨⟨Z705,(R (R Z5839 u42 42) u106 106),Z705,Z705⟩,⟨Z1765,(R (R Z7399 u24 24) u88 88),Z1765,Z1765⟩,Z2865,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4914 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z978,Z6284,Z978,Z978⟩,⟨(R Z2236 u108 108),Z7767,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u79 Z334 79),Z5187,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,Z6492,Z1274,Z1274⟩,(R u113 Z2526 113),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5559 u26 26) u42 42) u90 90) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z6804 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2731 113),Z3536⟩,⟨⟨Z723,Z5855,Z723,Z723⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z7499 u24 24) u88 88),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,(R u49 Z2929 49),Z3823⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4974 u26 26) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1021 u88 88),Z6348,(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2319,Z3191⟩,⟨⟨(R Z400 u88 88),Z5288,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z6572,Z1393,Z1393⟩,(R u113 Z2572 113),(R u127 Z3300 127)⟩,⟨⟨Z605,(R (R Z5585 u26 26) u90 90),Z605,Z605⟩,⟨Z1542,(R (R Z6958 u24 24) u88 88),Z1542,Z1542⟩,(R Z2777 u38 38),Z3619⟩,⟨⟨(R u79 Z754 79),(R Z6004 u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1957 102),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2987 u26 26),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4806 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z792 79),Z6096,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2025 u104 104),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3049 127)⟩,⟨⟨Z244,Z5047,Z244,Z244⟩,⟨Z1086,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1086,Z1086⟩,(R u102 Z2394 102),Z3225⟩,⟨⟨Z455,(R (R Z5418 u26 26) u90 90),Z455,Z455⟩,⟨Z1430,(R Z6652 u104 104),Z1430,Z1430⟩,Z2647,Z3378⟩,⟨⟨Z676,(R (R Z5820 u42 42) u106 106),Z676,Z676⟩,⟨(R Z1654 u88 88),(R (R Z7309 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2837 127),Z3703⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4886 u42 42) u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z940 u17 17),Z6164,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2128,Z7639,Z2128,Z2128⟩,Z3093⟩,⟨⟨Z290,(R (R Z5114 u26 26) u90 90),Z290,Z290⟩,⟨Z1167,Z6412,Z1167,Z1167⟩,(R (R Z2501 u104 104) u108 108),(R u127 Z3256 127)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5520 u26 26) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1478,(R (R Z6765 u24 24) u88 88),Z1478,Z1478⟩,(R u100 Z2687 100),Z3456⟩,⟨⟨Z710,(R (R Z5843 u42 42) u106 106),Z710,Z710⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R (R Z7404 u24 24) u88 88) u104 104),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R Z2884 u24 24),Z3767⟩⟩,⟨⟨⟨Z139,Z4924,Z139,Z139⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z6296 u24 24) u88 88),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2241,(R (R Z7824 u104 104) u108 108),Z2241,Z2241⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5223 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6528,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2534 113),(R u63 Z3272 63)⟩,⟨⟨Z577,(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),Z577,Z577⟩,⟨Z1514,(R Z6875 u108 108),Z1514,Z1514⟩,(R u113 Z2739 113),Z3581⟩,⟨⟨(R u79 Z742 79),Z5870,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z7503 u24 24) u88 88),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,(R u113 Z2946 113),Z3831⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4978 u26 26) u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1048 u17 17),(R (R Z6356 u24 24) u88 88),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2344,Z3197⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5295 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1401,Z6588,Z1401,Z1401⟩,(R u113 (R u82 Z2576 82) 113),Z3320⟩,⟨⟨(R Z614 u108 108),(R (R Z5637 u42 42) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1549 u90 90),(R (R Z7068 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u102 Z2782 102),Z3635⟩,⟨⟨(R u15 Z760 15),Z6024,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1968 102),(R (R Z7519 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z2991 u26 26) u42 42),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4740,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z6054,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7528 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨(R u1 Z201 1),Z4991,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1058,(R (R Z6364 u24 24) u88 88),Z1058,Z1058⟩,Z2352,Z3210⟩,⟨⟨(R u1 Z415 1),(R (R Z5329 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z6608,Z1412,Z1412⟩,(R u49 Z2598 49),Z3328⟩,⟨⟨(R u15 Z621 15),Z5700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2794,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z903 82),(R (R Z6114 u24 24) u88 88),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2040,(R (R Z7555 u24 24) u88 88),Z2040,Z2040⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z5074 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,(R (R Z6389 u24 24) u88 88),Z1110,Z1110⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3235 63)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5457 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1441 u90 90),(R Z6676 u108 108),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R Z2671 u36 36),Z3412⟩,⟨⟨Z691,Z5829,Z691,Z691⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R Z7316 u24 24) u88 88),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2849 127),Z3729⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4899,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z951,Z6256,Z951,Z951⟩,⟨(R Z2135 u97 97),(R Z7672 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3112⟩,⟨⟨Z300,(R (R Z5172 u42 42) u106 106),Z300,Z300⟩,⟨(R Z1179 u88 88),Z6456,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2510 49),(R u127 Z3261 127)⟩,⟨⟨Z536,(R (R Z5529 u26 26) u90 90),Z536,Z536⟩,⟨Z1494,(R (R Z6796 u24 24) u88 88),Z1494,Z1494⟩,Z2695,Z3500⟩,⟨⟨Z716,(R (R Z5848 u42 42) u106 106),Z716,Z716⟩,⟨(R u100 Z1800 100),(R Z7470 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2909 u88 88) u104 104),Z3799⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4938 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1004,Z6320,Z1004,Z1004⟩,(R (R Z2263 u36 36) u42 42),(R u127 Z3163 127)⟩,⟨⟨Z354,(R (R Z5232 u26 26) u90 90),Z354,Z354⟩,⟨Z1343,Z6548,Z1343,Z1343⟩,(R u49 Z2544 49),(R u127 Z3293 127)⟩,⟨⟨Z588,(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),Z588,Z588⟩,⟨Z1529,(R (R Z6948 u24 24) u88 88),Z1529,Z1529⟩,Z2753,Z3591⟩,⟨⟨(R u79 Z747 79),(R (R Z5974 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R (R Z7508 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2956 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4754 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z785 79),Z6068,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,(R (R (R Z7534 u24 24) u88 88) u108 108),Z1977,Z1977⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z226 65),Z5010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u81 81),(R (R Z6372 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2377,Z3218⟩,⟨⟨(R u65 Z437 65),(R (R Z5337 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1417 u26 26),Z6624,(R Z1417 u26 26),(R Z1417 u26 26)⟩,(R u113 Z2623 113),Z3355⟩,⟨⟨(R u79 Z646 79),(R (R Z5737 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7092 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2799 102),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4857,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z6132,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2096,(R (R Z7562 u24 24) u88 88),Z2096,Z2096⟩,Z3074⟩,⟨⟨(R Z273 u38 38),(R (R Z5103 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u82 Z1120 82),(R (R Z6394 u24 24) u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3249 127)⟩,⟨⟨Z486,(R (R Z5492 u42 42) u106 106),Z486,Z486⟩,⟨Z1445,Z6700,Z1445,Z1445⟩,Z2680,Z3420⟩,⟨⟨Z702,Z5835,Z702,Z702⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z7349,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,Z2859,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4907 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z967 u81 81),Z6272,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2212,Z7727,Z2212,Z2212⟩,(R Z3120 u108 108)⟩,⟨⟨(R u15 Z320 15),(R (R Z5176 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6474 u108 108),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2518 49),(R u63 Z3265 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5539 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R (R (R Z6801 u24 24) u88 88) u108 108),Z1499,Z1499⟩,(R u49 Z2707 49),Z3519⟩,⟨⟨Z720,(R (R Z5852 u42 42) u106 106),Z720,Z720⟩,⟨(R u100 Z1854 100),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u49 Z2920 49),Z3813⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4968 u26 26) u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u82 Z1011 82),(R Z6332 u108 108),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2301,Z3177⟩,⟨⟨(R Z377 u24 24),Z5260,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,Z6564,Z1389,Z1389⟩,(R u113 Z2568 113),(R u127 Z3297 127)⟩,⟨⟨Z599,(R (R Z5577 u26 26) u90 90),Z599,Z599⟩,⟨Z1536,(R (R Z6955 u24 24) u88 88),Z1536,Z1536⟩,(R Z2774 u38 38),Z3615⟩,⟨⟨(R u79 Z751 79),Z5992,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1923 u97 97),(R (R Z7512 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2966,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4777 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),(R Z6084 u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2016,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2016,Z2016⟩,(R u63 Z3036 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5040 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1076,Z1076⟩,(R u102 Z2388 102),Z3222⟩,⟨⟨(R u65 Z449 65),(R (R Z5402 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z6640 u104 104),Z1427,Z1427⟩,(R u113 Z2634 113),Z3373⟩,⟨⟨(R u79 Z658 79),(R (R Z5817 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z7293 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z2824 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4883 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z6148,Z922,Z922⟩,⟨Z2121,(R (R Z7566 u24 24) u88 88),Z2121,Z2121⟩,Z3087⟩,⟨⟨Z287,(R (R Z5109 u26 26) u90 90),Z287,Z287⟩,⟨Z1142,(R (R Z6399 u24 24) u88 88),Z1142,Z1142⟩,Z2477,(R u127 Z3253 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1464,(R (R Z6717 u24 24) u88 88),Z1464,Z1464⟩,Z2684,Z3451⟩,⟨⟨Z707,(R (R Z5840 u42 42) u106 106),Z707,Z707⟩,⟨Z1782,(R (R Z7400 u24 24) u88 88),Z1782,Z1782⟩,Z2870,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4918,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z6288,Z979,Z979⟩,⟨(R Z2237 u108 108),Z7768,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z335 79),Z5191,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,Z6496,Z1277,Z1277⟩,(R u113 Z2527 113),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5560 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R (R Z6805 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2732 113),Z3543⟩,⟨⟨(R u15 Z730 15),Z5863,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7500 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u49 Z2932 49),Z3826⟩⟩,⟨⟨⟨Z181,(R (R Z4975 u26 26) u90 90),Z181,Z181⟩,⟨Z1023,(R (R Z6350 u24 24) u88 88),Z1023,Z1023⟩,Z2326,Z3194⟩,⟨⟨(R Z401 u104 104),(R (R Z5292 u42 42) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R Z6576 u104 104),Z1394,Z1394⟩,(R u113 Z2573 113),Z3316⟩,⟨⟨Z608,Z5604,Z608,Z608⟩,⟨Z1546,(R Z6977 u108 108),Z1546,Z1546⟩,(R Z2778 u38 38),Z3620⟩,⟨⟨(R u79 Z755 79),Z6008,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1958 102),(R (R Z7516 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R (R Z2988 u26 26) u42 42),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4813 u26 26) u90 90),Z35,Z35⟩,⟨(R u79 Z793 79),Z6098,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3050 127)⟩,⟨⟨Z247,Z5052,Z247,Z247⟩,⟨Z1096,(R (R (R Z6383 u24 24) u88 88) u108 108),Z1096,Z1096⟩,(R Z2397 u106 106),Z3226⟩,⟨⟨Z459,(R (R (R (R Z5424 u26 26) u42 42) u90 90) u106 106),Z459,Z459⟩,⟨Z1437,(R Z6656 u108 108),Z1437,Z1437⟩,Z2652,Z3380⟩,⟨⟨Z682,(R (R Z5821 u42 42) u106 106),Z682,Z682⟩,⟨Z1655,(R (R Z7310 u24 24) u88 88),Z1655,Z1655⟩,(R u127 Z2840 127),Z3716⟩⟩,⟨⟨⟨Z88,(R (R Z4887 u42 42) u106 106),Z88,Z88⟩,⟨(R Z941 u17 17),Z6168,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7645 u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3094⟩,⟨⟨(R u102 Z291 102),(R (R Z5120 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1171,Z6428,Z1171,Z1171⟩,(R (R Z2502 u104 104) u108 108),(R u127 Z3257 127)⟩,⟨⟨Z512,(R (R Z5521 u26 26) u90 90),Z512,Z512⟩,⟨Z1479,(R (R Z6779 u24 24) u88 88),Z1479,Z1479⟩,Z2688,Z3458⟩,⟨⟨Z711,(R (R Z5844 u42 42) u106 106),Z711,Z711⟩,⟨(R u100 Z1796 100),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2886,Z3771⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R (R Z996 u18 18) u24 24),Z6304,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2248,(R (R Z7826 u104 104) u108 108),Z2248,Z2248⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5224 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6532,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u63 Z3273 63)⟩,⟨⟨Z579,(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),Z579,Z579⟩,⟨Z1515,(R (R Z6887 u24 24) u88 88),Z1515,Z1515⟩,(R u113 Z2743 113),Z3585⟩,⟨⟨(R u79 Z743 79),(R Z5926 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z7504 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2947 113),Z3832⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4980,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1051,(R (R Z6358 u24 24) u88 88),Z1051,Z1051⟩,Z2345,Z3200⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5296 u42 42) u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1402,Z6594,Z1402,Z1402⟩,(R u113 (R u82 Z2577 82) 113),Z3321⟩,⟨⟨(R Z615 u108 108),Z5643,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1551 u90 90),(R (R Z7082 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u102 Z2787 102),Z3637⟩,⟨⟨(R u15 Z761 15),Z6040,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),(R (R Z7520 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2992,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z6056,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7529 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R u1 Z213 1),Z5001,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1059,(R (R Z6366 u24 24) u88 88),Z1059,Z1059⟩,Z2358,Z3212⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5333 u26 26) u42 42) u90 90) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,(R Z6612 u108 108),Z1413,Z1413⟩,(R u49 Z2610 49),Z3351⟩,⟨⟨(R u15 Z622 15),(R (R Z5725 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7089 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2795 102),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4836,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z906 82),(R (R Z6116 u24 24) u88 88),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2050,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2050,Z2050⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z270 u38 38),Z5087,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1111,(R (R Z6390 u24 24) u88 88),Z1111,Z1111⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3242 63)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5481 u42 42) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1442 u90 90),(R Z6684 u108 108),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R Z2673 u36 36),Z3413⟩,⟨⟨Z692,Z5832,Z692,Z692⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R Z7317 u24 24) u88 88),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2850 127),Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4900,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z964 u81 81),Z6260,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2189,(R Z7680 u108 108),Z2189,Z2189⟩,Z3115⟩,⟨⟨(R u15 Z308 15),(R (R Z5173 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z6460,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2511 49),(R u127 Z3262 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5531 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R (R Z6798 u24 24) u88 88),Z1495,Z1495⟩,Z2700,Z3505⟩,⟨⟨Z717,(R (R Z5849 u42 42) u106 106),Z717,Z717⟩,⟨(R Z1817 u97 97),(R (R Z7489 u24 24) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R Z2910 u88 88) u104 104),Z3800⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4952 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1005,(R Z6324 u104 104),Z1005,Z1005⟩,(R (R Z2268 u36 36) u42 42),(R u127 Z3164 127)⟩,⟨⟨Z357,(R (R Z5234 u26 26) u90 90),Z357,Z357⟩,⟨Z1349,(R Z6552 u108 108),Z1349,Z1349⟩,(R u49 Z2546 49),(R u127 Z3294 127)⟩,⟨⟨Z590,(R (R Z5572 u26 26) u90 90),Z590,Z590⟩,⟨Z1530,(R (R Z6949 u24 24) u88 88),Z1530,Z1530⟩,Z2755,Z3595⟩,⟨⟨(R u79 Z748 79),(R (R Z5976 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R (R Z7509 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2958 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z6072,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R (R Z7537 u24 24) u88 88),Z1978,Z1978⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z227 65),Z5011,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u81 81),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u102 Z2382 102),Z3219⟩,⟨⟨(R u65 Z440 65),(R (R Z5339 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1418 u26 26),Z6628,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2624 113),Z3357⟩,⟨⟨(R u79 Z647 79),Z5738,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7093 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2801,Z3663⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4876 u42 42) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6136,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z2105 u33 33) u42 42),(R (R Z7563 u24 24) u88 88),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3079⟩,⟨⟨Z281,(R (R Z5104 u26 26) u90 90),Z281,Z281⟩,⟨(R u82 Z1121 82),(R (R Z6395 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3250 127)⟩,⟨⟨Z496,(R (R Z5493 u42 42) u106 106),Z496,Z496⟩,⟨(R Z1446 u90 90),Z6702,(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u100 Z2681 100),Z3425⟩,⟨⟨Z703,Z5836,Z703,Z703⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z7363 u104 104),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,Z2860,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4909,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),(R Z6276 u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2214,Z7729,Z2214,Z2214⟩,(R Z3121 u108 108)⟩,⟨⟨(R u79 Z328 79),(R (R Z5177 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6476 u108 108),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5540 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z6802 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2719 49),Z3521⟩,⟨⟨Z721,Z5853,Z721,Z721⟩,⟨(R u100 Z1860 100),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u49 Z2921 49),Z3816⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106),Z175,Z175⟩,⟨(R u82 Z1012 82),Z6336,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2317,Z3182⟩,⟨⟨(R Z378 u24 24),Z5266,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,Z6566,Z1390,Z1390⟩,(R u113 Z2569 113),(R u127 Z3298 127)⟩,⟨⟨Z602,(R (R Z5581 u26 26) u90 90),Z602,Z602⟩,⟨Z1540,(R (R Z6956 u24 24) u88 88),Z1540,Z1540⟩,Z2775,Z3616⟩,⟨⟨(R u79 Z752 79),Z5996,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1955 102),(R (R Z7513 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2976,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z790 79),Z6088,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2022,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z2022,Z2022⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5041 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R (R Z6378 u24 24) u88 88),Z1084,Z1084⟩,(R u102 Z2389 102),Z3223⟩,⟨⟨(R u65 Z450 65),Z5411,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1428,(R Z6646 u104 104),Z1428,Z1428⟩,(R u113 Z2635 113),Z3375⟩,⟨⟨(R u79 Z660 79),(R (R Z5818 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R (R Z7307 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2826 63),Z3690⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4884 u42 42) u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z924,(R Z6152 u108 108),Z924,Z924⟩,⟨Z2122,Z7584,Z2122,Z2122⟩,Z3089⟩,⟨⟨(R u102 Z288 102),(R (R Z5111 u26 26) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1153 u24 24),(R (R Z6400 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2478,(R u127 Z3254 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5518 u26 26) u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,(R (R Z6734 u24 24) u88 88),Z1470,Z1470⟩,(R u100 Z2685 100),Z3452⟩,⟨⟨Z708,(R (R Z5841 u42 42) u106 106),Z708,Z708⟩,⟨Z1783,(R (R Z7401 u24 24) u88 88),Z1783,Z1783⟩,Z2871,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4920,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z6292,Z980,Z980⟩,⟨(R Z2238 u108 108),(R Z7799 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5208 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,Z6520,Z1280,Z1280⟩,(R u113 Z2530 113),(R u63 Z3270 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5561 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,(R Z6834 u108 108),Z1509,Z1509⟩,(R u113 Z2733 113),Z3553⟩,⟨⟨(R u15 Z732 15),Z5867,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7501 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u113 Z2940 113),Z3829⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4976 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1025,(R (R Z6352 u24 24) u88 88),Z1025,Z1025⟩,Z2342,Z3195⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5293 u42 42) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1399,Z6580,Z1399,Z1399⟩,(R u113 (R u82 Z2574 82) 113),Z3317⟩,⟨⟨Z612,Z5605,Z612,Z612⟩,⟨(R Z1547 u90 90),(R Z7018 u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2779 u38 38),Z3632⟩,⟨⟨(R u79 Z757 79),(R Z6012 u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z2989 u26 26) u42 42),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4815 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z6100,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3051 127)⟩,⟨⟨Z249,Z5054,Z249,Z249⟩,⟨(R u82 Z1107 82),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z2401,Z3227⟩,⟨⟨Z460,(R (R Z5427 u26 26) u90 90),Z460,Z460⟩,⟨Z1438,Z6660,Z1438,Z1438⟩,Z2665,Z3393⟩,⟨⟨Z688,(R (R Z5822 u42 42) u106 106),Z688,Z688⟩,⟨(R Z1656 u88 88),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2841 127),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4888 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z948,(R (R Z6238 u24 24) u88 88),Z948,Z948⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7667 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3096⟩,⟨⟨(R u102 Z292 102),(R (R Z5141 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1174,Z6444,Z1174,Z1174⟩,(R Z2504 u104 104),(R u127 Z3258 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R (R Z6793 u24 24) u88 88),Z1481,Z1481⟩,(R u100 Z2690 100),Z3460⟩,⟨⟨Z713,(R (R Z5845 u42 42) u106 106),Z713,Z713⟩,⟨(R u100 Z1797 100),(R (R Z7408 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2906 u104 104),Z3773⟩⟩,⟨⟨⟨Z147,Z4929,Z147,Z147⟩,⟨(R u82 Z998 82),Z6306,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2249,(R Z7831 u104 104),Z2249,Z2249⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5228 u26 26) u42 42) u90 90) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6536,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2541,(R u63 Z3274 63)⟩,⟨⟨Z580,(R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106),Z580,Z580⟩,⟨Z1516,(R (R Z6918 u24 24) u88 88),Z1516,Z1516⟩,(R u113 Z2744 113),Z3586⟩,⟨⟨(R u79 Z744 79),Z5954,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z7505 u24 24) u88 88) u104 104),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u113 Z2952 113),Z3842⟩⟩,⟨⟨⟨Z188,Z4987,Z188,Z188⟩,⟨Z1052,(R (R Z6360 u24 24) u88 88),Z1052,Z1052⟩,Z2347,Z3201⟩,⟨⟨Z406,(R (R Z5297 u42 42) u106 106),Z406,Z406⟩,⟨Z1403,Z6596,Z1403,Z1403⟩,Z2594,Z3324⟩,⟨⟨(R Z616 u108 108),Z5648,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1552 u90 90),(R (R Z7083 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u102 Z2789 102),Z3639⟩,⟨⟨(R u15 Z762 15),Z6042,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1970 102),(R (R Z7521 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3002,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20912 ok20912)
