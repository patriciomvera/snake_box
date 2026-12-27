import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s27092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 7527055294175667142684) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829040082955) (lf 1004406080929234964) (lf 58829040082955) (lf 58829040082955)) (node (lf 7449731119) (lf 7231970430594467725324) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 107215269134376) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 927847081589604392) (lf 11745452199) (lf 11745452199)) (node (lf 663569) (lf 860285396771553322) (lf 663569) (lf 663569)) (node (lf 66528306077785) (lf 9003001981259928535060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 981891933230809140) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 6715425586424339398702) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 122609103142986) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 7305793449980110340134) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 1080983764853276756) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 7969741112153366380552) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 7969939303522319876164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 837759150552727568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 864776895999770652) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 1098983322371915796) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200673872) (lf 1044912086343876620) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 112709673787531) (lf 98960543219756) (lf 112709673787531) (lf 112709673787531)) (node (lf 16107700368) (lf 131948912214056) (lf 16107700368) (lf 16107700368)) (node (lf 51133264076883) (lf 1004410480989077554) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712016089) (lf 7231925407792333471780) (lf 16712016089) (lf 16712016089))) (node (node (lf 10537312389) (lf 918836589504331834) (lf 10537312389) (lf 10537312389)) (node (lf 16711688373) (lf 1116988373153251374) (lf 16711688373) (lf 16711688373)) (node (lf 9224371956382669815962) (lf 134155384815696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 8117414162626811232298) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 79170474672144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 9002857859474782650376) (lf 7047274535) (lf 7047274535)) (node (lf 3457357) (lf 1098989367538090058) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 107212853018652) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058069512) (lf 95660598984744) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14832738501) (lf 122606553006116) (lf 14832738501) (lf 14832738501)) (node (lf 16577880275) (lf 6272640663966070390804) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 117658683621420) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834789) (lf 98961684070444) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 972882535489667132) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 8560172045895129923620) (lf 2105589) (lf 2105589))) (node (node (lf 1777815) (lf 927848738507571264) (lf 1777815) (lf 1777815)) (node (lf 138001260044443) (lf 8855364995867386429492) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1099005867393450088) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 9002902918560800620594) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 837748701165731856) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 1004384090159480844) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 9002956938666584981512) (lf 66528037642281) (lf 66528037642281)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 107212853379100) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 95663149137960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 882810541465698342) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004498612) (lf 9002857866071852417044) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389081661512712200) (lf 927848737299611694) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134702859460787) (lf 1116998268757737516) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 972885284470063172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 6567806593440074252326) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1117004870861127756) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 927847081992372288) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349)) (node (lf 3440943) (lf 972880879511273532) (lf 3440943) (lf 3440943))) (node (node (lf 1319069) (lf 85767544438812) (lf 1319069) (lf 1319069)) (node (lf 7047159879) (lf 1004418175020449804) (lf 7047159879) (lf 7047159879)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1004411578487455764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 8560136003903971360780) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 113262784528424) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 50033618231379) (lf 1004410480452206634) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466164312) (lf 6936723459416915230756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 1116999922052169780) (lf 12013756563) (lf 12013756563)) (node (lf 12282388647) (lf 7600869301964008489006) (lf 12282388647) (lf 12282388647)) (node (lf 12765696388745191309338) (lf 1004423676739420234) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105593) (lf 8560172046994641551398) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1004379691844468744) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 765686708812726280) (lf 1908965) (lf 1908965)) (node (lf 3522881) (lf 9002983993249698086980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 918823943845543952) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 8043699236229295472668) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 860280998322323492) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952553) (lf 8560280119092047478796) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479126669) (lf 102265520603180) (lf 112710479126669) (lf 112710479126669)) (node (lf 63225878470707) (lf 1117012562409111592) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 990896933328093234) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056435) (lf 8560090981101837107236) (lf 2056435) (lf 2056435))) (node (node (lf 5838921751) (lf 102265520816186) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1044957723190165586) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 7969876238833885413418) (lf 3408145) (lf 3408145))) (node (node (lf 8117414155484147122316) (lf 810727101253910544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 105012487913480) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 7969876220142187741192) (lf 15638257863) (lf 15638257863)) (node (lf 3440975) (lf 1044953867785797712) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7231862348606289805445) (lf 878300893853155356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 105557411594280) (lf 58827831877675) (lf 58827831877675)) (node (lf 990904631520952460) (lf 1004421475165995044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 8560054943508725055508) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 131954482479148) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412517) (lf 837769590141796396) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 1044940129527726140) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007229) (lf 9002902910864219226148) (lf 2007229) (lf 2007229))) (node (node (lf 14563844233) (lf 981890282822516800) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150619963546) (lf 1080962874132299828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585317652275527712) (lf 6272523563778688778248) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3178789) (lf 9003056040948131495986) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 1004393985764278284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803301) (lf 6051198665889813790732) (lf 136905372803301) (lf 136905372803301)) (lf 3490139))) (node (node (node (lf 2751602697) (lf 1080971123422527516) (lf 2751602697) (lf 2751602697)) (node (lf 33538124898317) (lf 918833285130780712) (lf 33538124898317) (lf 33538124898317)) (node (lf 663631) (lf 105014501179430) (lf 663631) (lf 663631)) (node (lf 7986667575) (lf 8560172037099036901396) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 963877534318641198) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685058213) (lf 981896874993221676) (lf 12685058213) (lf 12685058213)) (node (lf 9076798001593970114710) (lf 1044942878508122180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 8117333095634495160358) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 981897979403911246) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 927853679062138956) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 8117540273311982485564) (lf 3309875) (lf 3309875))) (node (node (lf 1581217) (lf 783712100156801052) (lf 1581217) (lf 1581217)) (node (lf 7047094341) (lf 1004423672578670604) (lf 7047094341) (lf 7047094341)) (node (lf 16846250187) (lf 7231871351402665394188) (lf 16846250187) (lf 16846250187)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 89619861667856) (lf 1204359) (lf 1204359)) (node (lf 125356406513826) (lf 6863008536317934354460) (lf 125356406513826) (lf 125356406513826)) (node (lf 8043708269824413548682) (lf 122605479264276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 7969876222341210996748) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 117660831105064) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817455) (lf 981896874993221672) (lf 16174817455) (lf 16174817455)) (node (lf 102158438002440724053245970) (lf 972882534281707562) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130793) (lf 9002758795676143108132) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 918841538581725238) (lf 1220629) (lf 1220629)) (node (lf 16577388711) (lf 819750795330633774) (lf 16577388711) (lf 16577388711)) (node (lf 138003407855819) (lf 115461539381328) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952513) (lf 1044926379995037734) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230797) (lf 6641530507245635469328) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 1004392885984198664) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007269) (lf 7969795155348894924808) (lf 2007269) (lf 2007269)) (node (lf 3293509) (lf 972886377069412422) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 89619862028304) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652258) (lf 8043708243428550230044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249052440094493458444) (lf 1004406082002976804) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7852679251) (lf 7231862348601457147924) (lf 7852679251) (lf 7852679251))) (node (node (lf 918813498284261508) (lf 107215269134380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 837765192095219756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 1099000916571226162) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 7969840206738331500580) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 981891933633462330) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 864790090139303988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 1004423677678944344) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 8560280135584721895466) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 783705505637187600) (lf 221207) (lf 221207)) (node (lf 125358017388738) (lf 972882532000006152) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781959) (lf 891787498379329544) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 8560280157574954451026) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4765048839) (lf 878304192388087836) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 117653515894824) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920481182758551566) (lf 1044957720103157796) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13724918087124272316468) (lf 801722102901522452) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706439) (lf 819750800632234030) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 918836583665713196) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 891820491177246788) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056891) (lf 1098968476817162276) (lf 1056891) (lf 1056891))) (node (node (lf 1777825) (lf 1116999922857476160) (lf 1777825) (lf 1777825)) (node (lf 35738222026797) (lf 837769591886659638) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 630578719991365640) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 7969876248729490063420) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 1116971880478834704) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 1004406080392364044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093924) (lf 9002677717688710758412) (lf 136355080093924) (lf 136355080093924)) (lf 3440993))) (node (node (node (lf 1138699) (lf 13086588968) (lf 1138699) (lf 1138699)) (node (lf 1351112876580225036) (lf 981883680853491752) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5436465169) (lf 972882534013272102) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 1044916484390387732) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 819754099167117364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443154597) (lf 117653516222508) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 1004413780866187334) (lf 8120901719) (lf 8120901719)) (node (lf 2023615) (lf 801731998506172454) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 1117005968225271886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559221) (lf 981896874993287244) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 738665111048454152) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487))) (node (node (lf 319523) (lf 864776894657429532) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 860277698713649172) (lf 7046995977) (lf 7046995977)) (node (lf 1925325) (lf 8560036924712169029644) (lf 1925325) (lf 1925325)) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 990896931314827284) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723048) (lf 8560181039900245147660) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 80999653353768227677749252) (lf 136350381572136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16107700398) (lf 981897974504865832) (lf 16107700398) (lf 16107700398)) (node (lf 981902380672499858) (lf 1098983323848310826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114409) (lf 7969759141945038684196) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981059645083369476) (lf 1080971125167358006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581239) (lf 927837186387722286) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675210) (lf 122610311200848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 6936777505910978658346) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 8043483056850111528976) (lf 121506840682637) (lf 121506840682637)) (node (lf 2105537) (lf 1004400582565707784) (lf 2105537) (lf 2105537)) (node (lf 16443547813) (lf 846751502105542664) (lf 16443547813) (lf 16443547813)) (node (lf 3244363) (lf 945866977925791818) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 1080953530431176720) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1080949679992766492) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1004411579561197604) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 7969732111551181389844) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 113260637044780) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 837768490630152236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1004413780195098684) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846119099) (lf 7305793448880598712356) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659209) (lf 1116999922454822970) (lf 10134659209) (lf 10134659209)) (node (lf 103916399583387) (lf 8043699249423435006004) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 1044957723861254236) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 9002857882564526833714) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 810727103401459728) (lf 1319063) (lf 1319063)) (node (lf 1026932878448541828) (lf 1044957718224109576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 9003056064037875679324) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 918841536836894748) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 810743593928343592) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 860285396503117862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662517) (lf 7231970434992514236436) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361882121) (lf 878307492130979886) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170917) (lf 927847081589604396) (lf 12148170917) (lf 12148170917)) (node (lf 119311441649815) (lf 107764957970500) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 8560262117887677497380) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 112163272949836) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 9150449853951027707962) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 6051198663690790535176) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 891816085681651772) (lf 3391789) (lf 3391789))) (node (node (lf 270365) (lf 837755296490520604) (lf 270365) (lf 270365)) (node (lf 4765294601) (lf 1004413776973873164) (lf 4765294601) (lf 4765294601)) (node (lf 7449960491) (lf 7231862344203410636812) (lf 7449960491) (lf 7449960491)) (lf 3539297))) (node (node (node (lf 80396297311661228071944203) (lf 100066497314856) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 864793387331960872) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 1044940128051331110) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 9002956945263654748180) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 927840490224205876) (lf 3422773267) (lf 3422773267)) (node (lf 134702322458773) (lf 981902372551442476) (lf 134702322458773) (lf 134702322458773)) (node (lf 991321) (lf 1004423676470984774) (lf 991321) (lf 991321)) (node (lf 9445859000902036996286) (lf 7748479278952925855782) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 119859854393428) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 8855401038958056620110) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (node (lf 3178813) (lf 972885277557784644) (lf 3178813) (lf 3178813))) (node (node (lf 1368227) (lf 1080949679992438812) (lf 1368227) (lf 1368227)) (node (lf 7047159817) (lf 860280997248581652) (lf 7047159817) (lf 7047159817)) (node (lf 131957100675276) (lf 765688907835981836) (lf 131957100675276) (lf 131957100675276)) (lf 3375481))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741763391493) (lf 783712102706954268) (lf 24741763391493) (lf 24741763391493)) (node (lf 58829979639883) (lf 882810540257738772) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 846753701128798220) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 112161125400616) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 105558753935400) (lf 11745452175) (lf 11745452175)) (node (lf 7583965201) (lf 860290894329774122) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943320) (lf 9003056024455457079316) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 6862999539014284247086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 67626206978123) (lf 1004418179181199434) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056881) (lf 882796791798988838) (lf 1056881) (lf 1056881))) (node (node (lf 85837127537679366701088780) (lf 1080981571400237142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1117012562409111636) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 8560235113882099269700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 878304191582781456) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 9150449837458353291292) (lf 30239724199943) (lf 30239724199943)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194345) (lf 8117513225325939146764) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479093899) (lf 107214463729708) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 136347495596072) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1004411580500721714) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360920) (lf 7305712384087305895972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12147990677) (lf 918841538850160698) (lf 12147990677) (lf 12147990677)) (node (lf 2039989) (lf 6863008549512073887796) (lf 2039989) (lf 2039989)) (node (lf 1810525) (lf 972892981051457618) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 8560136020396645777450) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 981863889644093456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 891817738707189768) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 972892974139195472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 89620667007004) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 98959536521256) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 945860936114782244) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 7231871355800711905300) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 119857706909740) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 981883680853491756) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 1004421476776607804) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105565) (lf 9002893903664964468772) (lf 2105565) (lf 2105565))) (node (node (lf 10805747849) (lf 105564055699520) (lf 10805747849) (lf 10805747849)) (node (lf 7010609527555859234970) (lf 9150512901047276126260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 5460866824533992112136) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 1044932977064804402) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 7600977371862391160848) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 860277698176778252) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 8560262102494514708488) (lf 7584161833) (lf 7584161833)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 1116988373152940072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465229) (lf 1004410480183771174) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 882786896194338836) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 95668451049518) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 927853678659469356) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1004421477313478724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 6936741474914936373286) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 113260637093966) (lf 12550643867) (lf 12550643867)) (node (lf 11658630518499585720364) (lf 981890277923520576) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1990885) (lf 8117233999950018412552) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 990895278289190972) (lf 3506479) (lf 3506479))) (node (node (lf 10805813393) (lf 981870486713860124) (lf 10805813393) (lf 10805813393)) (node (lf 5973270537) (lf 972882532268441612) (lf 5973270537) (lf 5973270537)) (node (lf 1925323) (lf 6272640659568023879692) (lf 1925323) (lf 1925323)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 113260637044803) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 7527082315773431414812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 909832138022010900) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 10939433000) (lf 13624500363) (lf 13624500363)) (node (lf 16040452239) (lf 927853678659469352) (lf 16040452239) (lf 16040452239)) (node (lf 47834460741651) (lf 1004411579963850794) (lf 47834460741651) (lf 47834460741651)) (node (lf 13872528070710259417176) (lf 747687703466000420) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 12282388631) (lf 810743596075876398) (lf 12282388631) (lf 12282388631)) (node (lf 121510733439179) (lf 1044957722653294666) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 9002893904764476096550) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186389) (lf 1117024662070427760) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 860268901815189512) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8560054936911655288840) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8560280149878373056580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 918841536031588368) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8855355975473992138780) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 860285396368900132) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974505) (lf 6125057704176870785044) (lf 1974505) (lf 1974505))) (node (node (lf 112710479093893) (lf 102259078152236) (lf 112710479093893) (lf 112710479093893)) (node (lf 92484965266054652776169490) (lf 1117024657037197352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045651) (lf 1004423675128807474) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056427) (lf 9002812838871671652388) (lf 2056427) (lf 2056427))) (node (node (lf 1237139) (lf 107214866645050) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 7084387492795500675124) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 1098993770618060882) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457297) (lf 8560172049193664806954) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 837748699420786704) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 122604673957896) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 8117450172732132589576) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 1044956066809086032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 819744752848519196) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 112155286667304) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 990896932388569124) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 6936777493816350752788) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 136350381572140) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 864791188308672556) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 1044957721713770556) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443482301) (lf 972867685371740196) (lf 16443482301) (lf 16443482301))) (node (node (lf 1777813) (lf 981891934036115520) (lf 1777813) (lf 1777813)) (node (lf 9224227823600260169882) (lf 1116991671688134708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337443753328672) (lf 6936606350433440595976) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227941) (lf 7305793462074738245692) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 8855364976076177129488) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 860280996711710732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 6124985642184786214924) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 1116999920441557020) (lf 9731907719) (lf 9731907719)) (node (lf 33538124849165) (lf 927840484519739432) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 122606687223846) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 981891932828155950) (lf 9731940489) (lf 9731940489)) (node (lf 12685058197) (lf 113255335444524) (lf 12685058197) (lf 12685058197)) (node (lf 1777753) (lf 1044957722250641476) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 8560054953404329705510) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665309) (lf 7896134317226884448332) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 6936714436824497684488) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 8560262131081817030716) (lf 3424565) (lf 3424565))) (node (node (lf 12953329809) (lf 810733698323677212) (lf 12953329809) (lf 12953329809)) (node (lf 5436383241) (lf 1044940126306500620) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 747674509326467084) (lf 16846250155) (lf 16846250155)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 107212047712272) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 7527091322972686172188) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 945860935041040404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 8117450174931155845132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 119857706909736) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 1080976068271767592) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 990896932791222314) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130777) (lf 6936741473815424745508) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801187861) (lf 927848737836482614) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 837765193840148526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 122609640030288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 9002956955159259398182) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 7526974222785304559632) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253865320480) (lf 860278797419986952) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876165) (lf 8560090965708674318344) (lf 1876165) (lf 1876165)) (node (lf 3342661) (lf 990900775847329862) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 107212048072720) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8855364982673246896156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052440094493409292) (lf 882810541331480612) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7852679219) (lf 7305649324896429572116) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379338) (lf 112161125400620) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816619602099) (lf 864786790262095916) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 882810542942093372) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 8117414159328276348964) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 8043645206227906461748) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 1044957723592818776) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 846774591849726002) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 6715425569931664982032) (lf 221199) (lf 221199)) (node (lf 112163408068740) (lf 1004421473286946824) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 9003002015344788996178) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 864780749122306076) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 119852807585832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920481182758518798) (lf 1098983323445657636) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 112434528969722038816768052) (lf 7969795161945964691476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 878301994572759086) (lf 13892968591) (lf 13892968591)) (node (lf 64324987297813) (lf 102260219002924) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1004411581708681284) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 8117513238520078680100) (lf 1056887) (lf 1056887))) (node (node (lf 1777801) (lf 927853684363739212) (lf 1777801) (lf 1777801)) (node (lf 35738222026781) (lf 864791189650931766) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 7969624018563054534664) (lf 942181) (lf 942181)) (node (lf 3522857) (lf 8117450201319434911804) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627507527822) (lf 85764860084252) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436399685) (lf 882810539720867852) (lf 5436399685) (lf 5436399685)) (node (lf 136355549880550) (lf 6125057699778824273932) (lf 136355549880550) (lf 136355549880550)) (lf 3473761))) (node (node (node (lf 2885787659) (lf 95668450738216) (lf 2885787659) (lf 2885787659)) (node (lf 1351112876580175884) (lf 1080962874132037672) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 62127843434513) (lf 1004421475300212774) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 1098959680724140052) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 837768497676632116) (lf 1204243) (lf 1204243)) (node (lf 16443154581) (lf 119852807913516) (lf 16443154581) (lf 16443154581)) (node (lf 729173) (lf 122608834707526) (lf 729173) (lf 729173)) (node (lf 1958111) (lf 9002812839971183280166) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 1117005970372755534) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 981897974504915022) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 7969732104954111623176) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 918820090991181852) (lf 352291) (lf 352291)) (node (lf 7047159889) (lf 1004392886789505044) (lf 7047159889) (lf 7047159889)) (node (lf 1974501) (lf 9002758782482003574796) (lf 1974501) (lf 1974501)) (lf 3309941)))) (node (node (node (node (lf 1597579) (lf 878297594512916496) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 837755298235498524) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 1004423673115541524) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 909804095912099852) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81000834017446539126980612) (lf 95668450738220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16107552912) (lf 1080977167783411752) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 860290894866645042) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114393) (lf 8117333094534983532580) (lf 16712114393) (lf 16712114393))) (node (node (lf 83418980840616371454885892) (lf 1116992774085738550) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688375) (lf 963865983540953134) (lf 16711688375) (lf 16711688375)) (node (lf 8191345281055680184474) (lf 127556167467088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 7231970447087142141994) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 79167790317584) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 860290892048072712) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 7969840191345168711688) (lf 15369543845) (lf 15369543845)) (node (lf 3293515) (lf 972888576092667978) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 1080971122617221136) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 1116978477548601372) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738507) (lf 909832139095752740) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 8117306064141126238228) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 113262784528428) (lf 3154255887) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 864790088797028396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972254741) (lf 105015977574460) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 882795692287361060) (lf 2056437) (lf 2056437))) (node (node (lf 1237141) (lf 918839888039215168) (lf 1237141) (lf 1237141)) (node (lf 138001394393259) (lf 9150503893848021368884) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 1098999268176199772) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 882803388868755506) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 7896017190651223769104) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1044909887320621064) (lf 62129454243881) (lf 62129454243881)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 927831143905607708) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 819750793317302312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 1004400584578973734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 846758099175309332) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035389073414974177288) (lf 918829992434565166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170901) (lf 105558753935404) (lf 12148170901) (lf 12148170901)) (node (lf 118211661586583) (lf 122608700489796) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889000144529899582) (lf 9002983975657512042532) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107144219) (lf 963882483530252364) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 927843783457488954) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 6936642379230459625480) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 7969885255928744820796) (lf 3457325) (lf 3457325))) (node (node (lf 4362346513) (lf 864776894657396764) (lf 4362346513) (lf 4362346513)) (node (lf 5973352519) (lf 105012756348940) (lf 5973352519) (lf 5973352519)) (node (lf 8255266859) (lf 738667310071709708) (lf 8255266859) (lf 8255266859)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 107214597963816) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 102260219002920) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965261) (lf 1044957720237375526) (lf 7583965261) (lf 7583965261)) (node (lf 16577650871) (lf 8117540251321749930004) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 927848737702264884) (lf 5570453523) (lf 5570453523)) (node (lf 9002857884217955877012) (lf 1117010363385823276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 1044943978019749958) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 7969840207837843128358) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 131952334995540) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 9150666037728258162766) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 7231871349203642138632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 990899676335702084) (lf 3277117) (lf 3277117))) (node (node (lf 1400995) (lf 1116978477548273692) (lf 1400995) (lf 1400995)) (node (lf 12101532535098593296392) (lf 860285395295158292) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1957999) (lf 7969759128750899150860) (lf 1957999) (lf 1957999)) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 6715425576528734748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 1004410478975811604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 7969840193544191967244) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 112163272884264) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 981890277923356712) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 1004406082405629994) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259515496) (lf 6272640672762163413028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 1080971125033140276) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 7084360467899201519662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388745191374922) (lf 972888583004946506) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8657969217) (lf 7748515307749944885286) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 1080983768276009050) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1117024657037197396) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 6936741458422261956616) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 9002956971651933814852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 7600977378459460927516) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 860278799299035172) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974511) (lf 8117540246923703418892) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 100066497314860) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 1117010363385823272) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 105015306485810) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 801730898994544676) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 927843788759089210) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2040001) (lf 7084369478396991160372) (lf 2040001) (lf 2040001)) (node (lf 6241869909) (lf 1004421478253002834) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 1080943082922639376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1004411577682149384) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 882780299124572168) (lf 16040927463) (lf 16040927463)) (node (lf 3359055) (lf 1044950569250865232) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 783715955829489692) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 100059182366760) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 1004418176631062564) (lf 13758931085) (lf 13758931085)) (node (lf 16846315731) (lf 7748380189865518874644) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 119859854393388) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 1080962874132037676) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 990896933999181884) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105533) (lf 891802891542118436) (lf 2105533) (lf 2105533))) (node (node (lf 1319061) (lf 107215269298240) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 963869282075836468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241853521) (lf 6051162634893771505672) (lf 6241853521) (lf 6241853521)) (node (lf 3490079) (lf 1098976173398556722) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 918813494458548240) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 1004392886252634124) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032745) (lf 9003001974662858768392) (lf 8121032745) (lf 8121032745)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 981874339434151964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 819754091852234792) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434573) (lf 1004411579695415334) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 7748515297854340235284) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 95663149309998) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 112155823800364) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 990899682979577924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 765703201487142950) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 11658617006051033448476) (lf 9150548936441364922432) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1876163) (lf 8559955857719852957704) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 1044938474622943292) (lf 3162419) (lf 3162419))) (node (node (lf 12953329821) (lf 1080949679992406044) (lf 12953329821) (lf 12953329821)) (node (lf 7047012361) (lf 1004421473555382284) (lf 7047012361) (lf 7047012361)) (node (lf 1925291) (lf 6567788564747913576460) (lf 1925291) (lf 1925291)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 734172510832263184) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 810733700471226396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113813212455051) (lf 1004413777510744084) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 13086916648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 112155823800360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 105014769614890) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710125199448) (lf 7748380198661611896868) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 16577388723) (lf 8043591159733843034158) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139091) (lf 1098989372571549770) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105537) (lf 8560181054193896308774) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230805) (lf 702640709391581200) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047702560) (lf 1004384089891045384) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638241477) (lf 7231925392399170682888) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 9003002007648207601732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 927831143100301328) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 9150503880653881835548) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458639373) (lf 1004400584444756004) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105585) (lf 6567779561946705330196) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 107214866432044) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319406406334308386) (lf 810743593928343596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995624981) (lf 1044957721042681906) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056411) (lf 7231970443788607258660) (lf 2056411) (lf 2056411))) (node (node (lf 1237127) (lf 963872585778118714) (lf 1237127) (lf 1237127)) (node (lf 67623924949035) (lf 837768492375031860) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 1099000918718709842) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490065) (lf 1044928579018293290) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 79170474704912) (lf 270359) (lf 270359)) (node (lf 5704884293) (lf 945860934235734024) (lf 5704884293) (lf 5704884293)) (node (lf 16040911047) (lf 8560172030501967134728) (lf 16040911047) (lf 16040911047)) (node (lf 3490127) (lf 1099005860212703312) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 878301993364799516) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 113254932512808) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 1004423674189283364) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 7231925398996240449556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 136352529055788) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 100061195714604) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 1098983325056270396) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1810621) (lf 990882084149657636) (lf 1810621) (lf 1810621))) (node (node (lf 1319049) (lf 1080969474624847936) (lf 1319049) (lf 1319049)) (node (lf 1548349) (lf 9150566944242804670516) (lf 1548349) (lf 1548349)) (node (lf 1585337443753263136) (lf 7231754255613330292744) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3260709) (lf 7453367414664683094076) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 963849490866536464) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 860285394758287372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 666609716033650700) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375457))) (node (node (node (lf 9731907717) (lf 10939105320) (lf 9731907717) (lf 9731907717)) (node (lf 11068316684945203691532) (lf 98961684070440) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436465169) (lf 945860936248999974) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 9002902902068126203924) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1080971124630487086) (lf 10805715085) (lf 10805715085)) (node (lf 16443220149) (lf 981897974504865836) (lf 16443220149) (lf 16443220149)) (node (lf 5973401685) (lf 1098986074036666436) (lf 5973401685) (lf 5973401685)) (node (lf 2023663) (lf 9002776811174164250662) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 1080977171206242382) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 8855365009061525962828) (lf 12685107381) (lf 12685107381)) (node (lf 1892547) (lf 7231862342004387381256) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 9002983988851651575868) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 819740897712635932) (lf 1335331) (lf 1335331)) (node (lf 7047159877) (lf 1044957718492545036) (lf 7047159877) (lf 7047159877)) (node (lf 15772246187) (lf 7969741114352389636108) (lf 15772246187) (lf 15772246187)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 89619861700624) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 819740899725983772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 1004418175557320724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 8560172032700990390284) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 131952334995496) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174817425) (lf 1117004865827602472) (lf 16174817425) (lf 16174817425)) (node (lf 133605361377491) (lf 1004423674591936554) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018101) (lf 7231889378995314442276) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836931262867980292) (lf 107214598209590) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953510069) (lf 864786791604420654) (lf 12953510069) (lf 12953510069)) (node (lf 138003407855771) (lf 118760074313808) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 8117540261217354580006) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 7600761199080276983824) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581245) (lf 1004393985495842824) (lf 1581245) (lf 1581245)) (node (lf 1876133) (lf 7231970428395444469768) (lf 1876133) (lf 1876133)) (node (lf 3457353) (lf 1044943972181082182) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 963856087936303132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1004410480049553444) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896947) (lf 738671708118220820) (lf 7986896947) (lf 7986896947))) (node (node (lf 918820095354028164) (lf 112155286855724) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6863008549520194945170) (lf 95663149137964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076869) (lf 1004410481660166204) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846250203) (lf 8560136017098110894116) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 9150449850652492824628) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 1098997069152944216) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 7969840214434912895026) (lf 3293461) (lf 3293461))) (node (node (lf 10551816850932691550222) (lf 7527082309176361648144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026932878448541828) (lf 1004423672310235144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959)) (node (lf 3293523) (lf 9003056058540317540434) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10134560903) (lf 878307490923020316) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 131948911886376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 1099000915631702052) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724904574675183108148) (lf 8560090972305744085012) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7600842263877932630150) (lf 837765199141748782) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950764670996) (lf 1116994970222805036) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415315) (lf 909834889686761540) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056879) (lf 9002956954059747770404) (lf 1056879) (lf 1056879))) (node (node (lf 972865490509791368) (lf 927853686511222860) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33539064504365) (lf 7527136375461634375738) (lf 33539064504365) (lf 33539064504365)) (node (lf 827459) (lf 8117197971152999383048) (lf 827459) (lf 827459)) (node (lf 3162411) (lf 8560172059089269456956) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 783712100156768284) (lf 2214830097) (lf 2214830097)) (node (lf 5973270597) (lf 1004410478438940684) (lf 5973270597) (lf 5973270597)) (node (lf 136355549880548) (lf 6272631652368769122316) (lf 136355549880548) (lf 136355549880548)) (lf 3490145))) (node (node (node (lf 5033271307) (lf 107214061027368) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 1116991671687872552) (lf 1433647) (lf 1433647)) (node (lf 663629) (lf 990896932522786854) (lf 663629) (lf 663629)) (node (lf 16577880247) (lf 7969939277134040809492) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 131948912214060) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901717) (lf 1004418178912763974) (lf 8120901717) (lf 8120901717)) (node (lf 1958079) (lf 7231970444888118886438) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025429) (lf 117660831105108) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 1117005965339295822) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 909834882237677636) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 85767544471580) (lf 417827) (lf 417827)) (node (lf 5973352457) (lf 860278798225293332) (lf 5973352457) (lf 5973352457)) (node (lf 1974477) (lf 6936741460621285212172) (lf 1974477) (lf 1974477)) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 878300893047848976) (lf 1335443) (lf 1335443)) (node (lf 25841275035655) (lf 9150422815860589019164) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132727140427) (lf 1044940126843371540) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657395039200723024) (lf 8117477196528920117260) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 81000834017453136196747268) (lf 95662008287276) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131954281660560) (lf 117653516222504) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 1004406082942500914) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018089) (lf 8560054952304818077732) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981059645553156100) (lf 864793393975787578) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2039991) (lf 981880382318870574) (lf 2039991) (lf 2039991)) (node (lf 9224371956933029675162) (lf 127558314950736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 846770193803214890) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 810727101253877776) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1004406080123928584) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8117414143935113560072) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 990902974870585418) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 1116999919636250640) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 8855419025868775440412) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 1004413778584485924) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 8560027921910960783380) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 10939433004) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 918833285130780716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 122608163618876) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056413) (lf 7748515306650433257508) (lf 2056413) (lf 2056413))) (node (node (lf 1237129) (lf 918841539252813888) (lf 1237129) (lf 1237129)) (node (lf 102816351084699) (lf 927840484922605620) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 1099000919389798492) (lf 121510666272924) (lf 121510666272924)) (node (lf 3490077) (lf 8560172053591711318066) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 8043591143241168617488) (lf 1564833) (lf 1564833)) (node (lf 5839118407) (lf 1099000913752653832) (lf 5839118407) (lf 5839118407)) (node (lf 62129454227497) (lf 1098953083654373384) (lf 62129454227497) (lf 62129454227497)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 837765192095219752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 860290894061338662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114357) (lf 7969840197942238478356) (lf 16712114357) (lf 16712114357))) (node (node (lf 10035389081661512728588) (lf 918841538044854318) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443154611) (lf 963875879145439276) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164759) (lf 945863686705791044) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105591) (lf 9003001990056021557284) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 981896882039767116) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 981886979388637242) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 8560181066288524214332) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 918820090991149084) (lf 270353) (lf 270353)) (node (lf 7047094343) (lf 122604942393356) (lf 7047094343) (lf 7047094343)) (node (lf 7181262891) (lf 7969732107153134878732) (lf 7181262891) (lf 7181262891)) (lf 3260771))) (node (node (node (lf 10403029131) (lf 102265520603176) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1116994970222805032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436448785) (lf 1098983323579875366) (lf 5436448785) (lf 5436448785)) (node (lf 9150697582724241866934) (lf 9002983966861419020308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 98966985932852) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080983764853276716) (lf 1499191) (lf 1499191)) (node (lf 16644776150) (lf 1044957722384859206) (lf 16644776150) (lf 16644776150)) (node (lf 8658034801) (lf 8117414160427787976742) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 131954482479188) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 981902372551442516) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 7305658325498614562824) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1044942872669454404) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8117333081340843999244) (lf 7584211023) (lf 7584211023)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 6862999529118679597084) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233316286277107722) (lf 891817739512496148) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 8117414146134136815628) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 113260637044776) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 1080969471201902632) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 882810541734133802) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515480) (lf 6567788577942053109796) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161207443) (lf 1116991674574110772) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 7527082325669036064814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696388745191374874) (lf 1004421477716131914) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056833) (lf 8117450189224807006246) (lf 1056833) (lf 1056833))) (node (node (lf 85837127663781805736280076) (lf 1080983770423492698) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 9150666042126304673878) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 7231889363602151653384) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 8560262135479863541828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137479) (lf 918820091528314908) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140421) (lf 1004393987374891044) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194345) (lf 8560262104693537964044) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787525) (lf 100060054863916) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439284424723) (lf 1080983764853276712) (lf 32439284424723) (lf 32439284424723)) (node (lf 48933972369429) (lf 972882534818578482) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255135803) (lf 7969795170742057713700) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 136352328237236) (lf 819754093865517108) (lf 136352328237236) (lf 136352328237236)) (node (lf 6241869901) (lf 1004423677276291154) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 882798990822244394) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 1116971880478474256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 7748515291257270468616) (lf 16577798375) (lf 16577798375)) (node (lf 3408207) (lf 990910671452045392) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 810737553593761820) (lf 13221798021) (lf 13221798021)) (node (lf 32438613270539) (lf 102258474057768) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832738445) (lf 972882533879054372) (lf 14832738445) (lf 14832738445)) (node (lf 16846315699) (lf 9002758786880050085908) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 131952334995500) (lf 11745239183) (lf 11745239183)) (node (lf 29140480991253) (lf 1116991671687872556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1004423675799896124) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 8560181053094384680996) (lf 2007261) (lf 2007261))) (node (node (lf 1220745) (lf 963877535526600768) (lf 1220745) (lf 1220745)) (node (lf 9224227824150620029082) (lf 981883680853753908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337443753328720) (lf 6124949611188743929864) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3522847) (lf 9002983983354093436978) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 8855355968876922372112) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 860278797688422412) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803303) (lf 9003056017858387312648) (lf 136905372803303) (lf 136905372803303)) (lf 3473755))) (node (node (node (lf 1122313) (lf 1080953531236483100) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 837768490630152232) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 909832139229970470) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 107214061338670) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 963882476215304236) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 1004423676336767044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 7969759143044550311974) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 9150666030031676768320) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 1098981670956695612) (lf 3277107) (lf 3277107))) (node (node (lf 1319057) (lf 1116978477548240924) (lf 1319057) (lf 1319057)) (node (lf 5973352517) (lf 990896930777956364) (lf 5973352517) (lf 5973352517)) (node (lf 16040943787) (lf 6936723446222775697420) (lf 16040943787) (lf 16040943787)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1138823) (lf 1138823)) (node (lf 98967120789636) (lf 9150395794262824747036) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058124478226456770) (lf 105013293219860) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 882782498147827724) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 117658683621416) (lf 1155085) (lf 1155085)) (node (lf 12953444497) (lf 963882476215304232) (lf 12953444497) (lf 12953444497)) (node (lf 50033618214931) (lf 122606955659306) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130805) (lf 7969741127546529169444) (lf 16712130805) (lf 16712130805))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 9150395804158429397038) (lf 12282290327) (lf 12282290327)) (node (lf 121510733439131) (lf 1099000918181838922) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018097) (lf 972868784883367974) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186381) (lf 702640709660016656) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441222253865320508) (lf 860277697908342792) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15638241445) (lf 801715505831755784) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 9003056050843736145988) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 927848735286345744) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 927827290783072284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344237589254090412032012) (lf 860290893927120932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 6936714443421567451156) (lf 1990771) (lf 1990771))) (node (node (lf 7526974222789667537028) (lf 105564055535660) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92487031301390908245950482) (lf 819750793317302316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 1098983324385181746) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056379) (lf 846766895268331556) (lf 2056379) (lf 2056379))) (node (node (lf 1499287) (lf 981886984287633466) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 9150422829054728552500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 990910678095855704) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522833) (lf 8560262121186212380714) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 6641611572038928285712) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 1004418174752014344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (node (lf 3162451) (lf 9002984000946279481426) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 4764803079) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 5637505064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43435743043599) (lf 1044940127917113380) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 7305712375291212873748) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 864793387331960876) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713788950) (lf 1099000917242314812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058959936684220) (lf 1044925280483409956) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14563942537) (lf 1080971125838446656) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026805) (lf 9150666023434607001652) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337443484827680) (lf 7305541231908302716936) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3309861) (lf 882808886426894396) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 981863889644453904) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 860290892316508172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582820) (lf 7969660049559096819724) (lf 131957033582820) (lf 131957033582820)) (lf 3408225))) (node (node (node (lf 79174032212100) (lf 4496654376) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351112876580225060) (lf 963869282075574312) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 7583965263) (lf 1004418176765280294) (lf 7583965263) (lf 7583965263)) (node (lf 16712130775) (lf 990873288056635412) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 1116999921649516590) (lf 10805715081) (lf 10805715081)) (node (lf 12148056213) (lf 1080977167783411756) (lf 12148056213) (lf 12148056213)) (node (lf 729175) (lf 1099000917779185732) (lf 729175) (lf 729175)) (node (lf 2023647) (lf 6936777503711955402790) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 963882476215369804) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 7305649318299359805448) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 891820483728162884) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 837755296490553372) (lf 303139) (lf 303139)) (node (lf 5973254153) (lf 1098983321835044876) (lf 5973254153) (lf 5973254153)) (node (lf 1974507) (lf 8117315066942334484492) (lf 1974507) (lf 1974507)) (lf 3178869)))) (node (node (node (node (lf 1204363) (lf 107212047745040) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 7084387479601361141788) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 972882532805312532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 7969885229540465754124) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 42334217805837) (lf 131954482479144) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886327440) (lf 113255335444520) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113218) (lf 1044940128319766570) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641238745) (lf 765702101975515172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 981891933365026870) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499317) (lf 918829987132964910) (lf 1499317) (lf 1499317)) (node (lf 138003407790235) (lf 122610042732624) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 8560262118987189125158) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 702640712344371216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581217) (lf 860285394489851912) (lf 1581217) (lf 1581217)) (node (lf 16443547845) (lf 7305757404690416893960) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 8560262136579375169606) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 981891930814890000) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 981870486714220572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 891817740586237988) (lf 13758980293) (lf 13758980293)) (node (lf 7718199347) (lf 7748371182666264117268) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 112163272884268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8929061901273753084066) (lf 819754091852234796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076821) (lf 1004411581171810364) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250171) (lf 9002857874867945439268) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 918833285667848244) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853197) (lf 1099000919121363032) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 8560136024794692288562) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 7600869285471334072336) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 1044940126038065160) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 972852292208951304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342675) (lf 8560280160873489334360) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208302727) (lf 918823944650850332) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 136347495268392) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 860280998456541222) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114419) (lf 9002812830075578630164) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 864786796906020910) (lf 1187857) (lf 1187857)) (node (lf 12685058227) (lf 918839882200645676) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415303) (lf 1004413780731969604) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007727) (lf 8117540260117842952228) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 112155823800355) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 864793388674187322) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 8559919828922833928200) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 9002893916859104002108) (lf 3375405) (lf 3375405))) (node (node (lf 4362346525) (lf 810733698323644444) (lf 4362346525) (lf 4362346525)) (node (lf 7047012421) (lf 1004411577950584844) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 6936714439023520940044) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 5033517067) (lf 98966985670696) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 1080963973643681832) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 1004423674323501094) (lf 7583965261) (lf 7583965261)) (node (lf 16577781975) (lf 8560235087493820203028) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 918841538447507508) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460773) (lf 136347495596076) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 1004421477447696454) (lf 8120901717) (lf 8120901717)) (node (lf 1827007) (lf 846767994779959334) (lf 1827007) (lf 1827007))) (node (node (lf 33537319477269) (lf 119857706909780) (lf 33537319477269) (lf 33537319477269)) (node (lf 864795044787683484) (lf 8043744299713359953998) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990851) (lf 6272640657369000624136) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 8117477227315245695044) (lf 3506491) (lf 3506491))) (node (node (lf 1351843) (lf 963856087935975452) (lf 1351843) (lf 1351843)) (node (lf 7047094281) (lf 1004393986301149204) (lf 7047094281) (lf 7047094281)) (node (lf 1876173) (lf 7231889365801174908940) (lf 1876173) (lf 1876173)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 878301992559493136) (lf 1597587) (lf 1597587)) (node (lf 30239321546759) (lf 7527136358968959959068) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921869) (lf 1044957719029415956) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323209296) (lf 990868890010124300) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 98966985670700) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281660560) (lf 119852807913512) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 882810542271004722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018073) (lf 6936777502612443775012) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 10537312403) (lf 10537312403)) (node (lf 1581237) (lf 1080959575597416494) (lf 1581237) (lf 1581237)) (node (lf 9224371956933029609626) (lf 134153237332048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457291) (lf 7969840210036866383914) (lf 3457291) (lf 3457291))) (node (node (lf 121508719730829) (lf 918813493921382416) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 882810539452432392) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8560136001704948105224) (lf 7047274567) (lf 7047274567)) (node (lf 3391821) (lf 1044946171204337738) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 89620666974236) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9150666010240467468316) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 105014366961700) (lf 13758980237) (lf 13758980237)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 13086916652) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 927840484519739436) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 1004418178241675324) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056381) (lf 8117450188125295378468) (lf 2056381) (lf 2056381))) (node (node (lf 14563860617) (lf 927847087293972544) (lf 14563860617) (lf 14563860617)) (node (lf 138001260109979) (lf 8043708256622689763380) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1099005865245966440) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 9002893911361545863218) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 9150395787665754980368) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 860268902083624972) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 8117513223126915891208) (lf 8121098345) (lf 8121098345)) (lf 3473751))) (node (node (node (lf 11208417415) (lf 89620667334684) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 864786790262095912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 8560136008302017871892) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035389081661512728584) (lf 927837191689322542) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103915996995733) (lf 981890277923356716) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1004418178778546244) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105583) (lf 9003056033251550101540) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1080976073842098252) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 918839882737614912) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 666607517010395144) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 8117477222917199183932) (lf 3408175) (lf 3408175))) (node (node (lf 532513) (lf 927827290380107804) (lf 532513) (lf 532513)) (node (lf 5436399625) (lf 945860934504169484) (lf 5436399625) (lf 5436399625)) (node (lf 1958123) (lf 8117306059743079727116) (lf 1958123) (lf 1958123)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 105564055535656) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 918839882200645672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925777) (lf 1099000915765919782) (lf 925777) (lf 925777)) (node (lf 2039929) (lf 8560280123490093989908) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 107214463991860) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1117024657037197356) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1099000917913403462) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 8560136018197622521894) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 136352529055828) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1117010363385823316) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 747672310303211528) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 1098986069003206724) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 6862972507520915324956) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 860290892853379092) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 8560054939110678544396) (lf 7584210991) (lf 7584210991)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p27092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1172189c3870625125e1d4849686970e141a54345870a0d121a1c385068508d60fc8234846307e4118423783f208da130c1fb04c10ad60fe82b4857307f415c449f8752127a24cc3a9093108be0fc822e879f0e941e744e98a8213a2273c54109cd13962a084e4857b07f415e42b783fa0ada15dc1fd0575098e0fd826287a30e941e843cd874a0f321e4c3a507910f2e1d283ca88270e9c2094415874e105224ec3a9093913862a084e089c71504271440b8c0a102a290c53f0a41147629f851c8a3714fc28d451f8a7e147a7dfc3a71f7d426e1d2909aa14b165480c50838752420a837c1fb20dd41162cc9044a0cf07dc8334ffb8a823fea0d5c1fd03553f660228fd8846716d411950a382b62d3239ac7cb0e6a0462723c7710f831f5c3e0476f8ffa1dba10ac22f046200142af82149c8b391472342838506020c12f50a1a0c21fca7efc5931fbd427e2f785f30af542760b68ff2a137018c2da83d0a13307f435786a90579032e06780cb00414256006856504253e062b680152061399e383854a9ccb399c25284bd0972399273ac3532129399e73a84b3095e399a73ace75098a3e02782c6ad0a721b3a24dc3a90935391684c8e45098a3c1284cc4b3095e390a84bc35f212b14cc7d95093898a12cc7c147c382da030c0e947bb8dfe3e3424487c30f8a201c40187cd0f76416c0d684cea11f16242e8473f8dfe13d42998d6303b21f640c2878b0e7d3ece0ef908e9f1b057435384890a0d3e2635783449c7738ec75e8e31095a3afa1dbc03b076d3e162a084fc9e2716ac2e8468383b214cc37f905b0d063c2e3e887fb8ffa1fea6b1c1d90a66152a6adcd9f1aae05ec6b24d439ab6358c0bf81811a85358e6b1817b1aa936762d585cc9ab7356c6a5817d1b393a06140825c9b7f166c6df4ad59cd63e242538f8494473a047c684b11f65126e324849a943b2b545118a1d06a227ea723ce471e2612c47855091984634b42588cee8937043424d508f8e0e152c80e839096b325441a9893895ab2d64570835315a90ee602083b8868f0e141a3508d83c207040d2508b82061272844d0812109421e15e802104ae05ac1a4508580ae08d2841c53f0a82125a840c5b30b5e1be2157c1f5055d2d661ac835f16b141fe1d48103093541f635783469c7741f471b84a91c7541f626084b11da5180e3858602a0f70ea424d50798b2a084a7f2c1f90b5608c23aecfe50eb941de05d827ea0eb078c1b7853b20e10d261c28348a0e70e143578348a0e3058c0d3506f8bda022c130424f83e601cc127460b8c1e182c2bd425583e601cc12a4f77885610a420f8f76a0db04c4272506b836e07040aa506983e601dc12a421783ee085a3c8c7cb0f21419e2cd80470429419607b803105a612cc7fe90639fee0462830c7cb0e69083e01f820e842f00fc10b4dc5873610b40be844320221e4c39bc77d0e6d36fe02382129b5736fc6e284af1b553f2e2da8fcaa0bf044c0c2505d8dd61b9c116828ca0b713d42a550598bfe1c7282bc5ff070202ec13e50558bfe1872829c703090a1532822c1f705f24112828c7650e61413e05b87090df141361d285430a820f4234ec6910d3a1be2825c4bd02314126146808501a6104a3b2c8010ec9411e0fb82ef208b010c10a504383ce410606480f0a07f043424f430586fe0c1280bc37b202d08ce0fc8063051208ca81ec081082104ce2a081330042057c0e9503b8efe40e6403875ca06f06f40e780f0830715340c190358f9e1ce64018738a0673f943d240b78d561aa42bd40b38166001c05b503183f208ca817c08108253f2e0fc8fcaa05b06cc06e502b82b61422814c5ff0c3d409e2ff821b04fd116e2a180d308b540960408414a04716242f185f8a043077c80b901f8a9a40763c387d58fae1f5280dc58f203300fc109501783be0e4a80ac6a702ba0cba809c3850d6e180e30186f8876b01141da41ab8c92043415c41a9835206dc0d550118596131407a811aa01f1604105500d83ce03c2805c03d03360492804c6af0df1401e0ce80b4a00b08fc104500383de0b3c132820c8e2f1c5c3f886548287003c003806e8273050c09c81d28887160c01984c5075d0ee622183b8a00318a431186f89fff12cc07b811a9ffb1614169820c9ff719ec09b84e49ff3046c7fbc74d0e671f8c3994ff580820ed27f9c6ad0a393fc62c78210828b05147f7c13b03a53fb635b834481ff01fc140825e81fb03fc07e81d288b7184422d4feb8a86184422f43b387460eca7f4c1fd05ce3f027f3c54308b53f9640387e48f2f20043cb4fe387460ee23d0c7e90f413f661d18fd88eab20043aa4fe18262074a3d9c7170f653f7e22083b88ecf1c5c3b347b183ee0bbc10747998f321fdc3d84fdd8b1e084a7edc3a3076d3f662cb83b88f3707dc107471b8e361e6a7ebc75b0fd21cea109c1f704253f560fb82169fa7040c0924fd181c23f3e3e9872b8fd21caa099c133026a0082096c12d025600827e6c6ad02ca14727e5c0630469102e29f840b08b50e461bd83909f9317fc23d8fc78e0607747e2c54d0e3b1f4c38e87e70c393f0e16d810105713f06080863f05713efe0b0816508293ef60dd81c3034d3eee1f98f54841307bc1044dc98912256a6acc03d024900967dd8d59004a00a46e44d599f7635640168d429f77009c01580311a89) (q (ReplayFast.packedGroup 6 0x2ca682d81a68fcf0754136838305222c3c53a8ac701760374393872b20721f4c2a686d504fa1f9c121824504362cbc59486af20e60d140e3830d0df1442618c8b28a20f02ec06e51058dda0a32881c5e504b93f862a08fe0a203076c04a90e28f2b1e543e950db8242436a87fc245066143f63de84d0a1f742b459d50f9969a14945a550f783be407a858d0b10c3943d602083b2a1c31c1487050f38ea21e4a878cfcf0a9d43be05d824501ba415c876d0390e4d43ae35383ff0a1143a60608452a1cf1ae4290427b83b21214048905304f61f4c0d9872b01b9439627783bd0cd204a426850bd8bfa42f2871c39121860372870d0c70c431fb430e426d84da17d41a68b3b0c422cec136834d141e076429a90df203e2cd41b4829505222b1c59789bf161e025c0ac80bb20ef061c83b80dca1bf11d459d50dd82ba142286dc11f004143660dd81c902a9435e05c80c904fa18045a150d580ae40c2816d02d030d434e2c983b0a1a3059428f50cf80d2037a866c5b5079d432e0d190c9838603c2136c34d169e09b41b98b350e0a077c1c890a38f0e1f5459a81df169e1c14851426d969e0d34507826d166a075c23f900fa16e407a136ca0f169e0d341b48ac7165e0564864826d137e024485b827b83b2403a136c34d14ea09b45a78ac706d22cbc85b81d90e0605642a687cf0faa1ce40c3826704f5432623f8b4e84f71d8c3bb87eb06621b5c1478619161e08ec13d50a982de1ae428f462186e642a459a461b8c421b5430d50c783ae42fe382839084db09b41b990bf167617d459a834d03be1c1c1c887870faa2d3c851c47f21454316122827ca1871cb43c350bf84da0dcc59a8ac706de2cbc1a681df2182091458790bf137e11f485750bf852642fa860c1df0e0e0e443c0826f8eb209ba85fcb3503be2d3c23d90afa03e42b62988b4aa153077c38383910f0e1f5423a90a3a15a153a814c2730eb61e12136ca0f216e09b239dc0391fa909b650781d9069a40a44df873b203e2cd41b4826d158e2cbc5a7809102b2403e8298fd7a06a061a39dca0f205226fc39d8b3b03b20d34238848516862d3c1368b350e0e0e443c3873d158e0a5c04880d3030e102c851426d869a0da41488ac7165e2c3c0488159048a061c7eb826c8e7707641a6847d0126407c59a8369165e05640c3873b0e721cac3e7900f01b940a650781d914ea0d34857901f166a0a541478b4f161e170c38190a9205142be1a6847f169e0a548578b34a03f1c1c80f8390a17b02f422850bb8192102a85cc159030d42de2998b4aa16b020405a50b3830e40d42a647ed8f121fb2858d0a70a9d42be7d990ad89e62d2a02ac05500dd42ae2ca8210a1531534853c7d50fd54226300827ea10f16ac84250778e561cea3d9c7b30f1d41963ed87cca0b705945a6504b8e321f327e8c1dd08fa02547e8854c80ab014c02a81d2a093000c3a15021890a3f448295011836a1b6a807d05301762d3c1488b0ea007037430e872f8e5e1fb27fec60508b93a063ee855c9b8b00e43cd4ad5821a192415d480983fa421a403c5271f911eee33287ba900b07e4844418383b2060a401c3a720911a0e27a86829003399456a47fd804e412a3fbc6ff20b51fc61bd90208f8714fc3e146038d56180a3f4c1f91d011f9e1c090768fc707bc83247e1806637123ebc0311ff91f2e2c290028f9307bc807478b8066404207fc1fb01fd0aae0fa82aa840b07bc102439386f60e4a13ec38104f909460f9825084a707cc1294409873e1022183c37f060d09fe1c0827e880b0e7c202430386fe0c0a13dc38104f5082e0f7820a840f07bc103420d83de0832158c1f505610ab60fa82ac871f0dec1c7438d86f60e321d7c39b075d12461d084908e3f1e2c38f47898f161e223a9c78b0ea51cbe3c5872e836b1f5c0da473d8fae1cf23d1c7d70f451eb63eb87ac8efb1f5c3e4472d8fae1cb23a8c77d0ea11c963be872480071f2c00147238f961c8a3dac7cb0f6901e63f480788fbf1fa43f347ab8fd21eaa3cac7e90f291d6e3f4875a8ed71ff43b547bd8ffa1ef23e2c8030f891e7e401879e8eeb200c3ba475990061d623edc8070fb51c6640387188f73201c3dc47a5900e1e923b9c8070ee51db6403876c8fbb1f8c3f8477b8fc61dea390c7f70e411d1e40087468e27200438947af90021eba36dc8090db51f6e40286da8abb1f742ae47478fb615723a2c7e10ab91d0e3ef855c836b1d140da47418e8606d238fc74703691c663a081b480f31c7c03c40038e32000a38ac71500051c4e3898002865f0df4197433186fa0cc2203c39f080d124e1d08492850707ec1414fdf87463f7a84ec53f2139399e0ef8e669f130e147c443b787460eda7f9c53f1fe542160fc908487730e8c1dc506d8a8241b283ec38520f941d60549074a1170ea4845420f83ee083a829c1dd20a5405e3839016a0d31774834505d819e417281ec3a7207940fe324903ea04b0e9c81244438736110a80ac37d20293fc60fb8ff0a05f0e9c81743b587460ed27fac3a31fe93fb61c28fec9f9b14e47e647b180861ec2146c389051908460fb821088bf150c22f425b83f6096a12fc1fb04bd09760fd825c8a3314fc28c43b187460ec220bc3a7082d10461d38410881f0e9c2074fc383fa3f0a7e0c1fd1f8111662a1845888af150c22b445d8a86) (ReplayFast.packedGroup 6 0x31c45c983f918f145260a586a2a28f072c0de8387070641142cc8fd500720c9c8a2c69b02a9450e01c85991fa944f61c283872279450663c869918f944f615b82b5166a158c31f800917ea3f5463e82d3184944ee1c383892267015c117513183b6438a321c6470c8544be2df861aa2571c4c3988118a24f04c40aa47bf8152078c0d347b9817a1efc3dc87ab0f9a114c36a90f8a24705bc35c851ca23f030c0628020a23305840af911780da01ac01050c3a1860e4a884c52707fe118c7ce50fd83ba11c489950f983ba12042a746d98cd204a418346178db2185a877c10700412dee23f8b7aa1bf11fc2348a32a1af07640ad85291faf3f5c2a54dcf82fe06046e750b7826e13a2857c6650d0d041e085810703a52026084880896eb0e140b181d293a32dd423889d096f711a45bd50ad8c22034c22e4b0f82522c3a171c2e322191dd60ef824506a21a9c0ae838d06621dd43c050a380fe41c62f2825ea05b40ec13e475b86de445a3abc1df071909c6122835104e21d5c3ad90390f0a09f436a8390a04f058c83e501f82b614b482f4fc183860a0c1a445d58fb6446a2e9c5d30abe17527dec1d50e5a1cf48164f518e0607748974ecd806e02b25a6cb4d02d20ad25a6c1ab169a0ada5a7c563042d2d36323851c96971eac3e94b43854a405259dc7eb0c392cd608082b4965f04dc2734b298262139a28dc3a9074e146a587c66906092b1e0ea809120051ea687e87a894eb05a40e9450782b6141a484c0411fbd1cbe7b68e5d098a3d4212cc25921be1cbc87c43b380760eca3d1c5b1079d1cbe23f825884db111c059425984b21cbc3d18b3504da02a459d90ad120f1c1c3f8426d8f462cd456382590e5e078c1368907169e0a4c587890920e2069c597816106a2091412d8f1c92131e8c59a87070a461fc2483c7a3166a1cbc0ef8ac704b2078c1368615120e41c4597835121460e32483cb430f462cd4397870703be2b1c12c826d1212241c29190f70a9a0d443e98b2f0fbe058c839861d0bfe2c3c035825722551e8e56382590e5e078c1368909120e0e0c14a828f169e2c3c2ff8a750152027c05280e5041e2cec09687030c3a1fac3f287d50f4640e45948b4b0a4e2d3429f816503a52d2e2a68f631d9a06bc132827c96531cbc12c80a91676023c0f18523033a06442a384331696074c25d8c1094eb096414a8b4f051e2c3c2ff838114ea1cbc0f187031f7a2cec594861d0fd61f542a681af204e44227decb0f158e096439781e304da14ec83a81a703522cbc0b087b122792d0e397870304b2078c13680f1208202e47de8b430a7614e459d911f1699283e1328dda8e5f283c3978b3b1f822b1a807c5c30c353fbe1d684329f8309640ec9127166a0a545a7825903b2448a4dfc5610ae21982397c259158e283c397835f166a0a545a7828f161e17fc38181d90c3a1fac3ea90b70a991f9e2cc82108e5f283c0ec872f201e2cd2397c25904da0a5453a872f01d6083c6cc8eaf047208fc77b8f650bee3672397c259158e0a545a7828f161e17fc381826d03d632ec65e8a0f03b2380c30e85f70be21fac3f282110faa40e4757854d04ce14a40be8f1d21ae2d3472d825d02de3fba12cc9bf158e1f9c0ee872f166a43bc59d825902ca058c5a68b2f0a4e0d4480f4259a1de1f9c3978b3504b23f04563826d215e0d4459786af069201fc058803d21f707840d250af937e07743978b3521de42bc59d50ef8bea2d3c877872f166a1c1c7e0808f137e0774898472fa1de3f041488b4f14ea023c4df81dd0e5d43be3f38fc1011e2b1c4df8b0f223243ec58790ef21f317d45a750ef937e1f9c0ee8fc1011e02ec06e872720722b1c13690ef20ae2cbc121911684b33f0404789bf0fce0774563852304b2446489d8b349f8309b43f38ac721f22cd48a08e0306a22cbc0b186af120e242412c81a917ba2f6c1a382a10e161b3c31f8fc10c4a427c33c86f8a28343e44df8ac7012a2cec89fc5f5054109663f38707137e0774563826d0a4614ec29c901f0a9a2cec1a887d3012a2cbc395911902c61abc1a480dd161e096412b80bd082a116c5a1513da282091412d8df8a1f309b4563913d0fce07940d487b121f244fa8a0cb2f158e09b4587825b048a3a5c1358f1ca27f387c7b1826b1d9944f64df87e703ba2b1c291853b1676025488c913b961e0a445a7872f14e935fe6dd8d71047635fa3f3cac7137e09b4507809122762d3c3f38b3506be380c2fa80b28fcf44ec5a7862522762d3c3858ac7137e283c04887e70a6a17d459d513b94ea2b1c4df8a0f0122075439751399f9e441a89bc7c50f9d44d61c881870e7a1e1a899c0bd01b944c621f845b168644be2fe80bd200544b61fe845aa257078c036802102be047c0d05129826213a2893c53506be407a099c0a50265409e2ff90270eba1872892c15f02c20082594c26d0a46149c59451238e0614d42a687d30fbe0a3c82a8b0ea24305940d3507f8c7a41fa397c5c300d2186c39780e0a23f17f41ff861d2066114288ec7c50f4d446e3f2861ca233077413680bb01ba1c9c39590390fa6153436a827d04860914597911782c641ca87cc52304da069c0b290f8a22b19cc37c511387fe180422846438c861be2888c60104f9443e0f29070a21b010c7ea510b8c661d1a82dc7870faa153a38dc71b0e85))) (q (q (ReplayFast.packedGroup 6 0x2faa8c3c385070e18fc16e82b6a2e32e4c11c8389070603ac14c862b176d3fde5d1917f05462e4c5e98cdd180600c47fb9179230e464c105823922e1464e25980f720c5461e1519183a31e0b74676517181d62e7a7fbc2bf1a3f0b4c8c74ba3870a0e1c5d14cfb870a0e248c14bdb97760fac68f47c9870a0e1c3e48ba385b62cd23e4cba30f922ea61f48c0e8f932e8c01a8b93047645fc67d87c90e9e41845d484c507d22fd46884ba997520fa45ed4ba99752457c66cc3e919192ea601a8b9304761f248bf8ba907d234425d4c74f0f2241845c985a1070a0e1c07b84b102360ebc1f8817308320fa466c82bd0012005c05780eb17513366317863f19b133ee5d18385070e0afc16982b70c7e0fa468f4cd987362e4c0f887490e9e1ebc3a38791092617741d784ff1a1a10645e34cd1887e2f1a5d1cbd317462e7c63cc389070645c25d1c3f719b12e4e5d18b93088a469a612cbd304ce321a5c9cc791726309467d80672326334267dcc79172630948c38ff7172531e65c9913b18f22edc63c8b93184a33ec1ef8d1aa34f2e4c89d903722f133465cf83e519a146960028fdaa32731e48c98b928b17162c7ed4bf581ee04625d1cb9317ea2e8a8d1c0f7070a0e1c8bf82bd0c7e34aa8d0c0f501ee30ac8bf8c4299ab01cc03a8c871fca335217cc59905f23f528cfc0050425316662c85810afe30ca62ccce90b0e313a5d1cb9318b22e8a8cec55f0ad217e28cdc385070e040415e51998c6619528cbc5e3205d46363638c4a974746345d1919387b230941f88cfa974730948cb91931745465e89d8bb6a3270f5c8c6cc2519a24634674518f870a0e1c6769167193d46361f28ff6a30f0f5c1f88ba2a30701fc131516f80e6026a7fbd13b173d2e8e89d8ba29fcb0e141c485ed0116098a62ccb93070e0e2462c855f0461391e01482c90f9131e65fa8b9298e317742024c698e261d241054c67800a3f8a62ccc5917251fc638385270fe1318607a82c71fed31661c383891fc600141174c5780061d3a612c387071216d4031823697eb0e1c1c48fe4978f178c8124b9398b22fd46388c61172601147f18c710b2631825c9cc7118c245bc6128b93005a460a5c9c41918e231842c98445086e2f1c6338b93178e315c6388c610b2645bc6128e47057e0e241c1820d0b0231e4315829f076e40da5c9cc5700ea31a46388c610e9e1c8c04d80d9076e2e4a62bd16f184a45ac1338c56a2f30e241c1829698fb01147ef4c7198d231645fa83e707d631c40a48b9298db16341da4c5d8e46027262ccc5918ba31f42628c610b2631b263ac50b204931b662c8c5d18fa131463083b118b2317463e84c518c2130c2208c7498bb31b48b78c250062391c15f8c5d18ea463c3a79061022a05fc8c64c5d98da45bc61280311c8e0afc62e874f20c245e408a516d80b20f3a62ecc5d22de30940f787d7231e31f262ed16d0d9a317262cd16f184a00c40f78e47057e0e241c1919318fa161462c87d7041645ac62b8267052e0a645e3862b01d6461c63c4c59a32631f462c916f184a161472382bf232b1c5c3a6519398da45bc61280311c8e0afc831918fa2de3094018918f0b0231e434c91918c56174a8c7d16f184a391c15f820d22da46361768c5c8ca71a0425e8652a3170e141c485e51fbe001c13151898b2e0ee28c3c23f172546162228fe2a30711145e351798d9231740bf86c718e93166319917918b131b607b80f518da45fc62c5181806204628bfc385070e45f60868649057945ee01d8fe29feb16347fa5179870a0e1c3178631057a0434636517787120e0c8bac62b053145b68b78c2504ca45b28b9c599042545c60758296a2bf0e141c4915ea2df391c17482f105b20bbc62e8c7d18b22fd48528bc722de36fc630516f82f618cc07a8e47057e1e2c398876505620cac8b6cc5722d70e141c49102a2d3066c1bb51678c7e0ada8b1c385037a07141c186cd22c51d2e390874aa2cb06746ac516383460dda8b0c68104b1457e03f825a9fef04647fb87c8a2bb05f450651598062453608c8ff7041545162d483cea27b18dc07d84909c8f451462c913d1c8d451e10686530fba1d328a2d145184a0e141c483831c8e0b1c1608bf518ba051c1bb819b206e0a5a723c3870712391c580838516462adc122910318ad45061c28387056e0ad42b180091fa9391e8a69145184a391c6389159028e2fd48ae91470b0216148a0515d897612f46308c7d22b7165c1db5147a2b2051c5fa915b228a3094018914d0cfe451c08c873320c21d343f9820d22ba31648af8c7d0c66194a8afd159228a30941c48383052e03ac5e3826b0d9231728aec385070e0adc317863f0ca631f28adc385070e03cc07a82b518b145667238c7117260fd463451578b1a45560228fda9c8f4514612914d228e13ac350815309f631e45c9823f07ca29bc33481290db2391c26851538b1a0eda845c63d211545462798a6ca29f3f3c87c5145a29a453c82285991faa00e40e581bd2289453e8338c61229a1b8c378914b229e31e4351815307e22e4a8a7c1cb037a1a842c7873b02a945361c38383064d452e1c3838300863f542c783270dc61bc48a451478dc60e1c3788383227a31648a58c25228e31f41658bf5208e0c9c2c79148a29744f462c838707060b1c1648bf518fa0c9c34d81470d32) (ReplayFast.packedGroup 6 0x1474000807919662f3c5ff80350b0e326c07a82c7017e1d3c1558b9b02ee054c66042ab87d632ea0bbc4bb0e6901e628e8001037a071403c8bd3179a2efc0d080350b0e0b040bb820d0e921d3c3a8906105560bec07a871702361304200471782fe10063638be6855703d41cd87c905561c5c195840117951c5e5c983850f6d10065c981f1070a0e241c182a906a62c1411282230e8a1c4c2eb807104c50aae07a811484a30e141c18ab915760d4c4f5417784ca05d68b58bca80f31474000807902ea000464f82c117260e141c3838922be1c5c6434175993e0bec6018385037a07148af86c7190e33940d28265065605fc4f7407994f20bec03c8bfb02ea2f0c3638bfb037a071465481a502fe27d20bac26516ad01e601a8587057e02fc3a4875500f205d40bb8265160505de581832b20d2302c1c2843f181e2b443638427183105d601a8587057e02fc3a487650eaa03d40ba826506560aac158855b04a22e4c10d8385148d05d68af84c1164902fe5c98389070602fa03cc2bf0b0e00d45c9838907062fc45ef8079017f082c11d9171052d01e607a82bf07362e4c0f88379070e0e241c187490e9e41843c8811b075e05dc0ba8a7b06a62d4c58a82ff0552089411187470e26100405f80790e8129ee5c98385070e0e2453d4bdf97260e141c3838917bd2fc65c98385070e0e248af8bf917bf0cac53dcb511626086c53d4bc78e9e1e441d74a79870a29e45e38bfb05822cb41958b02978f0e141c182cd165a2cc41a88ac094f329e45e34bdb8d360c9a5e3cbfb098a32bc5e1c4c10d8e32a25abd15f190129e653c8b03098a13048af8c99164b1b1c6494b03a2be2fe253cc2c117260e141c383890e2d15563c487fe8a3b00046158c33178614742aa8a7917e230bc1618b93070a0e1c1c4915f18521c5e1958b030e2e2c8a53cc00118662f0c28e8555185e30ac1c3838314f2052c6238b2516ae0a941a78b5296af30cc0a58c47164a30bc1c2838316ae0d6c5694b25807a128c25a8c431896040c0ce812494f30e1428e8c2f000230ac6198bc30aaa457c614832b070e2c8c5c987b787122c0c38bc21b14cd1556615855517e21c5c1798c530f6e18cc2c182bf185e1bac371832b164a03e432a87ef0eca0ab453c819d0d9d29e6617832b17260e141c4838316262d5c50d827703ae0c8c53c4b25865618cc248c49105611ede25c8b248aab30ac0de81c502220bec3db8554971f10f463a45558aaa13048c64a119422086c4ec4a7997260de417f821b036a1e1c1c2838314f229f43808392940b2b2437bcab10436291a2aacc2f070a0e0c8af8c290656155450d835f16ad15561c28ad28a3b00046198bc3185628145c78001185630cc2aa8c4301f618dc5e18a05070a1bdc1c1915f06ee30a40cd819f1f9a2fc462586c90a3a2f1c6298c3b059614045a3455597862f7c2aa8bdf1786281461b87f30d92314c31982cb17b530de8308c370d92314a61bc38507061e2c5f5c17306ed2f7e5e18a05171f0bac1768b8f17e12f6e2c18654971f314c3198583006603d415f86550e6a1fca502cb8f1886281417582ed17e213146294b8f8962128c5f88b258296311a502c38507062814625819f06ed2816260855597e200f42aa47c9870a0e1c1c18b23164a0d4c502455583363f4a248c7650fde1952000c385070e1f24248855318662f0c2aa800118a60b9c31f82e1057a002400b8bdb187e02b407583eb171d2f6e0de81c50f6f1b1c0d24717a2be30a2000c7c90aa630cc2488bc30aaa00048cd8bf100660e141c382bd01e645fc62184af057e1c5c20c84430f331e4c39b81188e2f1f248bf8553188618c42488bc30aaa0afc61984af0002466c5f88385070e0af400480f3002e00cc38b8cd109fe124c3db8737023605cc05a4717988612bc61d87170f1e110c20d8c3e8e2f00cc3998118800345fc62184af0c620afc1cd85710ac633ec61480010a3a19543f787af092613fc8128c3b0bba2f6a28ec419088e10fc6258c3b00ee177428084930f32101a000d17f188612bc31882bf000246845f8851d0e2e1e3a28ec5710ac6310c2578631057e0e6c1d784190caa1fbc01e8cfb18521bac0e28bdb0bba30ec0408bc7200e14725edcb9303e21d1c2d08c4f0c5617e22aad17f070a0e1c1c482b5166a0adc00480170ae218fc1318c290aaa310c6198bf109620e1437b838907060ddc0cf8fcd1896334461d850116ba2c741228af28aab314c6218c3317e212c4019862f185e0b4437586e30d9e195422387f3016a41840b98ffe85cb0e141c3863f05ca0ada2a9c2d9228112463e484910afa160c6748c3320362f4a248c7c922fe0e141c38bdb0afe154c31f82bd056e0b9417380f3188612445f8455398a62fbc80d8d3e892312c4019857f0aa615545c981f1070a0e1c31f82bd056e004415f82e5189e2f0c8af8c2902321cc43d784910926131c27f8cd1187601dc3898051228a30da5edc2a31866463c1728cec8f930a8c3e485870b0a460a3e4c7c922f12eb600780b0974703cc8d147c99fee00d45d187c922fe2fac5d68bdf177e464c8c38bee975b00d48bf91a723522f6c8c98bad07d634425edd18717b546a68d3917f230e00d40e586f102a613948d48d351a46464e1699193041546a625d84ef1539469e0758b8b07d6303a5f5d17122ee)) (q (ReplayFast.packedGroup 6 0x310c685853f0a862dcc68e841d08e22dc45bb89ce822f310c685853f011e045c3638d39084a1f846758c071a521404254844916e11f863638d390b22310c6858c071a52122c8aa8c1e8917023c0df81c70a7e04440be81a30a0212b451b41179886342c03a8d41022e34e43f08bf91a52122c63e8ceb095e00bc2c18ca50f1a052c5dc8d32994b108c1d7448b97f234a45b5848b091e052c29f86e10dde34cc35184f117052ee62a1854116d6132467e909b18f607c46218d0b073e1c4c026814717711f866a087e1183e00ac04781bf038e14fc6528d2919521ccc3c7844319d61104657c53d0d9a0682654c02b16261b346654ca598ea150429f83a9207e1264656800901e60b2c7ef811919d61ccc3c7844298eb150429f84c5096633ac6948c519fbe002424c47e19886342c20f8d1c822f045c015802f183e101c67541179a82045c2038c751886342c6a08ceb097e148c04786e908922c12203c59322a9045e6218d0b0a8214fc60f817d0986045c67583a31b7e31442c282d3080e04746949061207e1fcc8cc8cac822f130c0be8c431a1610943f08443195a1e4c62587371a5203dc08b4c99875e43cc1544c938a7e150c04585ed082d320631f82ba98872f3c21b8d1d19d60f4c6218cfc98f303644cb4c7597f234a2208c53f0a86104420780070ac23f8a634c6d50a9931860df81c717b6314e10781a2842f166410b4c4b8a8214fc5f84c438a8214fc2a183c9079615a40078416987710b41d74c3788e2077405e90e2985703048884c298b260ed260ec43b179d2de60ec8c130a992dae5b585f516f12dde075844517720fac6754b6b8a82150c5bb8c1d16d530860608601205930762348d1c96ef150429f8543179e342c60e8b770a4e34e46108ceb1a3a107c2c983b917d9308620d8d1c983b118c68e46838cce1a0a60cc703090a414c609d0a70c3d2de62a085431a3a11fc2348b78981f1c141c74bcb97962fb2605c103093d2fe62a0853f17f1301e31e908297f7068429e4bf9820612625f8c3a9207d2fbe17e82ae97cf1654174821097bf00e483c4bc997ae426c5e44bdb8b2a443217ac59505ea44325e7c53f0a862f362f1840e979715042a183f107ae2e245eb8bc380b20f2a5dfc6b902de0d225ddc06321992ede785868697531c2c8044b9781ea18cc165811920a20ac25c7c10720f52e2e0db90c896af15f432947af86520982249c5cf0ba2181434e440780ea03dc0be84250a02046c39887970f5e101c2ad8492964b17945924b538b520f323a0c26b0e812d462b88260939311344e447b58f6a1da2582c4870a462c12596c2cf04d60832592c33304c12c4e168817b1ffd2c463568518960b1464280842516e12c0e2808b708fc7099c3f14a7b8bca17e253ccfff11cb41843f986548f670a0483847458c2a17e23a0c2cd02f63fe410647358bc6104a38bc5ed0829155e140903089ff05440a081d2896f0594290444b8e02404221ec2c91ca110261848234880304c427142ab8cf642da154c0350419092607d82c105620924106424797260e1c1c1823b04720c9c0a38699176d08863d983ae82eb161c01a80be80f3147403c81751806091c110424b8d9233b2124c7650e91088628e822119c2092467684c30d9a3392124c38707060bb45ed42218002327c1638bd3070a1004110843d0c660aa467682ed165908860008c9f17a610048af8c8701ea0b1c1c2838916162c4c17682a90441091e5e9915f190e000464f8c0301ea0b1c1c4824b0556100421e8b0b05da08866768585071223941c28b1300622e4c55a84090492091c110443d8802457c6438b93070a086c2048ced05da1cd45964409806216148ca820a8803457c2008c868557300c25e84b7055633b2125cc030c6633b412584b705571b2c672424b8c6633b41c2838705da2c9c1548b2c82eb01e428e800108122efc0008bcd049605d2110c1f1043e0884824424b81ea0b1c21e824b05da0aac5f7424b97260e141c38389164e2cb41258b0a887b13042628be70d962fba204c71708122fec26084c519521b2c65744098e2e10242608a7888131c5c3a28409098a10f43648d3a887b131425d84b101ea0b1c3a28587006a0e6c5c981f10dea073c225820b0e921b2c6958d3502a62eec026871300ee343421e850b171e40f42b8849709a61172225cb9304721b2c63c8bba88132e4c60c86cb0e823084204823918f22e2a204c4b9182e12bc6098587006a2e4c1058a7b0e92155c2ce85a30f2e301c26983c9079e112c008849909fe142c6058077081129ee2c3803507362e4c0f88633059212bc1058c130e921d1c2eb85dd171e302a53cc4bf0d9230823dbc1d722691d168af8bf90982131464986cb19311c5e8af871719b2457c8bb8c968e2f1c5c63c8b9707d6329238bc6c9006a2e4c38b8745047631823a2c6c90e2e1d0415591771a7d0aae07a8587006a0e6c5c981f1070a0e2431982ab0fae082c200821f0442086c58982470492412238bc741184218cc5d48c1d08021d14605843f0c56408a125c24b0e2d1d162c38035172617743a283af08421b3460c47458b0e00d41cd81f10f1a1e4c3a387510442082a3a0c2c9058e308239ac24515811c5e2c38035073607c410d822318d110061c2838707122d44588824515990aae07a906282ef03ec31b849280f3) (ReplayFast.packedGroup 6 0x1c961e0804b0e4a2fa2581c4a908422c0a5e5cbcb17a932b629f85430102105a5e0c0411fb5274629f8543087240f23c7c3e107ae338a3b8c1dd20411c965e58c7d17a915fe174879a85f300fc8b942f580961ec48528bc0809714fc2a1804b00e2178c20b800705ea15fa04ec2690302027217acbcf0a7e150c2f18417000e10dc60e811705ea31041f48c3485eb1ba437082f505f21b3a2bfd07917e501c608b804b19262f3c21b807104ce302c644407180962f3c21b81171816336c29f804b0a86178c20b8071179e10dc60e802d022e301467387250e461d3c2bf814717411c9620c802d013a026c24285f50a7e14a457e464f81f60ac22bfc58120090b8e33387da809727440258c7d05c615fc01687248aff1ec46568ce517f2311408b8c7d0afe1b1c3b88c550f1e12bc31887dd0c9e1a040a58c4899cb09ac65681170d9a0f5c65b83f1023a2e7266cc14b198532b663e87b1186a09ac3668cb48aff16042bf857d186a41146774725804600bc83c8c3485c7012c4e882e3022e1ec43638c7d17f21c92613c5e504c10b8e5fc86c705c5302e1f883d707d233cc08e8baa85c700b408b858118fa0b8c67787710f261d44104823f028e2ef2171c02d022e16041718c7d18161dc43c98751195a0b3c16486cd1939302e01681170b0207bc1718c7d19ae337c63a8ca1073e01d407d8637059232b43a487650e261d1c15885d70bba0ca464487e918c601340288ba1023a334a3b8c1170dc21bbc8a48770970716842cf84d1984e426c61c42e38d8e312c63e811709a20b8c392c543186a31546228c3d0afe00bc25780750846329457587930e4a026c3e0c47118811dc61f68f850ee1134608b8b8309a208ec11f8147172913463638c4b18fa045c60587c1077613423e0c1170b0200b4104874f0f22148c37086ef0f821a8c18d84eb149232be0ef87070726407473347c18a82294452b84f102961dc66718d071a6e34942578ca489a3150452882a30dc21bbc7f48a450cd204a458787710f82134427584f10d46295a5c1cb8305b61ba40e38309166a1b341a44c0b9816335c1eb8cf09817160401682090e9e1c8c29f8a530a86293403a83ff013611c466d83d719e52e0e1409071001e0c2411749d1970627425fdc1bf038e14fc6574bf78d962fea5c1c11707ba30424e8c04b18122744602859308822c162a0854318ce0f2a4e8cc0913a2045a025c04b0781274608e83f11719255e2a085430b42167c5fb909b18110f061e081168b07302c2948a3a878330441ee8c09023a0fdc5c6404b8782012c4e8858302962fe437086ef0a7e1a8c4ab8b050a0212845c14b058a8a344a4abc53f1a6e349425589568b07012c1e089d117f233642a0853f0b0634dc69684a11609160e04781170d023494255858299b319fc7c249d1822e343c66c89d10d02052c6834cd98dc21bbc8a449d19a1e2fe468184ab011e07440df854319b2341c680814901e22742665d0f101bd31d62a085430b42167c639cc632136334a605c53f17052dbe2a0854318e6426c67b4b058a0213c45be4ae78a82150c63f909b19fd255e2808b828f2f150429f8c0a8b37040415d404b8782012a247cbb5023a33e2025c04b004600bc0168ce7189a166c7ed404b9a7a2fe46938631022e15f4684807512ae1e5c6148ce7095e108c2a0853f0a862dbc5b88b69075e123c201804b0f19255e4ab840719cd26662c98fda92af023c1d584488f2f07bc0fa8c4d19560b8e2ca82e2891b15042a185a10b3e101663b909b19f10f060478117133233846728b0519ce11241e0404b8f2e0e7c02584048783108c01781170afe301c6938075073e150429f854315ce2dbc5b88b6912ae0ebc246848f08061e34025c7130e8e012c1e08c7495cf108c6038d271996150429f8ae909122b9a665d045189a331e13586c9198d2c166728c070dd233ac6658b0507d2344a67dc6c9197d2c162548b0499971094603808f0dd206fc0e3853f19be14045828533199628a2675c08f08913396603808f1a06342466b842d095211240df81c70a7e2dc42948ccb144d33862cb91548b0714040e881bf0a7e150c5b98ce10a8a11342388cf70b06273a670c53f0a822df408b85431a2e1324679909b023a31ac5d5823d153d336668485451a01332e36481a69333301c04781d1037e071c29f8c1b181a068c60a8501199628dc2548c0522b62e3460880f101b22662665cc1b03021b246004cad8b0200b410641778a0205da63ac59d209a33e2621c63f02020b9c15d42a98b0e0aa25fdd189037e071c29f8fd917f5307e178821094f318c453c4bed8082164c8c24bb98a7e150c226850114612dae2a0853f0932420c008856b20992396785868a8fc30164826458381e204762a085431785045e08b8bed0a8214fc08e8d29075240fc5fc84992106301c6568c1f001200442b5862f0ac635048268cfd0b0634e43f0844519d60f4c68e47e18986310c6858b6b0a863f8c6758421077a2da22c1c2cb0a7e111c4848c750a7a33ac0b985830caa42843c5411d822e2fb429f8bb91a8218c43f08d39088e242429e86cd19d605cc0ce8ccb0b0612bc60f82d10066239408e47e1977235046218d0b0a0212ac3f04ca988de2e025dcc6c71a72045c5f68c431a1614043f084ad0952307c6758b77888a3f623f0c11717da)))) (q (q (q (ReplayFast.packedGroup 6 0x4443298c07005206fc0e3823f0fea054c5d08b9d13a246245d38bab176a06940bf8bb8953b2c142c0823f0062301c54e915b19be32d45ea80f70e812a765d780f715392c160df81c7022206840e88c3518622f148ad817b172203c463c8c4095cf1b2c5e2817d18992a765ce874117111fd60a98bae8fc31bfc86b47af989a05fc61847978502096a3b3c02907ba31aa39dc5410a7e420c24c856300123f6a2ccc3e1005115762208bfa85fb1b8437785b9057e0b4c16682c705fa31fc6678cb10612054c3518395064d0bf60a982fd180e00a416680710aba132467d455d8a822a741008af085fb0b343648cc280e300a41eb82fd180e01c466f84ad0d8e339a17ec5990b0207bc0388029073a009c2a0853f0a86194c6318cef05a612cc66f83a9207e12648418ca101e6005c008856b0c5e15c420b8cd707ca2e8484282fd20620abc3b3855d05021774644465387ae00a22ccc0710b32194c39d8c35098a315239dc1110a8214fc3cb84c521221cec63f47978a8214fc6318cdf0e7712648418009002215ac2b18fd31fa9194e2cc8c07023231122ccc071096212cc61a8cef0233166460f40718b260edc01485410a7e01c4628811889a300247ef411987ca2ebc2598409177901c608c8071095a0f945d7448d886e104208ccc0700e2130c1f28bbc80e30f945da4029805204640388b9520f2011c1f88252823315042a184d0805316e408c83c100522fe463740298b7204640258bc900e22e54014858103de009c1d0865315ce18c43cb8c650e761d1c3a48d411a160b3c67e848c8e77175c656873b19e11e5e08c85b900962f240388b9507e2094c2c984451609194e08c85b90782012c5e4865316ee094a329c07107e22e52129c5410a8631ca08cc5410a8604641298c6f096612c42568ae70ca6426c6318597234a0f2a329ccd319f210262208bf684a7150429f8c070932420c5738009002215ac26184c5209a33e47ef8cd28233094c0388b95005208fc2c081192299094e07b80f5081231bc324848c82330b4c1668ae70d920462109c309064d04662a0854318bd01c608e811900e21b2465b4071823a094c2af8653179201c41098c3880e3094c2b585b90b0201c2329c11d18ca045602b855080e301c420482cd006209ac0bd820d0e9e418408a44098a8214fc07980f7093e31ba08cc2530ada2b9c204811d023110262a0853f0c6218cc637903f091904662048c3903de3194573857d04a615ac2b480270b720464329804b07822f243cb8cad18de33c41d087470e77177407f8c8a8ca7319402b8ae7081230e408c876505a6343411780310afa094c2b480270dc21bbc2dc828119161ebc669815316de1a8c340865304b21fd43a8873b0f96099c65b8bc901d611141ba80b28f5f00c40f7853f0a860e6c26287470bba33c4656840f1792106413383af21e61f5a08cc57d0fde0464169865302a62dba39dc1ef0fae0462204c2530abe084e01c821284a7094c204848c8b4312c4652455b8eca07d43a382b10bae1eba129c7e118ca421486a811904a630e42cf8ae70596156a2cfc2f12285156e0a98317063a2dbc8a182590d022b9a129c1190b020b1c129455988d22a6a129c27518ca015c1408c8b04a62f242a8c03701d601ba129c03104ce01cc10687490eaa1d94129855b1a1904662dc8bee804f16e42ce85a10b3e04645ca87e1004e2fba204c7e11a71009e2d0859f02322e5401382bf0b3a31942a88b830e76450c2b18ae7059610242464551858e34cc246440998ca0c2415c8011081104661fc8118891b15042a18c5a8233167c2d08b6f02320fc463a41198b72255c2ce8d11004e0afc2cf85a1091a2b9c34d85970cc218fc65182c3058e0462246c0270b3e0b4416981199c8e2e0a013c59f0b4216e42468b6f02a62e544ab859f0b4234fc573859d1a2231942a885590a8214fc0138d2b170635043a4874f0eca4184686811918de347424c411981ee12cc08c4fd3862e08d2723ccb705d2419a695cc0b1a55350611f820a9a7f167c2d0848d16de34ee34d8f849a3b004411a4d0d85fa0c2465180f5055d255e0a583c0891b167c2d0895715ce1a0427586ef0b721b84351848d1a1a0bd41e08b83028e2a8c11f8b949a1b167c2d0895715ce13ac686859d022207340df8155062e347269ccc651a67015c20449578b3e16844ab8c0718dd255e4ab8d33091a34e42d0859f07f22e5269cc59f0b4215642ce85b9023a3194842805708120bf48338ca3170603ec157876920c246045f7c1470781255e246859f0b4215442ac859d05e20bcc16e8b8312ae00c407b81190e621ccc3b2874d041608fc5ca811d18ca328c5f7908498bf32dc84d8c5e9a670fb463a448d8b3e16846998ae7180e123463784a318e934ce2cf85a10b72129425e8d3318dd12362cf85a10b72301c63784a70942012c2469189179134ce5fc83c098b7328c84d8c5a98df15042a18c6f213633d2695cdbf18e934a60238fde9a3b04748428c649a2315042a183c8972b15042a18ba521362e52686c64b0b3e168437086ef0b721a8c8b08b6e99fb0f04080864b00962f2437086ef057e34346328cb706120e5467e4d0d8a82150c84d900b18bd342e11f8e46979315042a18bc89a0708ec11f8b9499fb45241934b838a82150c5c14ceb80fe097a672c1471721) (ReplayFast.packedGroup 6 0x45327cdcf9b1ef23e8c5818fa6a29b158430950ef8dea1bcc376806509d20ea4877514b8cce2eda03ec07d00f6074a8a4c05d0799179e2f3825e961f0a9458751458a6a2a32552c4ef154936d66888db4a287021c0e94b8789d62ca427c84ef170d3fa62348fe8976f13d45db51418af2127289dc005001e02d25b0c46916c144d600783cca23b049c1894d399a722b9a889c65922231b9c36f84470d9d443629a8182a1e70d7480f50f184361b62875c34f148d2d2e23483bd1696153a871c5a50b9d2d2e5a590e8a1af004c1e647a9818211a43d450d18ad615c430950cd892a31ea864c46319f942e62fa853ca16f42dc4f58353157142de1ae834f13dd42d60b5825ea0bf05641ab905e86d7058c1b582b3068d3c2e7858688a15f177c2fc46098c1a18226e8c64d0226024c6e844e189ca138409a83cca1430ea41d284e0a123232c466857aa1070014007819101693b6e1688eda95f713e42778afa8da73b1c1ec8ec08d1b16fc2e28a548d131a343698688976f1bfc3268531176d41960ec9064830f061c2a450658a921f3c04b87390b31418e041825ea09b3ea47bc83d71f21412667d911d19f9411606087a982521ea281fcb3708c22cf23d4c3bd0cd21ea2784cb991e112b8e23a846915c52ede5db8546a06b14e4868502d86660972811c6ff0a9d035600b801101a93c9e79683f11e4d408609b8312a00f14d40498e1e899f04a42674e338dfe2aaa5fbcbf71c66401c76f443d887a3b4471a82cb1d49061e81a8186a0233a0c1f48e6aa013354471083f11c1d401e16582d31d5140161e98ec09fa711fc7e947a98f52114a7fececf1833306475d4ff983b20d6485c4ff78a3e14640b4907a9ea316fc0ef8f509fd30d6c6d84fdd8e06153a7ecc7030a8d38ce5fb8e3c97f72fec7194e819d0219527e9c5bf1ea13ae61f883e51d713f366b88ebb07e23b3a7c6c4691b613d4627c87031826153a7a4c10903a53d061ae8fb29e1b05bc0b3849c9d930a9479943078eda0c1a751c02d22de1d2c1044e7f88c62a4a736c6a10ba51cfe089873e9ca70c942e94e339d9238cc1658ea295ab2b541894e4f80c640c22aac3910aaa1a2a26cc06109b20f3a723ce6917923a0a6dac153027a139a6d8c1df1a7d368e03e818f01691e563ca854e9b230ce41304d418cce1a1a69fc70720b61d5a69cc6a720c9127e083849e91cb13e4472854e9a67199c3454d2b85b606825a9c05916a534760f181a09a2301641e64d0d8c6603d41584637801e097a124c637049116062928580813b01cc04e45a1806616823a0c02d0e811ee623687b89a1711cc7a847bb89e21eea402d13b1009200e1c48802970704245c14ae783b22b9a53cc58714f1166629485989a0f03ac7664ca5805e32925d4c3851751091e1798246962700ac5894c3b805e30ea67ec0c1222533ee0ae90ea842b07dc10a4b9585de2e52661c35f218d1f5e0f787d6807300e47ee4c9982220bd2645c0c91ff931ee29f8fcc8ecf1d9c63d4c7f927e118449d4c7987ba0fa475c4c7582c60d2a639c041087242d2637c587098229e2204c4b3081131ae07e8124965f19ec59745a78b4a169c37c45578b56155a2e5c56d0aca172a632cc6507d60f7c7b84c659b660f4c6d44c63838206e40d149cb890211fc23489ca98bf16b41e64c5b8dea1bb42a0813509ce314602e81d2938711d424084691385271e240847f08ea271a616cc2d1ca60b0471c4c2d859a0b0c7534bef83c603140e94bc9897e131473f4bb9985a2ee45f783e517912ee66168bb91b4a0f746d64c2d98a22fbc6168bc898a32ee46d14c2d97de0fdc7b74c1f9d9e0f7c7634bc997923df25f7c3eb17dd30661eb83e91d8910f621e82c705a63d1221ec43d1ce52fee5fd82c9058e39b25fdce4f05a63d025fbcbf71e920b4c72a4bf785920b1c7414bef87e20f647ca4bc987ee0f7c7b94bb9977236ec1eb8db097730fa41e98db497330fc41ec8f0c972b41148a54b83838e071432182ba96df150c06481d2960b07e41d285b5016d2b9e294854a891713c42454a9d9ae636441608d9a8c1318242bd4a97817a11cc2fe845294f300d464c4a7580fe09824e8c7090d451f0e0f387c3222e14fc53a47f583c602a482046538bfa30622ccc15b030d16062768f8d226e15220c3c1d9030d122e37f90ae88231f643c49016881300c41698a78855f18cc15742fd85a60b2c6164213837e071c29f85b904260bf460384110b322f94692804b022210240d18d3102fa122c2c08bcf1a0d160628084251451122e2dc804b1a62122c21b8d0688232fb417ec2130f1e00a216ec2dd0571084e01485b90ca6104410983c107ca05245d042138ca604642088c350062301c66f80f700e21604109802907ca2e8417e914c882300a41f2915b0b72104402583c116ee2e22208cc0722b62ebc2cb8a9700822e244e88bf708221fd254bcfe313a32fb4220843717121fd65da848b174d1ebe54b846f1541084e08c86530ece07440df81c70fea044403887af153a27448ad80f104262b9c5e28c411722036436581a3132d084e08881bf038e08fc5c483950d360bb410986cb1732068c5da82c722b92a763298bed13a330d411f815317411fd62dc89568f5f194c6038029037e071c0888071153a1fd461a8c4513a2462461e8c41189a06943d78bb88feb)) (q (ReplayFast.packedGroup 6 0x315e62b820496f31c0c5bc4d67898212c47114a3d8a66149451e4c7183ce048c88c81a08813161420447bb8a4a1eea62fc6af23192e3e30090e8970f1ab481a4b7b8b6a393a311c36f204d124e2a184928b4b188c2d24b6d8dfe152a230c62508c12d96566821b15692b461b8829895372b5c56889f28c9308ec71045598ab23dbc1f08f7c8ab30fb41ea8f9489b311fc23a846916d9118618f8460892b08ec74144619ace1bb48d285a509b212545af831f1652118454d864888c311842fb8495076e1bb45af91a50b4a13648268b7b0ab217147cb83d31f0d156623f8558953717ec3768b8709de13e45b281df153631c25afc05918bd2a6e5bd85c11cfd118618f846090133b2c787823b1f511186857849508c2359c0f185670aca1bd43798fa3018e4464402c13d03a511866b390af0b2a197c2b28563092a1bd437386f31f46031c23081e700da051c09e831700d620240e94461a15e3e8c06384950abe34442ca85930cbe159c2b285630dda46942d284d90bbe1bd437386f30dbe0d3436682eb03ce01b46da813d0f860c5c5c781d3081e20146d184610c922a6c545c3d507da0f9c7ca44619f3611845458ed71c7614d45af4e799002399425d84a31cf13dae75a8e0904ce3c8a77dcf6b1df608ec7584ed79dae3eda510ca210a522d8a78ad06f08913b5e78a823b1dad46960a984949f1b3a5474b82691bb5376677b8dd91d5d385601d8fde9bd30f4c1f48f5c9bb308ec7b24b698842386a5afcb5f1f1a2da2289c0890a2605c254dca9b1bb237a470a817d08c13c1e1338f1c9d77374c1348e849d2b09ac1329129047637fa6fbcdf71d293a0e7da84b11d0537de132826b1bed38de25784c51c6e08ec73b4e439c2a08ec8498f8e9b1738dc6c58e3e9c6f12bc2628e369c77391471d823b1c8e424c2608f8e9c2b38c4721823b1cd137a675d8f0304763df26eccde91bb208ec70a4a9b9e0e3afc11d8f8a95172a6c23d8a8aa347020421f80b4892b189424a51a18e06466e38e8fd8a33316bc1184e7fa3320e4a6c0c7031f8931c663883929ae7370c6c0823b1ae52a6e73f8a9a951711bc54551998fda186285fcc71217d464e0ef81d913b546066d88a48970b17142e18b8498e31fb48c0407780ee31c24f7c32b13dd3a5674a82691bb145c656d89f506a62b4a894c26b04ca378a78fce051d62099c78f4d4984ca3522806d09d0e69370625f84a91b81202640482fa971f1bd43798b8e892b0c7c24a4df19bc208e46f84495892a403414c50efa1de3514889c2691ad143be6a382671aed351e6a3823b1aad420e6f0823d1ba5258e4bd846f12c52bd657a846f15d53b7e72282391dbd4036063900ca06316bc8184d678c220a626b0d0831aba35842578d66a107420c26284b11b81420e6d784b31b4d362e2588ed49aef362c11d8d769dff18c432a4d799dfe367c6b5823b1af13bfe77f8eb5047a3a2277fc239047e3bfa76fce45047a3b7c8498e3c9e573af471884b31d8516962d285890b9d3c9e89484fc9aff11fc4634c5ba1ea2ee2552c3532325192627c8aa48a1f361c6bf44e1803a07f47c4817089b319744e8449597da189428785f72106183c2e780ed0152028426c8bb90c22183c1d283c918be1384009801118b6182c889849506da05c226cc50f0bee189418f82990c1e173c19186250a1e0c7c14c8bed09fa2ee430784d90c22029c05485f701da0e9462f80130022182c877836d2225143e31285df0bf2162432f86df17da1b9c79586250bbe17e42c480ed0abe3c9c2b18bed210618445dc83c918be1384324850f18b5420e312831f05313c9e31285df0bf2162432f8bed0dce1b7c7938f2b8d9e0dd41b8913b0532184462f8bb89e4f18942ef85f90b12157c5f680ed01ca0c7c14c861117721bd437984d918be420c0e94eeb9cd20fac6b24e8b9d1608f411f8e849d173a7411c8eea9b0f361c11e823f1d15361e76782391e2128ce5198d871b160fa46c44a339e4e0fdc7954a25944a367c6ca83e91b31289651283f707e23d3a512cf5507d63d92324cc5f09c2004424e446b8c9245c2230c46108ee11ac51244619456118451951958a522dc28c9c1590f6d46361b68348a1631c0c8584ad186a60d7c5684b5586b22d528c2c6650aa9460e0058019016942c623d90b089c31bb42d684e11f4d3d4623f8f5087271c141c951818e0a1872853d0a70c3545e682d9016a1df177c37a86e70de6447c07881d3087e111c05081710a32134c24a90ef0b5e15ea795c3eb1e5545de38190b0a16b111c07846198e0a186283ec7050c321fb485f4ea384ce3a8a7afcf89216a41f27a9c1b9039203c27a6cf53084e10747a64f539ebe106c7a947958f2a0af2197c01102e102360e081c9011a04b20d8c1b1065d42ce0ee90b2936f11a44db50b3812614d485946598cb20bea739c2cd1ce545ce0ef854ea2e3043424e516f83ba1bfc24088e4a2c30f140324e279c2e0f94713464f8c66193a7a4c46908ea25520c3c159030d34ae0b18d2b068d1e5637a86f3020a3d221fdc79507f53d167a282c11da145767578f3305923d9a7c8c63f05713de606484588aab1c042aa4db7818a01926d9cdb71ef20fdc1ee8db29ef3370c1ef8f969b6f36dc7c883e51f5131966328db71ef20f647c8514d9b6e3de41f88fa89f4f16b41e44fa38abe) (ReplayFast.packedGroup 6 0x180482240f389f21bfc2e2821b1a6623943fc81ad060d026e5ef80f080a3014462683331b7e339a038c5410a8605b2028c33319ce2fb4248854301362ed45f4802d041601448ec8b5319f2123468c8d090a861134315847f15dd01460798ce700a21234684405181362ed40798ce700a216148ad8d3c80a32fa403a809b176a03cc673811d19f20e74016820b03de08243a782e723aa000c028807122b603ec69e407180e2454c08b42e79836455c02540fba3aa0b4c8ac40f381362ed45f4802d0416161c104874f0f2203ec65280f31a1103ee377854301f634f46038d270962128c0258d3116a61a5c79340fb898a12bc8ef8c1a81e703ec1d7409b81363424247848d19cd026e0798d3d0b0a2fa4016820b0136476411c8c770b560b9c2478ce685cf163431585ce813701d41cf82e7005a082c0f78209091e1d243a78ce70e261c8c8ea8c1b009616342ab809b08320ed2079c0f305cf15042a1804d009e1012079cbe901e603ec684841f1a3103ee20c8bce81e72fa437481c70b3a34246498c9500e6123c6738c071a4e0e842ad80f323aa03ec1738c1a8b3b2fa41cf8075091e339c2ad91d50b390b9e655804518860b9c092836f0691156e016820b03de1c54390855a8b3b165c8aa8c1a8ab7026c2abc0d91a31082e10584918666339a247c5410a860fc41ec811702da33e2199c5431a32302c1e983eb022e33e45a98bb48417082c5f68cc717d1082e1058c9504ce2fa468c91dd0a82150c1e983eb19f22f0c5da420b9a7a324c68491e11a0e12445f480750bca0b4c01891d5192634241cf91d70b0a07bc2a08543091e1d243f7820b0ab631dc84d87e90f6633e4199800f0ed2155c0018117009e2d5c8ed8bb48ab708ec11c8117176a18ac1ca8e3b0531123e6498d09073e1d9438983330fd231dc028804d091d0cce1948333056232aa248cd3d1a0e0b4c8ea91e1192634241cf91d70b0a01fc24885d719561cc43b2855b056216742d183290f2e31da398c2d3006216143a4820b0e622c9407f8c768e63161416980310e92082c39891d50ad215845928c77050243545da87fd047e34c408b86a11e252c9611d8239022e454c5da45d780fe0b4c0188c931a120e7c8eb858503de312c1998d2704c2096c2eb8569050231dc2d187470e621d247ff820b02e608e48f145a38a82150c2d183c919f1124603f91e119ce12445928caa8923341c69e91d523ae13141698585184e0ca424851df97f2349a683d1e11836477c08b85e50b1218ac2fc8c931a0e455c2244d0780fe066c2228d071a32339c1f58bb4a3bf16e402591df17d1478e6838bb4a3c31ba437086cea3bf302c8eecbed19cd475607b80f523a9476608b823f04762ed41098d3d23ae476403882d3228e1a048edc1531a6147660a38c1aa3af18cc31891d59956312c69351b388f646ca80ec3951d3d0e4e28e901d0725141e29685068c1f0e2430786f89faf07647eb416d8b520f220b4c16d02d1474e2fa89caa3a304c48e7c1e102a947360b786b9068d468e1d385912345472e075844882d305a401046038c0615ea8e4c5e30829439e22b84590dda072427445218d5a148235ac16f21cd1ac635886b50af5471e3028fe69dff161425582cf1dfd47162fa85d2a3870dc414b51c185022dea8d1c5e30af540be31286f88103468c040902f09b602c28dbc03d236d46fe040803d016146f613a829a80f701ec0408fe6a37716a48b685d10cde41b28dcc4371fc546de0cd91a2a36b12a453c50d789f6435a8d9c7030a9946c61c386710df11c5e0458716a35f018c8d74eb98b92171c2bd4e4d801600640584e319c620b4c1648e4c9d43024c04a89ea8da73a8475c86d2a35f16d41e64ea19aea35b41eb8d6e97f72fdc1f08bfa89cf19dc2734e319c620b2c75051ad8c860ada8a3c585228d46ae32286410df146a633986f90c8a13a275ec4ab1d793b4e2578ed28c7718ec31c86f8a34f1abc1a551a583b611b4867518d83b60d441c85089818242228bcc70503be11fc8bc466d8cda19ac2bd51058bca29d2866c5fd08e618727dfc1db1f7d430e19185d29f7f430c06f451d8e060774242854e807300e407844db8bea032428e84db0c0a3f9c2f78fbf20ff051c445c1e31a3a1b340d146038032105228ec0eb09b703243028fe71916150c0f180f10fea029414a84db20f2150c302860319a2023c3858bed00f2066c28e85f3074a41fc8668f0511160f0c84f488b848e220c43f888b09e614c465744db8de216c42f18fbf204a074c26d8c7a8c071c2c30186f90d5a4092874c65713a109ce1008272a0ff31ec047901900f241fc0cd8f0489b7136c03083cea1af19bc273505b85ee085a20bc5e3082d40d61e48fa7204f16c437c4fb7933211227dac4a9097e3ed27d4c121023e0e2406581d302c2436a7cac5bf14e53dbe0fc828c9e1f4414189405d80ba0f2a76bc63d092d3a0e7418f8e9d9715bc86b405380de014c02c845c860b2a8c2df8aa083631e0c3bf876f0ee606c41824ad5826e2cbc7fd8b7b15a939fe38081df202e13e482d4c2198421d5a109c213022d18863828621071d38ee2c4862b0b9e16ac2b485a50bf238ec727ce53054138ee2e9838901d6039c077828d1c761a746499153089138ee37486af04c2021c4024e238b1215a42f0869d0b9936d60f78239009a))) (q (q (ReplayFast.packedGroup 6 0x27465382e1005e05d469a809d194e45fc691800100722f8c63e8c1700562c4c399874d01c20b646234175813a329c0008039070a0e1c31f84d10579027604e8c47020700046df8038813b142c04e8cc101f22e4c1c2838707120cac50240f984ca142a04ec2eb013902fe8b58c91000200e41338bed17c502761748c47000200e40178be322d63244133809d073e341421b88b50d9a34542158d2e813b00bc5f182e9188e45ac648826700e6000401c8593182e03d401882bf172636d45d8803b05da34d43eb85850e92089c2ee91b91a0900be0008bed007100065c9839b000245ac648809d005e01cc07c8c1702060afc0ba8ca701ea05e417b8d35098a06b405f417982ea329c07c8c17013a023c8b58c91070a06f40e28389198206840bd832b041627fa0bac10305b20002081c0f9182e02740478001075606f40e2916319820684081817b194e0b948bf8d351cca0b445064103813a023c07c9163198245ac648832b01f2305c04e808f070a06f40e28cc10342082207cc00117b60bbc00040bf97be2ec204ec001214a2f8a000c0010d9203e2000cc470002329c66082c101f200d42c383ab07121b1c04e8be300f2428c05f8c910e9a0cac132877b04920d94691817302060bcc6ac409d9a5e311c0008ca7058203e401a85870dd60714135842d041a46d4637874f1a46305c391908b013a147c7f28c9081f3311c0008ca7006a161c5c983791a6a0b243198175055e330413580e10e921d343aa87650fba1dec328850b0c660cac1568255049e0ac41b2836305fe0c042ec85db04ee03e40bc844a8a1745ac64842af8002329c69a82c9006a161c8b58c9104ce08343a78791055e0b7e3668d2e855f12fc61d4175988e000465382c9006a161c1d58be300f20abc66086cd236e34bc6828175097e10845e342af8712428c6488001194e18cc16480350b0e09943e5832b0e921d343aa87dd20d23414668850b0ca900061c28387055e34d400082bf05a62cd460b4001a2fe348c1578d35075600041c2838707120b7c59a82b7056a305c2b8801704c61f8c64842dfa2fe348c1578d35095e0eac000863705be33041358a790852345231bd17f1a460abc69a84af075600042c38c1701ee1d04170c2d719810abe8bf8d23075600042c38385070e192c621863f182e0adc5d184b105c21d0466042278eca07c431980f50e8e1c4c11382ae8baf00cc3cc45a385a60b2460b8b35194d142e25784bf1a46142c697459d9c2e0f4c708458d8f0a1f7c866455b8a8244522abc6430579154e23990be8a13025c3db41af87fe1a9c0ae8cfb0a121f1c0d787ab08a103862c28b2c81b7036c0d780e0839706f40e581548a1b149c1ff85098a9a44dc28444918f3e44b4218448f88fa42ca20fcbf305fa3152202c231045e15a431b43b5811e342a1d7c485214e414a199c165170e14e40d281a7087e46fa183c25b0106450a156c63306560ab2173c7030a3a121482c42a78a1a125a125c93d12760082123cf551e9e0f747a54223882e11220ffc10b2282449204cc1ff1c623cfc1638e6a805b00b4106874b0131087e2b485610b9908762b785670b9908160fd8f6e83df44940d04039807230cc1c3824b03de087410f8cd5005a091c6018223193e463c1698205156d088e5c98387058e0b9c1118ab6848f00e4619821f005a33540f7821d04962e4c1c28387166a327c1738223156e0b2467682471489088e0f882a7054a086c11188a118ad0b9e1c38389155a0a94557421f83de08741258039070a0e0c5e9800100f2457c64f8c87065645a465941ef80720ccc0f78078843b092c01c83af193e08745e9807922be087c643421d857e00e46198389070600b410e820d22ea316210ec3af193e087407a8c0305ce0ebc64f824b043f0cac1758cb2843b1d2401c8c33005a33541c3821f114e0e245578b9303e21c4c10e8a44843f0ebc64f824b007230cc5c98389054e0c1c65982eb05da300c03c8ced006233543eb8749043e227410d886e843f2e4c0f883890e26088c10f8a40860f0c1c12543af875e0b6c60143af870e0afc1028a45007230cc5c9838907060eba102c03918662e4c1c48383040a0ebe11d82990c5633a2102c387070a45f466e83a1007230cc5c98001005a335407b81f1071208143a4871304462902125c03918662e4c0f88385070e0e2412583af180601e40188cd506662ac4455821b04460ed415f82050e921c4c07a80f7193e45f466e43b580720ebc03c8333180630cc1c28ab9058e347a1d7c24b17260e141c486f703df0e141c181ef066632cc5e9819b05d60dda125c039070a0e1c5648333000201e41258c9e866700e4619808f22d63092125c387070a2b240f78cb305d60e1c1c28ac903de32cc01c8c3316460b2412541ef807230cc13282e6807342942a98c9f172a300c0f782e9196600e40de81c517a606840bd820b060f0cac173d16b190d082e5c98385070e2842104c2c302f6281a0f7c38907060a5c6e2820f206d00e601c8553193d00e60f78b93070a073c0de8389070600e41048a5c8073082c5c981cf037a0e241c182a5052e00e4674823d14be296452082e906a232ca105cb93039e06f41c383890706296c104c23d052e33a401cd01b007107be5ef8b9e835b07c4026912a82db04bc1c386f906260c5c19f8b8281f7) (ReplayFast.packedGroup 6 0x1a9604880150ada0c9418c85cb046a1dc432ad083047e37c2328d0fd1f9e414a1bfc37f052220ea1bfc37f101e0764225882f0a4617b62fe85db8e0611bc7e244b7903e0aac41a437f889620bc2918577003e006c00681e50bb6207c1bf85ed107a1bfc3338291107617f423786370f9a1f6c35284b710460d9c0b18347057214ec0588d2a8c6f1bfc27c8546896f0e9c1d486a50d4e12dc41b45ed8522148c2ed83210aee007c15c844b105e0e9c41d85fd0e0611bc29d8623170e20ac41181af106d176e2ed831b1079176e1d283a9055620d4225882f09e20a4441d85fd08de4682268cc130a8d1026094840909a1176637f8703131510261488395064a00542b685cb0bb2079400d8573001a176c0d481a50162070c0b18261051a102488845db87460e940a38bb88bb30c6411a44d18252006c00680ad09a1168e238848512dd163642682ab10c513461d383a3089213422aacd4b1a92351228dc3a707522c42288c5fd22ed13462b28573052217e2218c8f71092240412c8ea10fc104a6094860709a10e7e00d800d016104a61d483a70862252c35a891f06fa14fc1cf8523104e077422589410a2224f423384d1017a0e243858c7b0d5a215437c894502b204a44a886ff09ea0ab44584129a36219bc487894709da04a4825854888630e7c291882703ba112c4a08511127a119c05e83ff08a210c404a88b088a31e743d087a50fa631a4228439f889625042888827127a119c00d800d074e44244a5839f10aa02bc80345118bea1342285c4f312891346268888089c70eb44a244d1904e01a44a7844b128211cc05e84d11296077406f872b0fa6414c292894489a30e9c1d48b870d5a215428c85230a6e24f404987708897184422544bb8d6a252a25cc3bd21ca13bc3dc444b874a0e9c069845e881315dc2b28325063e19821cfc1650a350bde17b82f302ca25e41cf883307460e9c22488bf12b2149c04a847d1c3d0e7e45f82f705e605944bc816312560e8c1d38409128a0a541cf440987460e9c3ba88e705260e7e224839b8aca15cc2fc42f785e605944bc81631256070c1d183a70736251417b88330152256445f852706a23d347b142f78e0e023c17b839f12ca11c445f835122610e7e1d283a708be18444738775117d0e6e04782f302c624ac1d283a7073620cc1cf8291117e239c12283b912ca0fee3028456877343f48768c2a873f0bcc0e1839b10660bdc0ee808f074a0e9c4be8703090a11644b285fd20050e6e2b28573052a02a42fc42f7874a0e9c05d80bd05ed0bce179836511fd0de60698fea86cb078409181a486032454155897485ef25947f588e685e70afc2bb85650ae60e941d382f30cc20bdc35786cf0df61b7c385870d117e25f42fc894506b641d422b8757106616344b242f7857e15942bb82f30cc225fc00f83a5075224ac15d81e1034a069c107814b028e04ec27189750cca13c454e82f7122a0a947a38f35059e3a9a17bc319128a22341a781df0aaa08fc75842f3857e146c4bc8577003e0c7448a82b90c4624ac35382a507520c9408d894512ea0d3c33481b10ead0b960f08b7485c316442fc42df85be0b3c01642df85be38fc1628e2c85bf0b0c1688eaa85b71be4288808085631b0c35e86f8855f13e46d840f38cce03ca156c1590a6a0d6404b8fd684ab04e40d142518a4e29c2127c4f90b8a0fea126c5270a6a14c451b42498b6219bc8b642278c0a2d7a04cce31013108962ef85e10df108368848892821b03840868ffa84171cbc1058e5909723982105c4bb097a3d5a104c66f09c9081e21f9196835b38f41618ea882f30324061841282eb03248e3411b826219bc27d84e482070764294854c81f3077481140e18cf6408204cc0991d8502fe2c79046813b1724336408b811617b412f4081a3561272017c2c9059e0b4c725402d805a0b1c1668f38805b39841608e56800300bc000803901c2027466086c922d63244081802f000200e437a81cf071234d42c280f9010202fc5838445086e2f8c7f38d1504ce01cc0168471161102fe69a80f9010216148b58c91005e000401c8b93070e0e241c180bf157a2adc2fa844504360a745f180d71d45020604e8cc105be34d407c858522d632440178b9303e20e141c38523010202fc55c88a1156e149c126822504362b0c1038b4d0e92442c6534081805e148c20c916b1922000401c85930dd607141c48aad04ce149c5f18b0d0082147c2f180810bf1040e04e8cc1005e0e141c18bea81f300bc1c283870b4502760008039037a07141a6809d182e03e408d810302f605fc5f191891a5d046e0d291890341040e01781030f922e4c1c489fd0436275a081c0f9013a305c16682c3188e0b9465340f9869a000401c86eb0dc61b3c2c983b90dd60d3437186cf0206311c04e8c171a6a0b44017800100720e140de81c517c606840bd8a070812348c8bf8ca723160cac648409d805e000401c809d01c3419c623409d800200e404e8523000200e40708385005e0e1c59a8ca705820d340de81c516ee03e40d3825081c30d3437586e30d9e000463e8038813b31f4697402f813a329c01782db182d00be070802f013a329c37586e30236311c17286ce82370274653917f1a4600bc69784ad01c233040bf80f7057e00c408d90610fe63bfc8c38d3481c3027416b8ca6805f)) (q (ReplayFast.packedGroup 6 0xba17bc5d9024e11940c383a50752141423784d105ee1994333830085ef1a9c1be82210fb634e43e6886122e614ec17b8373046d13462ec812708ca141423786a706fa061c11087bb0a4a151c3e687db0cce13442e086a489a308842684505853e0df40c3822112ca1eec37186671a7212ec42e44658d4e0df40c383a5074e0ea441987bb0a4a20d425b866705c61f6c3e6863708de439c41742e38bfa17fc417844b1035049e0ae86a706fa061c11081dd090a14743e681270cca16041714127824e061a171c7db0bfa17fc2c38964824f088428e87cd024e0b8c33387db0bfa17fc4b3844b11d10b8e110851d0fa61f7c24285050c39049e110851d0fb21f340ee83a507520b8c28287db0cc613a4093871f017602f423245058bfa17fc232c6e308961b42171c2210a3a1f340ee86670fb617f42ff82e3072600ba171c3a5074e0ea487388e0835f17641be8187074a0ea439781af12b2257c282895d10561eec29286a720a60b8c4ad41af830e0e941d383a9035e1c74232897d130e1eec873898288cb06bc38e844b08ca1a9c22585d906fa061c11083a5074e149c23d85470faa1c8c32886da8e47199433386d1100e12da232c97911d620dc2988fc8835f1764391802f0e6617f423281af12f220dc2988fc68e8339d411b4733930e23b4398c46304951cbe14f871d0e621cbc39985fd0c0223b2399c5d9044206bc4bc89870a62118c8cd4653874a0ea433286670ca51cc62ec837d030e08841d283a912b2257c282895d0f76149423786a712b60b8c7ec472f8bb20df40c383a5075200bc397895912be14144ae87bb03be1494353895b0fee0b8e15587cd05c62442397c02f053e1c74391c5d904421c8c0d7898703be42c20d7c52708c606ba391c6d70bfa261c0ef846302ba143238ec5d906fa061c110896512de25ac4aa87bb08f6149435386e30a8e199c3ea86db0bfe2384483802e8947112c17f418784421c744b08187131611ec4bf85311fb21f4c3ef84a30e5d061e0c383a90e4631ec4c447238e3a25841d28731191625cc231897f0a62088414a82371cce1f343d28cfd0e45061e398871d12c20e941d381870a7a26243998c8b221225ca399c86b030e26240ad874103b225fc38e89610a6215dc2b285730ada262c2ec847b2366060c3ec81130f12096418f8237198642420c3c86b0e3a258411085770aca15cc2b683a707521ad449c81870bb21cca0c3c9390e8221ac0ec873112fe1c744b0853104420e94645897308c6061c14a8b588e8321ac38e89610aee15942b9856d012e4242399c2ad21211cc641e87330e3a258423e897f0a6208840ee85490fa61cac04a910711de112c87e89728e5f176430e471d8e6217d42ec898b09461cbc38e47338aee15942b9856d21211cbe2fa898b090a1cba398c97f0772262429285f50bb2262c110851d0a8e1cbe41e846f053e25ca394c4850c391c8e14988ee8e4317148b74719882245ca288c46f0a211c56234847f12dd1bee1af90648def17fc5bc46ef8dfe2b9a375c60116951b8e1d283a912260aac4b344b7874a0ea425b46d1874a0ea446982ab11d11a961d283a911220aac43d458d874a0ea433286670b19194e4c082ab122d154e2fe85528ca317ec22b461f87e63dca2f6c7050c3d088627784eb044213cc4ba45878896239a200c587194908861d283a9080105de0e386f8806b00d42c38421044205da2ccc163068514ae82683d307d23e5a290c2cf059a39f2285c3a3074a3192282c5ff0bfa2374225895489c7198c33290a112b5128e2ff85fd12e6112c47744539cfa12c47d7440980de2ee217fc01b0ae6097c3ad424b8a4e412211bc24b07460e941d38f79128211a4204893d046e21545c3894b07fe138c7ba4237881224f41d2824b074e3de44a08469005e236406086010a160e042bb801f002a0e8c2b683a903b214d42a487cd0f4a114c67e83bd1296251c35a845105560af44a28157046e243c1d687191e060bfc79d4409874a092c1d38f79128211a401788d901821804285838107520ee425184bb1296215429481d90a921f343d2871908a6049c1de8947055613a4487866f081112ee1dc801b074614ec054822289470ee44a5824b02ae056c0ae8855123e14ec1b787be877314dc28d429f874a0e9c7bc424b805e0a7c00f8015003600341dc85f5049510264a880f311010ee61dc840888a30e9c1d48520889313ac73c43b9904e11240ee802f11b20e9c1d488b1012a441c1dc8727048a1e9448f8cfd097510be2958cfd07fe1e9c3d284510f8a1f34217854d0a92128c368850488e7077406e4449890a11c44a7840982e625021bfc1dd090a36020b9c3a5074e0fea017c02f051e00bc22481731296146c29b840882e705cc42a852903b2112c4a0802f06fe1024224c293129d10262b285730e890dfe2fa85ed129d05ce01782930aca15cc1d183a70bf202a4094c53b089100be094840902e60a44239837e805b00bc01644738aca15cc2cc437f85220dfc291844b10ba21a423985fd1f8d168e18882348b3314ec2fc4173825210241bf8523052205cc00d800d015a112c84a85991176232443886530b820c94466459983aa112c1d383a9012219444b790fd0b461ca439587390fa63fe42a689350bb21ad41908987120a0d842cc46518122112c35286511111) (ReplayFast.packedGroup 6 0xbe11b802f002a15b411a801b04420e8c00683a5052a207c037881b0a16086c3508d7d1b060f5c6bd412985c6006c41d829f074a0e9c094818685c7003400a80d7055701bc0b9c2210a16006c1d183a50d422ee2092c157112e21ec0b98813055611b409242ab8036061c14fc325046d05ce1498875074a322c4448601003608841d4811b0f522242093c157003608841d283a9023605cc44b887b1122049c6458293111221d4131c6010f51049e093881282e700540ab856d046a05cc131822100ce142c00d8565074600341d483230d361a840a58fd51dbd098e0348832830f08840c14173802a055c2b68235030e006c14a8237074a322c11080670a1615941d1800d07520c8c34d86a102963f5476f8172830f019c00a81570ada08d42b283a3074a173c0c38239212a1b4a0d7c531120d061e7848b9907ca3c020c1c7070e3105ce1108965117e3fa447f4157863a006a094cf790e29049e25c812582e62222057c7ad2191007e37386ce8037007c0c382210aca15cc057801b024a098c42c86ef0fb21e2417985f9052a08dc1af8756824b02bc00d829f030e088437f812510ba25946b187d30fbe061c2fa8715225e25ba092c4690bea172c092822107460e9482641258bea172c1d183a501f3054c5dc401b815e006c14f84ba803702bc0f1801f024e061c110801b0ae6248c13183850eb6058c251830112aa3d2409287d10f7a097c0638fe109fa256c15584e3077a1332057c0af003e049c0c380f91056208c2fa875b025220ec85182e31ea200ba07cc015074600341d280f90b96102207cc01f024e17d44918157030e0884240841101f104a62b2857307460e9c09485f8815f007c0c380af10b2203c0ee85f510d206bc7e940af803e049c0c3801b074600341d383a905ce248c4ac8263105602bc35a852d0dfe056c240853d05e602447098d6703050bce00f88b685cf17d42e58015074600341d284088557007c4ac8dc904c7007c09383a70752248c35a895c803f007c155817308323d22092c6ff0a8d007e00f826307460e9c1d48f751f3204942548fa10d8e3e72092c3a3074e0ea47ba84af1f31007e131853104c6007c1d683a9024e31ec0c386ff0442151c3e7879f07520e9c35a8851115a025c219401f855605cc1318419024e061c11085770aca1bfc2a387d10f7a1fec173892712d6007c29e86af024a192c330836b1a82244a092c6af06de1d6c0f08163070a1064110801b0ae6003412f81250c9a23ec091836b0342244c058866705ee031c7f08966824b0e8c1d68f7e803f049c49382ab04c6061c2bb801f0aca0e8c00683a90d5e1c2c179866111f61b3c326836f024a288a179c221063e0db411b88bb0df621740b1836485cf061c37f82210a8e1f443fd82ab04c6049c1ff865312620bcc357870b05ce1b3c325868685cf194c1b682e685e7049c4988419044214f4657815685cf2edc48042ad8dca1b3a131c263055710641cd4263917e061c131870107520e9c093892b0d6a25e411082ab10c2058c1b782f30a4632ba155c15b0a5e0d7c2844263824e24ac1d483a70d6a25e420c8237052a20cc1cf815710c2024c0b9896507fe119c70d4157805e0bfa093c1270772146c291815704c60e6c1108295046e0d4c7d94263824e146c291845103860ea463d83b9030e2164155826310810aae1d283a708c6116442e42638dfe163411085470fa21fec2e2868a82af049c28d8523075231ec1dc81870442055c42c8861101e1bfc0ee854b0fb21e2423e858d04c62edc4244263863e405c11b4157824e0ee428d8523030e088413181570dfe07646b187cf0e72417c47b831f0e81055e0c386ff02ae08dc1a981270a36148c1108fb282af098c00d8127077200341d48c7b015e11440ab81870aee007c2b2831f0cc20494155881d06ae1cfa155c31f0442374415688a284c7049c22881570772061c4ac88330dfe123c1a98357046e0c7c47f41af874a0e9c2fd85fd08ae2172093c187024e06bc4bc88c504c617d44ae42638dfe08842988263106e11f40ee84650a9e23ac3ec802f0f124632131c3a519160a544b5823708c60d4487b41af824e06bc1738237052a061c09381af0dfe0c04173802f046e112c3dd801b02ba1a9c00680b106e2425413182aa86e3061c1108577003e15941d1800d07520d341b983710a7a19840928a230c9a10c440e42ab8dfe22dc40b847d03ba14340b988ba84c73e0400d83290ae6098c1d283a9096e23744ad8885048a0aac2688910896f3e0400d83290ae6098c25b86d1103621d4282c6670e4112de110824508ca204c25b84d184363b8c267d1291d75119623e81dd01f2025489c444b80360ca42b98263001a256447388bf048a0a5441980b1111a42547c08fd1012a375411c8de285cf0b9c180c5250a4e2562173c221195d06be2fa8127830e0e941d383a90bb206bc093897d130e1eec292898305ce0c0401788ed0c02439c4b7430184423ecc1a888c885cf0e941d487bb13060aac48c86670d4e14941be8221074e34e43ed88690f9a1fdc0ee90e7097620ea093c1af0bb20884093830112d6112c14f88eb05ce20da180c301207211bc2fe84650442077c8bb4465805e23ac06090c511890c0623785fd22350bde24484ce824f1764110812708ca0a7c17b85fd0bfe25944708525195e))))) (q (q (q (ReplayFast.packedGroup 6 0x814425445183fa07ec7c4807703ee159c0fc856f052a214c21887570eea320c7718e930efe219481c86ad107e30ac11d885b09263c8a14ec1fd03f63e2403b8019001602b414e845110a62034229886708ca119e18f815c88cb07ec6fa85f5012a215a229c5ff0e06415c3ae872888a301dc13a81fb06b237d40488097105217d414d429d8016006405681fd03f63e2403b8275071610c46fa829d0bea3c742288091012e20a2228c85708fa2032224c31d2121104603b840984ea0a5a1ffc1f703f23bdc757823b0c563d921dcc0130ade0f3a1bdc12f06250dae331911c868701dc10d831d11490cc603b827505310c0610d886c840b07dc2b381f90ade07ec7718e930476081479142d583ca448214fc1f703f207ec77182391d2509ce03b81f703f223cc485820104363a2212ac84f01222082102c31b0b9905760ae820511520d84427420586aa0d5c421415d913e23cc1ac884681af04c486b4077860201dc06b815d053e11c4408415d86d60a4c443846f1129035e03b830101ae09544088293018e0814436887f112a17ec37381df02ba21f41a890be82bb00bc1a1815d11260d3441f852921ed0956147881081af01dc18080d704e60dac443887f052221b412a889484e7035c03b830106d607dc0fd888710fe02f4148886d112a1c0c2fe827306e63c7475782671a1509ce4368ac7107d035e139830100ee0b5430a838b01ae0a8216ac29f017a2254383886d06a244042fa888284e70c0403b827303fa07e40fd82d50c0e21f414681c3234d0b5603b8894853f0dac443427383ba0dac0fe827321ee154c492802f12d214a4311885a84e70d341a1887c84ab342c0f6c1f703f609a41358e9682e714cc45e4077860201dc0fc829303f60a44303828d017207b412a81f703f218ac6c381730bea22bc0fb81f91276393404a8deb0c92376a12ac1ed03f207ec18080770c0e0a340e18291052607f44128815234e20841a890f70bea20a4298883083db0c0403b829306d607b441684630bea20a210ec37506c907b6180836b00ee11f423885f512a501de2ba83b9060201dc12a827303da0a7c1a182d5064a087216ac1fd03ee07e40fd850f028e0c7c192831905aa17047b28ecf1e863cb473882c704ca227a16ac57903fa159c2ba856f1236424412c893706aa3b2214fc39504a907b6180836b090a07b2139c30104aa01dc1b5883912da11c41ca88c7068624cc14f835504e50a7e46381f71d5e0804139c31f1205095603b82a083db11bc416407780ee00bc18080c7040a1b9c36f828f06d607dc230853703da11241bb86cf0c96095449f894d115e23d4100846f1d5d0956180828f089209cc180828f0892031c10285fb0b860952139c1f7118e219c481875704021e0c3c08eb30ed61d6416a817d04e507b629b8301018e0814379838903d9095630c87ed181d07b605481e302ca095407840778602031c10286e70de617ec147836b07120a7c05481e301e2057403b891d127e253445789490e0611bc30e87e50ee6118429d88f506aa2d0c12a8411121901de18080c7040a1b9c147829f02ba02a400c836b0ace002c03b85231fb6088a0aec1fd03f631d203bc301018e08142fd83ff08121c141bd841906d607b40ef84510eae41f44058969124a1e1c3bf85bb0b7a0574353877d0ee61f6c86e9015066218d403b85dd0e351026180836b069a0d0c204845183be176a1ffc301051e11441a6834307fd1146180836b12da11a487b429f8602031c10285fb08921144225845303ae0a7c4c287570f0e1cf42308903203e25ea14fc1d70602031c10285fb20fa170486387870e7a17ec0eb907d0b724384180836b1f6611bc275896912e20a7c32e896321e623e2229c30106d6216c433846f21ed1146180836b127e2534429894908de14a40ec8d808897112c432852510bd112e294853312ed11261a68343086222bc4298359123910c6218884306a622a2218c35106be213a208c1fd03f207ec0e081c31e1d102645c835112490ffe463894d06a224ca1a1c1fd03f60d0c1a281c30dce08121dec1f703f219546a38d448773159c2fc43a78ace15d42fc439f8ace15d43a2436b81a61844102430186d60a641d388db073e0dac46b830121ee14c44714301801a0e9c46d889b06d6235c2bc85670aea15bc383847d08c6206446f817509b6180c422802f012e0c021d3c5f5074d0ea60fc83a91bce08ec70443a983f207ec1338ee304763c8a1d3c36b05310e9623e8e0287473c1c701439f91360dac46b835106b623541a588ce87371ab4367436b86d60c64468436b87360dac46a81fd03ee0c7c4678873054a226c100901c87370dac46a831f119e0d5444d4371843a170475a436b83fa07ec1b48f88805f05bc017434b83fa07ec1b68f888603236c42288d50a6a2a9217fc00d03ce048486d911f013e03c217bc4f322f10bce00680eb18e10b9e1a3834305c717ac67542ab847a08fc747429f8dda1b7c3514237890226e2110ce65100211242294187807601ba0b9c7071f7d055e11e8e448253003435986b71d71049e1649146824b380c7b1817d1cb500be0fe81fb0d720d2a00dc0d3064a032414b401597160682006c01b053e00341109178801b04a41718125024e00540ab800d005e0aac1d28c8b04420e8c1d38187195e3d2429191cb02e5) (q (ReplayFast.packedGroup 6 0x308447c40ad80ee05cc0c281eb040a091425d81ed049601dc0c28205048a07ec0b98f1d1106118c40881eb015a136c443424b80ee0614102824503f605cc78e847d03da220a102c86d03d602b410284db102a07b4459847d02e60ffa102c0ad0aea07b400c8413170e061403b88b311721cc446141ed8bea07ae198818502e601dc0fe81f903f607ac0f682451dc6123c78c41ed83d606140b9807703fa07e4436821b1dde0a9418f889e83d70c640c2817300ee07dc2b381f90ade07ec4528879048a3b8c25c8e92830b07f40fd8f89030a21f44548173063e0c641394185882207ac2fa818483d702b40c280a903fa07ec7c481730ace15bc43e8331053a119c4544185874e07f40fd8f89124205cc05680190aea136c14a841304f224745c3892f0a4e43da0b9c0ad03fa07ec7c4818503da092c13f80a902e60d4410284db04f105ce0b98185015a09fc05481ed03d624ec26d8463127d05ce0c280ad04fe02a40b9427f830a02b413f853b0f7e06a40a38b8a84ff092c0fd80ad03da06140fe8f89074e136c14a8c7f06a209e64928463124109de0fb81fb1d36151474c424b849622cc0f685f51afd092e05681ed030a11ec23188c709b622e20f6c0ad030a09dc29d87bf015207b4125816511861c0c03b85ff0c3a1fac3be81fd03f63e2445486a7015a14ec0058fb7117a0ff429290dc83db06140568277015207b213bc39f0497061405681fd03f63e2400c857504ee02a413c83a709b60a5413f8413170e092c0ef891c84ff09e4056818504ee02a404781fd03f63e2403b80190aea136c14a8413170e092c4928921125e0304217892884f302b40c28277015207f40fd8f8900ee00642ba88a9118e22cc26d841311722e1c13c424b80ee0d4449d893f0496252213bc27710da07b60fb81fb03da283c6fc42798496230a13bc27703fa07ec7c4827906e207dc0fc81fb0c563e3213cc07703f6231c499824503da37e213bc5670aea10642fc80ad083206140fb80190aea07e40fd84db052a104c5c3862b1f1a22bc3f888c284ab03247f34205926611ec49041eb929a11ec49d41af88fa06ba0c2c077081207ac0c2886d06aa11920c2c29f03d601dc0fb81f903f60c94102821b030a01dc10d857903fa07dc2b381f9063e227c1528e87059e1984779420588a20d5418f831911e107ae208829f03fa07ec7c4807703ee07e418c88a910fa242c10d8185899e17d472641738ace15d414a85f882bb1d5c81d827e815b095405681fd03f63e240ae8431063e22ba056c255108607640fe81fb1f1222a40ac8205015a07f40fd8f89115207dc74f832d00ee07e4744827704f205cc4528185063222ba0c2c077070207f40fc87070eae1e1c3bf81b506d61f6a0b9c30100ed02b612a884303b207f40fd8f891152081403b801903f202b41a18eef065a0ea414a81eb118e17fc0b98efd030a1d8c13f80b9085213844618b930af200740fc88bd093a3be42448fe1118110a62b385750a6e17e20c2c77d0e7a1f5438181d903fa07ec7c488a902b207e48d98efd030a152c4598537117a230c25385068753210c03b81f9001622bc3ab87870efe1df481c908911720324198817507fa3bdc1d288c30816460c4598de70a6a10a477e8fdf1de90e96294902a868701dc1d481fd03f20384460834306320cc21a1c295115e21b411d8343119613c48c240ad84aa0a7c0568077074a0ea618088a4874b01dc13a8319052d02b60058019015a205442181f91bce024c1b8c5f511650a7e8de807684ab08140fe81fb1f1201dc00c81f9001609144278255053e099c1b880ad1042379c05d8279074a24cc3818485158d0e960fe81fb1f1217d41d2892086e307f40fd8f8906e221f42fa862b23060ea21b8c1fd03f63e2442781fd03f63e242b3856f06e2114c48e887d08cf12dc1d4445380ee09d41c5829886e301dc0fe81fb1f1224cc2ff80eb06e2247423f90e086e307f40fd8f8903ee159c0fc856f10fa12dc6bc429f84aa07f40fd8f8900ee091400c800b053e023c05690290eae247414a829c853f07f40fb81fb1f12213c03b82751bae025c49085f505320a760fe81fb1f1224cc0fc81f71d1201dc43e821b12160c6c1b8893684ab07f40fd8f8900ee0914427835f02ba0c7c48e4205853a095414f820488a30c64452429f90da0a5414f81fd03f63e24233420584aa21b414e825503fa07ec7c4807703f20c7c0ae8ee3040a086c452429f83f6004c005829f00de361214ec25503fa07ec7c4807704ea07e4457886d052e0a642188ee30eae086c3bf88a52072038461583b9191622e212ac1fd03f63e2414e8255123a10c40fd807703fa3e2413a887d09760a6212ac1fd03f63e2403b81f7003207e40058451015a208412a84531bea3754499862b1d2a21f2228c1fd03f63e2414a887d08ce01dc0fc81fb1dc6086c251429d88a20d6414e807704ea07ec2498299097621fc3ab87750efe224c81c8c2b110e42ec8c18883012e37d225dc1fb03ee3a4c0fc8ee3047618ac791449388a20d6414e82950926128e0fd81f71d2607e477185670ade128c25cc23b1e4612de19285cc89470c6443c449383f60d640fe8f1903f23b8c03b848f84360a94232c31f10ed114614e81fd03f63e24228835102ba0c7c429445180ee114413a81f903f63b8c14c883f0436) (ReplayFast.packedGroup 6 0x71c0df8453034602ac2a0853f0782305476b848e87830f0425584a91846162c60244938d2e3e12244c523038e06fc22981a3009a123c26184c10911123e61184ab097e305439d8c0489170dd41524489888a33ba229c2a517f2066c08884890096122c24784530b26124a247c523091d124e29f854316e607440df83b717ba03c423889ce89172fe4088804b17c212840a58be489130a940cd83730c5607440df82a1028e03c2229c04b08a60134291804b091e10dc5ec4465897e337a0d8c1b1054a14fc292848908ca0dcc56f44898a8214fc57c4465836213b429282a5069a013429f854315da36c423785f515f906c629f8af3054a0d340268523037e071c2a1837315d62b6c38381b10346023c0548c37135906c6152834d06e62b6c1ba836f15a6148c088854115e22b0438386a703be06c456687570f061dfc3fd8773202a0c7457b8c6109e2122c164821c88c7150c10342a58a4606fc0e381a517f201340d3808f0f7e150c21f85f5088a272c15243918a7e150c6548b72854b14fc2a18d0119b6344c28084a916e62e0468589ce836319a415281b10721114e2808be0889330f42808c44843b31240a58bf2809b148c0e38449043a14fc02684650892148c229848918c2107c5e78462883f150429f8bf918963b5c20f44898892148c244445388a6149457482011521114e2298ae4891f06fc0e381a3179604440254489837e071c5f68c290345119e0758037175a01ba232cb390a4a2cda231c53f188a30d45818c3c88a7080454644519a5a0b4c622444b8a0212b45b842fd85fa308c5f982c917f90bf617e8cb1058e3152224c04d0a7e10862108533232910865148525144d013e2b885630bf101365e7804d083a108466d8bcf009a109420e8bed17b901360268cd7084e3402026cd0108562fb45ec4029809a013c0144431800a2eb2217c4f51ac510a624e863d0d521b3a208cb93199208ec61744098c5a40ba1ffc087029a20120b7c16f0d722efc1a3808b03561ad2138c27d0dae43fa00ec01d10d903060608270877b049c0aa43a980c231421d3c0931f790e960b786b92246126c1a3439f9d6e0b2c74f439381a200821b2c37502ca14e41b2438f86be43da1c0c1e1038206841b8c09f014a049a1b5c01d10fd01962b785ab0b520194010434b8b9204a4198817085ff047c17f409d8b5a409a006c00d013907fe00681fe868700343014331801a1ac20b4c00d02d107be00681ee82670034099432d801a4492176c00d0cd90b7e0068fa8811b003404642a7801a182214fc00d0f850a76006911684ff003488c4277801a447a0ebc00d21b505ce006860a82bb003484f412d801a413a05bc00d016d049e006812c804300340104031801a15ea017c43b179900960188633024d007600e827f015a01dc13a91c2803b007418f827e803b0064012827f069622a400e8b93015a0d3403b82750ace07e42b78299115e0574421870b08c2075c1c687830f0e1dfc3b7877d20721b6484488c1117215040ba802f21761ab445986f90cde232c2e885c508ea3c42017c3fd11861a9c1d2401d8032229400e802e804b00940b9401d80320072101cc1f1ae905ce03b821b00322294017c019113e02b41a6807704ea0e5418e8299115e232c0ae870106ee210c1c7802f0f0e230c39e81731179009600c80770436007618b88a4803301dc13a80ad072a0a640ae8019001600742fa80b4803b01dc13f8317064607ec153801d04360b7c48d829f02a6171427c8f2e803b01dc13a80ad072a0a6413f82a70602057417682eb003a054c14e8203004a09143668276804b0a740fe81f903f60cb41338ee11c823bb40128ee6865b07f40fc8dcb1bca37cc0128dec853b01dc0fe81f703f207ec7428e871c56374c7488e8f048a00ac012c4bd172d007603b857903fa00740fb81f9053e0ef4012824504ce0a747438e2b1d2200bc5cb84b3093a3a3216fc077048a0b7a180c07704ea02b41ca829684ff003403b8275015a15e40fe801d03ee159c2ba856f03f60e5414c829702ba18ac3128377005e469c36485f50386460c3018fe71716051c0a9917b1d96112c24e822111fa2fec13f42df815a0db448542a780ee09d4056862b15a109de14f80eb00ee09d405681f903f60a9c13b839505d60a640ae82df1dce151477242df80ee07ec10d823b1c9237fc18b817d109509de0fb81fb04ee3a5a153c1f703f207ec7988ee904763a6a14fc1f903f607dc7458d771ad10a7642785f5012e248213fc0ad069a3ecc4a14177838a05da01ac4a9006909e61a682de84e7077c1c9426f817a4692131c4ef04c5092e3839172840b191415341ed8cd643a2065c00d04ea01dc06541eb89de1baa0c2cc79183105ce0eb90f282bb02b41a6807706e605cc0c284db03d6091445788b903be1d5c383860101821e1c0ae87d5043622940f6854f08c60dc20f6c1fd03f2038446085790ace15d42b784f1089107ae0c284db03fa188c0568373069a01dc0fc891d124a077c30080c102ba086c48580e1125a07ac69f84f1063a24da0f5c1fd0c46136c2fa8278830b02b41b9841082e702b41b9807704ea0a5c0568373069a01dc26d8173115e308445c4173815a0dcc26d837502e6080426d80ad06e60d3403b8185127e30ac137875e830b02b41a690c082e702b41a6807711ea))) (q (q (ReplayFast.packedGroup 6 0x315466782cd184600a469b8147177a0fbc63e8cee8053052c6114027800600a461882d318023364014800318620b4c6008147004e1294014802b009a01440e88541037e2e7403a8cb500e2242465b8bd1197a03c426480d9139901d601483ef173900ae05f8c9d000630c41698c0102020afc0268051009645945e84029804e000c1678029186a0b445f9821d07de3392014c2cf05a22fcc026805112122f140a3821d009612941ce40278006009c6228d2d059e32fa013c487180e2fe40d8400380060afc1c881170fce0afc0138dc51779009e15f906707e233ba001c39105ea0b440018bd1057e083a001c53f0a8208ec0e68bf107220bd41688cbf01ee18c41d081170afa009c15f802b00ea32140f9807303e21d0c0018029042907c602680510a7e150c2ee802f197101d61c882f505a20afc03a9067196901d629f8541047607345f8839105ea0b446498cb900ea00ac65f81170afa0afc2d081f1042b37145ce41f18722045c014878d0a7e150411d81cd17e20e4417a82d1197e03dc1d082bf0e2607c43b38309050208520e6c0bf193a0b445fe40bf839a0b1416182c106fa308c62a80bf193107360e682cb05460df466742a3839a0444151804d00a22f9c17e41cd854603d40e642fd8d960bf21cecb91178a013402881d1037e150c636843500e231040788c3d187203644e440bf817e31520e6cc0106fa073461880bf05e90e4615f8ff086fb0134363805081eb01343668050813703d404d436f854a2ecc1ef8d16839b073466782c119610c6e1b982a0859316ac2e742a587c60f6c5d5423b817e32620dac1b519b60f645d5411d87ee0f7408e8bb284271e3c2a0854319c6334c1fc8bc31741073616482cf193906d61e983df174106c629f854105fa2fc42288c14823316fc2e189e68137175c221404d813604640d8809b02a60134109811706de0a920d8c1b50362013408b85c50549047608e8cf6836b0a9404d804d036a167c1098117039a08ec62483ed186906d6026809b0cba084c08b82a521560dba0d8c1b50362160a026c09b009a1a648e241cd839a06fc18d837d02aa026c8a9811704260e4411d82a5836a06c429f82a48723026c2cf831b18821514624437d99c2026a1b7c2191a0608f45c8431b9a76026a152c9e10a522a7a0fac3f1022d06d604d8c07009a07440df85430b2217d40da81f519be111468983b7054907d604d8c07036a130425a8c15029634920dac4ad095206d402685f503620c6c04d81f5088a0dbc025807122ae3044606844d18110dbe0e881bf0a862f748ad82a581e2272a0fac4a9009a17d40d8831b0a7e336c2378a3c836b026c36481b10dd2071c2a18c93040e12341a48c89196a30145ea8c4304d206044f78ca08137150429f8543036a105c24680170932026c0fa8d2d095233ba0fac4ab08c9026e02681b50a86081c64983fd0bea07440df853f054a2bcc5b983911702323c5ee81f504ce026c4e742a5836201342fa81b507fa324c2a182070a5207440df8543145e28e44fa846f03ea323c5ee899704ce026e04d8c40836b06c40da82a508d20c6e18d852d0a7e150c2998a30863714fc2a1852514610a961528d1317f23484261848e854b12ac69041b58362013429186e90dc214fc2a186cf0bea0d3415281b5145e28dc51c850308de17f43108a2106d2286c1be8543145e17f423787030a8228d42ea86650cd228ec18d8a14836b1ba4370852303621b3c1a6804d0bea150429f85430a5207645be8b7307222e0438185fd217e28841b48b5d06fa05641b7844f16761f540da84cb0a9d0dbe29f854316e60dbc3f587ad152e2e3c4e7828f16390dbe29f854316e617f4381861c854b01342fa82a50a520e4468042a5809a17d40d88543147228bc2378d0083eb17f42378703217a40cc39441b1809a148c0df81c70a86114c0d180a9091606c41b78489073a07d459e89b908e234020fac1b106de0e7468781f5009a148c0e381bf08a6068c05582a505a615fc61e436f8d920a920d8c1b106de122c0268523038e06fc22981a3015202ac2a0853f0a860f0424b83bf0ac62cf44dc8fd50f810f060d8836f07fa013429181c7037e114c0d180a90a7e150c1e0844916e61f044e743c18916148c0e381bf08a6314a1dfc5410a7e125c5a7841e86df07d429181c7037e114c0d182a5095a1224603905b188906c61b7848b009a148c0e381bf08a6068c05481b10a7e14941df89bd0402268a1dfc525091606c429f8543077e2cfc1008a98877f148c0e381bf08a6068c04782a5069a02f423883bf0a4a122c0d882a50a7e0f041008a8506e60a921e0c37316650dbe0268523038e06fc22981a30152023c15283c103ea122c0268523038e06fc22981a30152023c0d882a50a860dbc1b98b3104022a0a1b7c34d0e0e0dbc59e8c3713710dbe1a682c70eae1e1c3bf872d0ee6405420190fd06de2702201c36f16b50f061a6853f0a862dcc4e780bd08e20dcc5b183bf8e0e44c20fac45303ea30541e0804d0a46071c0df81a3015214fc2a1839d181a14045b989cf08e230421cec4530a46071c0df8463034507d61e0848b009a148c0e381bf08a6068c05585410a7e150c6258ed7092e2dac5fe8c230c5e15c42b18c0903ea32b47ea839d181a0bf45f98b45168e2cf42c283bf08063a021e0c04d0a46) (ReplayFast.packedGroup 6 0x13fe12f80871fc113b60fd806b027a012c0f980870611138e1fb8d6e89c30f741ef8d74887310e47fa44df9b2e0f6c6cd44d18032220a267c0a70142049a266c59d07b60f9c70544cb8bd60132264ca6f14ca29641318a6a897b313c1338c96867736c453f433987920f2c2af919e84bb09742b485eb009a09740f98571026219f212dc33b04b60e1404e825b067200ba25dc34102ed096e12e825b0ad244d225cc1bf022e0bea25bc5ef0be602dc24344b58e1e1afc2f98409094d12ce0438d908963021c13044ad8b1217e2224c6fd0d15053e32787b5227903a607180e9006e09fc04f8448827f04fc0a7833903e5129e17686a2894b0164251c70b0942013220dc41b1c3904ce04f8132867717ac19d4185830a3ff48028ec684a741c42f2906304a502d603e80b4894302741e7867302b90cee19d825c893f071c83d449b881a3f9a249c6bf089d018603084550095123e00183ce891b016c11741a383c6068a245c5ef0e1612262f986bf090f1134026447188c20dda183c27500ee063c052830688cb181c13a807707121c3c176804c88c7013407e844d04690c46188804c887b156c33b803081332fdc04c83e90879114e7138d5281eb181c13a8077071217cc07a4451820e41ea227c09d0799113633c867500611126093804a888709842b882bc886b1a3c34a804c87c30fe41f08d4e883f0ce40438c26882f1afc362804c88131a4c34f804c880733ac2b090188803135c02643078712049c154406180c20c1a1ffc09d02b90f5e0f081a0848f091c6f48f6507ae3d621fec3fd1b3e0ffc6cc43fd87fa3d741ef8f6487fb0ff41ffc3dd07ee365a1fec3e51eb10f668d78bb885cf01fc173825a87ab16cc2d143d3838606ec0d241999f9a06646b683f71d8106661f483eb1ae906460cc819100950f060f08fe085a70b4c7b340f585da03d21dfc6c1037d0eae0a6813d00f9053e09f814f009502c603e80b081db03b4072804a8753070c0e4810e87432ca457d439f89f20962169c2d31cb50e761698f6c8697045c15c40138022004c00785c706950e46234847f16810df628a817685cb0b944d4436f8d5a05c2094c38502520132184c167004100960128c9a860f137c3d142fd8112105217ac559209907fe0b281fe85cb141455b42df8902060a16dc27701e1067e0f181550702067c7a942b1870e04bc025424f8dfe0774034824e8553079c063804a805b00b41cf8e2e80bf032c146405b80be016c02542a58292062402542a38d5e0da43674137810e012a086c67b026e2b54086802104ee05ac02542558dda16c412a83cc8007000c1d4409d80060272129c00307fd08ee0018408844b000c8d6421f8006089210ec00305b502060018080842b000c172421380060ac20fac00309fd07ce001830683e3000c2ab41d38006183a0b6c00302d9074600191a8839b000c16f407d800601f20e3c003235506fe001863a836b000c81a4055800601520d8c0031c4505260018c6a8273000c09c414580062fba096c0030b4d04760018ba8822f000c321411180062dd2083c003020d03f6001908081ef000c34e40f5800604b206cc0032001026e001901280e3000c0a24051800603f2026c0030df1012e00181d28067000c8d5849e805f000c1d483cc8053000c0fc86bb0d8217c48408030804f179412e808b2151000e2a18029000600bc0258b53004e01c402680f50a8600a4001802f00962d4c038802707a60f9c67b402f805e00ca026c3d3181100ce0018071004e00a402685430e4a2d4c1e98bd6805f01c4014804d00a2150c22380eb1385000e013803300e200a400185410a7e150c1e983e907ce00bc5e18cf7022e124c67f84c50886026c3c98ca30e6e2fc45fa8cf4805f150c2a08029178601c401383d3009a014429f841b005e33c2038c07101b103d60a4802881b3345c07a80d9022e0fb401340f587aa009e014804d00a23854013407182a600a2013c029004e054c671402789d601c4013811680e301c466d407589de2dfa038c54300522d4c1ed8cd2805301d407a80f7023a2f140388c350052012c08881c680e301d408e8b910362045c03883d9187106c61d581be823b03d40d8811d1f0a1a840fa411d81ea04740148956823b03dc08881c719b6047408b8071036a334a0d8c0f7039a04440d88ba1038f01342ae80508363073407b8b890006013402881c703621e4c3a882a904d61b345ce41cd81ea052c5c641b1809a01442008c1d174d03de0d880f71755071e26284b1177a301c5d741b181ee013402889090362045c1f88cda837f0fc461a41b1809a01444848cdb00e20f6467940f7809a014448480f7022e302c08e40f781ea0134028844701ed04761fb8ba081ef1624350862b043e17e207ac0f501ee045c08e8d1681ef01c41b78cf681eb03d407b811707e62eaa07bc071054a2e9207ac3f907c60fd408b80d980e233ca03ac23b00ea0bd45f390a5009a014469480d91816045a06cc1bf038e06842a1853f009a0144017811703a22f2c65a8ba119ae05ec0788cdb01b226344ca823d089a094a05fc2e9041d01d680d80751fe20ba437481c705b20d1c2c786f303a206fc83c862b000e087c6ce8261051a03c414d407586463fc2015c56b0cc100a62a086a109f9000e07a8002804f0fb4109400386fa000c0268051004e)) (q (ReplayFast.packedGroup 6 0x740a9814700d601b40f789d323261d5c3c387d5005e01ee52b84f916da39740be8e04805f002c14a801314921c1c1498a41003200bc64580d7149a07ac528402f8e1e092435186bb0bea1b1c11d81851989004e315801300320a4c1058013003235e46df8a24802718ac0a9802f1916004c00c800b052601ec6df824680f701ec5978afb1ec2029e2fa8ae280f744cc6ec82271df500be0a9805905262dec07780130032002c00e8295005e0c9c6e2806d070e3bec0868afa805f2f7c1498b7b01ce03bc0098019001600742088efb15f604f40a38fe1053e00bc688856b0b6241b401cc107093900be0ba83c301120a74084810b05f641b431c91a280270064149832300261a8427d815307fa2dec6bc820f20860ce2009c3230032002c00e81ab03fa0844313807b041203dc2e381e700720f241e69149005e449c00980f080f72e4c5cd8239185d004e0c48012807305d482184390072410c03d81750192171c2e4832303ce03dc0cf87f5014e05241de421180320a4c6bc820b96f60ff20fec1e7041e1ec40fe41ab863a0c8c6e2862b042100962e48dc501ce079c00c800b16a646ec0ba81ab22a619fc10582eb185e33340128bfe85d7189c38781070439084614991330032104477d8dd90422089e1f983db1eb9084638782270492013435d86a282cf059c14e42098412137c1fa83df1eb508266cc8f6107c63d6201ccb9b19760fac01c419f866217a41a18415204a19140078f5304120f3a09fc4f3149d04a627583a0803318ac094800b003a0a5400c819e81330bac0ba4019862e0ba423080990296054c275870b052a0a4c00585f50d7e00641088219046203f65c980fc8033079c6459043003204fa094c09902520a54191869306ee189408e4019811e006204cc1290016007414a8375033e18ac04c42eb83ce409420a9043011204f45b741cb89f22bda04cc2eb08c20a54005801d02520dd40f3870b0bea17bc2f986bf0132013409f843d15f636cc8bd80328133072c000917b013200e209fc6bf00160074252813f09450dd61918377070a010c31285ef0d9212d217fc70b07fe322a094c00b003a0a541ba8129033f12241934129833e13ec18e84db052a0a4c00585f50296054c27581e30252432c04780e5017e063c87a807903e904a62918128833f002c00e819f01d609fc83f419f833e066c0c582ff027640dc0a2409b8ad215c433e809a82533ecc094441da1a62ee21e8c18f01d9067e0f38155033e0dc4631412995ba04a4565425b813a123a108cae30a1e4602094cab304c62b62021c70f0c4e1a44094400b8016165410890790086001c00290a517be18946df81f705260a54315862d20e22e2c81b85ef0bea222c62f83d1177228cc5bd84a304d21aec35686bd239205d420e8a1d09f2096a20ec4a709d6096e1268def1aaa38a411e825a87a3002c5ef862b1b7e0f4451243dd9ef63ddc70943d197ce002e2fa800a87970f946b8436b84ce36121a8cddf04d23a6a17ec26b04ca37f217ac2ff1a390abe293853513c509761ac8a0884ab0d441af8a18804f35e48778e8b04d21952005d0d3004e18ac149800b04aa428c106425583ce17bc013862b001603c4141820d944a06641328a3283fb3d4c0aa41df86a20d7c50341798692059c1a5834482733c8470382671d65009e07380ef0526009c036916b09d9009e0a383b30c56009c0a9800b052602b431580ef01ce01ac03683b30bde051c09e8139006602b4073813d053e03bc025817502a601ac316862504aa2f0c109906d021610a209cc08b0272012c013c039004e01e20b4cf1f02d237ec1328ddc82d309a41358e98827305a417e40fb802e1cd2005c2950bea002a060c3c319150236215841d084e3832013c4bd07d232341338c3e8017009c387862b0d9217bc2f986bf08ca023404790a301d6189400584a7029612d400ccbed00f1002e047800b03fa01dc1b58019230604e48d384db03be21f40608886811b1b3435f85f30bde009c0f3808d01e2410481b8b8b02f208ec28f82ed09a200641068886811b17cc2f786c9004e18ac04686710cde09241768c8b00ee134400c8879111e221c23a84ef01f502360a989d0804f17d414a808d004d0936126842084b732bc53f8a8122122a12013d0d3004d08860c289dd0a6227820c2c533228904fe00281390005009e315813f0d7e023c013832706ea0bac230913b230601e42518bb8827f18ac38586bf0bde079c0138625206e03c402680c502f209545dc41399b462e2a013c0270bea023614a834d09120dac00c84d1113211d415740278bea009a019c2f5006614ac7b883dd1f0d00ce54583db0c3d009e14a802706d60064268889908ea39fa013c3b3004e01ac07380ef0c5a189431586cd0d7e00cc2518c8b0e6a2f3400b8089213a3f8424f4033876600e404c81530001009e0a986bf01d601b431582930c4a18b407780e702ea009c03580330796061428182f5099a099c54583db1e4900ce04680331fc200e4000809987ce0fb468d40338be617bc3168625038a0f440e884e70061009e8b585e5096604fc12e84ff04b604e42f2902d0d921b341b680270066088417a8099207d141e33b85b687a318b431281c502ee02740ae867307a112261c3862d0c4a17bc2444503830a0bd429584cd04ce3ca2280c3850095) (ReplayFast.packedGroup 6 0x139436e83de880b170430d43ff83062a0a1efc6e50dda00ba118cb7b046212348cc85b30382070c05784e882573f0c15c812b02a9042e085851287bb12fc2548ed481b7024c06d43db856e4344112429385263d121b7c6e50dda1bc401742a385460ae2168d0ad1f960d1214ac09d0061004e2358013093907ae0f582951da20b4471a4193832602c210cc23101fa1abc10c8b93046208bc24680fd001e00441b743a59d06424c73b84af1cd1095612a8b55143d0746240899e826f04c40e84083810604da051c0ab0146049a10ec4d504390d1e1a389dd0122267a09ac13501a245821d0d15f099629d21cdc3bf0d7602740a2438194fe27745488529120d0df62e18afe86eb13742284371820a0ae20a4c0450291066e0cd80ad06e10d9631684b686a741c40b4434f94f642bc1464347812e02544c643458c220cda1a1c9c31f350ce68a683391b860fa46d4433987ee0fac7c3433781a60a32198c28108090c26026809d0cf90c1e13c82a1018e0a32181c10505790bfe8669033152d0bd6146829a85e70a142f3429787060a5a175c5ff22ed0b7608483488577041415d42d3890a269a12bc345068e095c1844297871209e613c8296858f41bc22d429982c6309a053c299014d0b161f38fba8567426436742ab9e660b1c72d42999c8a0a641554295859e39ca0f5c2d31d5d029e6c58f2a811b023405381eb05290aae7218e44853338dc24a427980020a62016c27900590aa60f68eb484c71c5c22d41eb885a2da20cbc1c103d5041e0cb818f0095041608281068413082413140af86fa02ba153cf910c7e0a8e08481050a020ada127c2590b8a3e520fece47049e07f2086c70d02190a7686881be840b11fc549410f840a043a14ace0f084a3dd2149c2c5059e3a92104c5c504122d9a131c209150d093e7238bc909823ee2126c211095909261c38486848f3d8c70f817b1cdd08e6712817b1cf5089e29c81a8827f04fc25642118ad215842e7401d8e1200720dec1bd0341046608c8a3f0b8a2792105c2a708b908262e185bf151107f67c784c31f1507be230841683db07b416682c11ca907b679b82c71cbd07ae0dc81a0805317dc01441df815a07ba0e6c1e10399072e85b835b03bd03d62f780f48363027c18341ab8902093a00cc6470031067e31f82dc830b0e24154416d8e1a0a8a0aec6ff085d05162f985ef00020c0401840fd843203f209fc5df036104be05681d707ad029e0468f9d1c3e108c7bd408d811a029a083c109009503be0568276818330b472e8eb1058e3cd203ac4f309f201d2057c1070101029e1ee8f77083502666dc8f7b07e23eaa03dc5f30e16057405b855a805f10f4026402595f604a4372843c803b0bb425386bb0099006619b82b6802718f417d400b955a086c55b400180160a4c14a8013069a00045248019003a274c1a9835d148e290c2f7807a803b0e1c1a6801d062e0304521816321d50066000800b00260a54524802513a60d74521832314ae1c1c80b87870faa0062012c0010016004c14a8a49052629041a684db149a0094521834f148e405c83a816f0f0e292c0578a52804b0074179813f06ca13ac5298caf0a46149c0178a4a800304bc0058295004a029c0008ae101322aec07789f10b8a032456d40ef870e0a4c00582951566004c1a6801d09b6030456c816502c62b7c567873101dd04be0058293052a004c01280a700022b8437f809915762acc1a68acb043604bc3b087d121122b6426d89f106ae2b9c567816f15bd04be333876f0ff60c0c162868681931bfc3268f0b085d03060f3812f0562051407680e705e902660058025052a000457082931566026407983171595026614a800b08ea03ba000c62b0016009414a832305262acc00084fb15ba026456c8c8b16f617d4855815315ae11d4287409984c60c7456540018016009414a80a705262acc00081ed063a02645658ad9043611a4131908915ba1d8c06b87ad07762e3a053c295001600942798ada80f70acc7af4025804a079c005801d05261c2c0cf807b014e0324645860516f617cc2f780c1056211340b640c1852a0c9a03dc3170bea009406084fd030a067c005807b014e32bc0e28c8b0a4609342698ff28183067c000831700f711842f985f5030a067c009800b003a0a54149807b014e322c1e280c1016e128a0c2c19f030901ee1a69017195e1e0c291824d0ede0e9403d853322e1067e012800b02eb13cc0e5413f83ce0bcc091838102a9009631581750016004c012834d064604fc3878caf0a4617d434d839b049905d60058013004a0c8c09f81ed0002029c04cc00b003a05d42f185f505fe1ab404c413f827e0d7427989f4804b00940c2c4db0016029a012c00b09b60a4c18e84f3202e40ec012413f89e62b02086c6ad0099029e053818281df17d456b407b93ee27a487889ec808735cc1558f1704723b62017c7bf01522e2a012cab515d62d948444019885e293a009c013001604fc00c800b052a004c52487570e0e36c43c3847508d21f545258a4d01921fd420589d315ce294a00cc0eb01de002c14a80131492006400e8153028e01ac03681ef13a6464c3ab87870faa01ec0058295002629240a987570f061dbc0a3802f003a0c7419186990d22010c5228a43004a291c06b8b0f14a100be07580ef00160a540098a490032)))) (q (q (q (ReplayFast.packedGroup 6 0x41401f80bf041e0be480c82d90806289415f831f072615842b18a7506520d04786825709fa131c09a80a71ac20e9410483f70305029e0538b85029e2d8486f835f15e9053e11e814f1f49041614e807901ca457c0fa80ff000239b45dc820709ae0414118c07f05e60a3c1cc82e302ed041607f829d000239b45dc820709ae01e4072915f03ea07ec0f38231062e041420f83ed0cb2197c35d86c1052908c607f829d000239b45dc820709ae01e403f82f301ca457c0fa81ef2382079c1be837a840f0a7403c807f05e603948af81f509fa07be8af86930d3e10241a083a081ff0a7403c807f05e6457c0fd80e518e636fc0208bc11fce049c2af85610b2e07d453a8ceb01fe12cc1a0833d04ae0a3c20482fb1b6e0c9c1bd867b079101e603c8119800239b2053c7af07fd01e614e90a5053a2fb403c8317063e09e416882b880f307bc14e8bed011e052c03c814101da079c00080a706320c7408c8420814f07bc14e8bed011e052c03c814101da13ac0f38001014e0c941fc40a783de0a745f6808f029601e40a080ed03ce000427e8327051e0e6411884fd17da052c05381198c960462053cbed014d07be14e8bed011e052c03c814101da079c03e82b105ee0c8c18b84fd05a2081c0f7836d06ae1afc36684d507aa146419742f785620e5414e814101da03941bb86c50d7e0cd417b832706223c3a17bcbed01ca13ec15e8bb8804307e4031802085bb0d641aa82dd13a50ae65dc91af06ad04660cc820d144a0aa408c831905722adc12c8ac10d0627aa08cc11915762b0417b8ac4814f2ee415c820d09a6029a210c4fd09d62ee40cc820d144a134c08c82a91582108c23543f98572083455d917915890fae192827887b73e8c87143918a2e1052124c6c50d7e105c144824886af000418f8461060d00ae2af802a853b079c14e831f058504160438105067a110a14ec29d0d8e0a741c08395051e0c6414b814103ce0d5c0f9816f0a7a1af42f88fc121690d5e14e838107320e54147832506320a5c0a581e700022e2c820907307b642ac016852306ae0e441d1435786ae09644f58ac5155a290c2e086f6853b0e041478325052e0fac000859120860a721f5c381051e079c1f580f1018641c21f5d0ab07020e641ca8319052e052c0f3800120820e1c1f5802d07210fae00f816d04490e1e1d1812503d627aa1c0c1e705850c46144831086fb021c19e8b5105750d5e55f846f15890b3631f810883db07b413f42c19eca109c7574119859a04647758e70857328940cc82cf059a0b0415c8e5105570aac6c983e91b190aae1fb83eb1e790aa6155868d06f907b613a8076835b07b40d682a886772b3c1ab89f085af2a54210833a857b2eec14683451f4d0ae60e281c3020a067a15bc2b904b90ac61ca8278831f08540c781a5038a057c15d83170579063e16b818f05620ada1b8c06307923e9c2b48261070d02d614b80b486bb0abc1c0411984120d7408c42c381e2031c13c412b87f204aa155c68d14ad091e1b89063048d05ae1558ea505863aba0b3c16b02cd10a63e887d30ff61f7c30b868481f703ec1fa434b88520d2a0c9c0b3007a064a14ac21f052911ae6578aba88d318941f9c297005d029e56080a714850c266fb8eac82af35840ab83a4838f071c18443a98cf2074a1aac36106aa276211ecef11b1e08f47a14387851a0ea402f4085810a082a1b2c38706c90e0e30683f2821b0e0c08644598dba12821a8c1d520ed094e8b58252854b00f415240c989ea0322030c6f100c10bf688781a702c2309a133cf1b04ce380209cc2fd06a204e220dd1131ad50b761ab8a4685730d840e58355142d091e15c82dd056d0496092824687bb0c7c150425584aa2a6a139c9f113f209cc4c7423f87ba106c11f8422866f1c5c19b443d8bca3d7c88144398126292a131c26306890d664eb8a4306b2299a084c2b9056e042483943a3887210f41d1425d83962cac12e8aba88a3024455e444d812a264217ec2fd027110f613582651bf110e66ed8e9704d23aba19bcbcd2392184419b800f04690dbe36e836e87cb041415a439d873a148476d8e38839f073c37a8fe6870b0f947c941798bc20e147f68179070e0c3410f439d9cba0e74758418780ae061a217cf611eca1a047b3433988b62dec19c412582fe0492214c3850569033601080cd09350e4e214839307d20fac6e3442d9cc639c41f88d5e88570c8c6ac43f9856a191c1a4417f82fe06046e642ab85560b341608e5087df1bfc343422984520c9a1f6c14b05f50a76360829d0cc10ce622c845701a240c20d0c1c3037606820cac339032a0fbc1f683f91b490fbe0ca8f7d07de36ea19fc30b061a0cfc0bb804a872736bc1fb8f8e85870b0c71a424984920132066c0cd072510a67d68f7f07e236f2212c1eb0b360a4a210c4f1151d007e36f801e882304140f842ad8dba0ab21bdc37b064d0fd68068bcc87e70f0c28340fb892e41ec07d8ff6859f07ac16782cd20210a4e149915c832b0fd41f383f31b5906360ca818d0095092607e861284673f2c1198248867f012c19f82ba87bb10841ee8424847f08fc208441b9b56108411f841a884f08fc6cc44239f6a108a212cebd1d85108e7c184ab1f1d108676e8ed31d7d106e7dc8f8b095e3ec2208cdc11b4e12ac6d743df82363fec19341318262) (ReplayFast.packedGroup 6 0x7241ba41938016266a0c8c08304bd063e1a380e30872266a042c415010a103a0c2c203030a1384271418587963b12052c0a520f1060e8828f1482ff05fc18483e901dd05fe0bf8df704ca09ac1f48dfe82ff3dac1f4826681df378474e82691ed5021e14b828305021ecc1988279010e0c3c07740ed9aca0fa46ae408b8116183400d8fe68117183422b83c30b620f1c0e7845b011615440a9814704f20e5403a821301d9030e240914f08e5022e30685690116030a075c26b01d505f6315800b1c9d01ae000830100d505a624089b682cf0d340bf81a901c501765dd834500ba0af20a7c19d04d9052619280e4827f0a9c06040e9822e03a2099c00114a904c611a856b060504be2c782c8825b29b4534800b133a11e48a881dd025a15243e7879f08f2290c04a8fee825b14c453641278dba0c341a5411d8902043a08cc0bb021f1bfc27c8069199503660e48193016200dc86c400d8c521624000830101b204b400685d08217002c14d40a5800e0294838402f805e05da083c7550ef104160e281bc81ff12044e240f78b862b12078c379068a18442008bba81df0e5c02540ed82d20142075c18101c5029e0e18163014d03a619f82a280a306a402880e28027044400940e381c627d2073c61501cb002c15040e38016263c07184f301d227e40c189f1064a27ec07280e681d303a44fd800b131e07747ee87d30fbe10144e940e980161854192827281c712144fc80e301cf17d44f940e581ca14c44fa40e593a60c7c4f586ff01c6002c4c781dd0a9a03944fc85c1085219344fa40e58dfe038c0ee854d0fa61cac14889d313d202ec86740e388f611f44fc8001131d03862f182e081bf1c0c71940d781be02e422e40c583f6049c130825f01960852061d0631fcd02a61658d0c814b36fc5ef9079000e309c05283890c56181c00280ad023a1abc22c8bb8814b42ac050c00b07b9027e29d81a880fb0c54036406f80120044037406d85660bea035c38300f501962aa841b04d60daa028c0511b9e08e2028ce5d1c0a05f47b4403f88fe28aa01cc3e50546058c3598079069100560f1801480430c2c1be804a8033072c15b833b04b9004e15d831280170a5c00c80130016079c00090c3007e00e40a3811f0336402c15280ad004100e601f800b0032027c05281e7007202b407483bc807f046400940398016014400cc00b0002004c07f803904fe01b42e981e7028e04f4861831d07ae068c025818516de09dc1ed8b5301ee035c00c40398002004c07f81e701e239b4010c00b018603140eb90d88027004c005813d0042038c074810701590086009813d0016079c010831f01ce09e40f6804a8043004c03581e70016051c03681df027a054c0738395009609fc0ff856f0ace0f7c1db916d0065004e0058021062e048c0f3800106460c7c1c080a50152027c87a803f00ca3f2c27581410072039407682790322057c0b28263207a01f4178801309b2143c08283ff1f4a3e7c7be8e711f560eb4225407d800200840058123063e0e0405280a9013e079c01f8065007205040728191214a0bec027818e807f008418f800b01d60e0201cc021063e002c0288380804301f400581e70042048408f813b007e410476582da804301f400581e7000200e405280a9013e43d40328141014202b401082170d3613f407280ed09ae04cc10a815f00c60f1464084d901c2143c1bd814f04620832010c0a1015a079c0058039014a01f404f80650282039407682150322057c0b2832d004213ec192831d093209e41f280bf06e1008600580a5013e057c010820f015243d40008a2503320b3c12781fd166e2d2453684770a1d02860f3800b0072029403e809f0142019203ec00b00fa03ae0548c5a818f08a413c40a182820f4203ec00b03ce03c40618b8b018a07bc0974065877a449c1dc405183620ac201fc2a5201603ba01cc00b03ce03c40f781a080330064087400b852e002c01f80010ba60c748438039018e09d403b8211027a06140b384b10b4a0a3201fc03903ce002c06380f1007e014401e813b085601f4032908e807f0004005803903ce00fc13a8077018e03c40aa84cf027d00e600580011ca609e2005c0a1007e079c0a3813d00160c5c18f80eb04ea031c0c2807702ce02fc01c80331b7e0edc2af85610ac6165c84284b1051a1e5423882fa81d704c400540a789620a32005c0a1001601b401f828f014e266401940a784ea01dc09e818502ce031c01f803908b641bc08583df0579002e1f580a101d602846e2813d028e01b401f81e70002039c025827905620c64056913302ce07cc1f2800b074605a44cc83e71bee0b12005c2a902ea029c060800b1e2d04c618f8278807334442af8bc31a223b2c2b4856b007204c2050c1e701420c7c1618bed040d028601f81e7040a02b41038209008243d405081488413081c01f81e701e2101c86c4207807e0652102c03f03ce07bc0ca804121ea2f04050856702930ef4072814883df0e541614177813a0f3a0a7ca431496293c522914b14ad04d623a82048113117c044839102ed04160c1820881ff15bc2b385ce81932e14182403f82a600fa05fc2c705a100e60f3829f0071029e52b8a43149e03244e9407999d60b9c2b882a2807f052c07f829d00f201fc179915f03f6039427580011cda07d45dc91c103de)) (q (ReplayFast.packedGroup 6 0x3c607890aa81ef46741168287050208ac2d785b313961c3407e86af023215a40fa85ab235e04c401182c117720a4c1c58445086e0e8c08382a9064203da083cf2d1f3e3d0c195810682e314dc29d81708107046c1418083184e0a1425d804a8127024c04a80e281e31ec483c800d001203c20acc03f089a038a0a4cdb9070a3eaa081c2bf020502f635d86c1019202f208cc6bb0d820132052c1e50149021604282ac81f71c2c3568f05010a0132066c159048a09c2034c6070e160ea41b2403f819a13e40348a1f1cfe0b7c01f8001132501a607d80cd023201a209bc5e5008d03360668149145903ee0058992819b28b41928a1f0002264c80b87870faa12040664069945616fc005899306320c7c5098a0b13ba199c03480fb0ffe1d4c120820101c503ee2df80fb0891046624081dd0522277408c8a0081f713dc51340cd849613cc51340c393ca277c4c681dd0a2102b637f80c281470f8470c83e31aad02860008301019901de09b84fc80cf134c1fd40358d761b04042804d02f6164485786c9015a1b1c033800b03c20284199810b0c2203ec03b81d30516334422280a3041e18f431f81b9211e272c0b5824f1d9e3df47a18fab1f4a00d47cf40fb8d761b04042804d02f6042c30886c90016078419986c70b2242bc0d48ce103c2069c0b08222810b03ec04280a081f718e42c880670cc1021631c86ed0d9202b42c885ef033a0dbc36480ad0bde17d400085910d761b1c033817309fa03ec03a808481f702b45c3833301f606ec10540858002021476b83fb0685019e32d86bb0d9202b403385ef05da05ea0b9cbed185206a2033c6bb00ce06d203bc27500ee05ca0e3c13b039903160f08083018906ae8e989c281ff11d407f410f8c4a043c0d590ad056106ae2f980010602178c35f83f30d9a104c1fa801703cd043e00083010d7e07bc04e810f066e0ac2087c6cd0d7e17cc00083010bc6078c17683f303de071c1fa9123017e0ac2081c0e90059036e0f49126817b164436085f1013a00c2052c16306ce069200dc0bd001626c41928323162a2c2c0ed801b071a0d6c55a401b801626c405e8a6100d20c9458a87870faa1cb41378b19021e06ac58f870f0036120416f870709de2c6c0528a0301b6040c58b840b163906ae3c287df0906403a087c00b136202f41928b1514c21e1c396826f16321e143ef85fb0c0a2c7c24185c30bd9035e4df801704be042205ec00b1362035c58c80bd08da2c8400589b103ba043c53040d7964213e4590800b13621bfc24090f90fa61f7c06b8b1f201e298206bc605001626c459086ff21f21f4c39581dd0902298403481ab0776035a094c12900a1071614b81c482630a5c098406b852e01aa0fbc2970755020e14b808281b30a5c06c402f852e00ba009c297002505de14b817680430a5c01040e9852e03a201cc297007107d614b824883e70a5c1f241f1852e091a0e3c297038d07be14b848a831b0a5c0c641ed852e10420d8c297036104de14b8136833b0a5c0ce40b1852e02c20cdc2970335079e14b849e80f70a5c03d41e3852e105a00ec2970039077e14b84b8804b0a5c01241d7852e096a0e5c297092506fe14b84a2836f0a5c22741b5852e10d20c8c297077d016e14b805a80530a5c0144003852e000a04ec297013905ee14b823a825f0a5c112411b852e087a040c2970101045e14b8212820b0a5c0f940f1852e07c2064c297037d02be14b81b480ab0a5c02a40a9852e045a038c29700e1013614b804c80970a5c02540a5852e046c33780af0781023614b846280e72c140db406780160c0432d865702e6042a02ec4d90002270a006c00d05f5011e14b81908047003485540158c9a199c1f7400d801a011c17482d905e241e48528bdf014a36fc011800b00ba0054033862b144a28cc046807304d2038c2cc839305560cac05489ab0ed211e462e408d9a9a0fa46ab406785e20b641748047001a02946df8bdf00ba0054005829b05420c5416889ca80bb36fc17782f105d2011c00690a517be029483c800500160174190808d0396356c0338da11b2a1314064408d85de0ba4023800d214a2f7c6df862b1ab62894033c17b1a9a0fa46a8405d9a860a5c150862b0c4a18b41098279052e1b941ea8345089e2ee200acd8f1b4a36f46cc8d8906561e2c82880a8801b0bbc174859500ba02348529079000a029408281a90342005400690af04260f5417a400d80ba0ba417790a503521b0c35e808d20f2001c0788005020a06846df8067238e17bc227800d177103c611391c8811b429417782e9013e017200ad0a500ba019c17482ef0029017685282e9014a075c6df80670b2a0b640fb8f8901e218ac512819517720c7c14b862d0c4a09e412a805d09ae08ec109821f016e02342da880281e3002c2ca81d70bf2178c2f0824d233a41e400282e9014a36fc033819517720a6c1508297073203c41e640ed852e034c0fa404785de04bc5ef9079008e03b20ebc00b063e44fa076c42d1dd610b41fb80ec825f46441748321014a18ac2d2812f060d073e38b91cd20dd072e2e983211fe10716187848c82ff05fc1d14107a0d2041c1b140af838a02ba0dcc2970549066e0dc819a824f1bb409341bd83ca0bf20bcc5df02f106de0fc82328363087424f41a3857e1092057c1b7015d0676385839a8337) (ReplayFast.packedGroup 6 0xc7c388831900361e6c005832500820a440078141008e00b431280a90211005e007814102a6009418f801b0f360e5414881e9026e0194315802907ee0e8a007c31f00361e6c14883950e220c6419281e900160c0401c803d077a055486c9127001e005c07886250c56028408184c9073e010a01ec1e9064a0c6418f839500361e6c01d802505221c44005814300aa0d4c0e1862502060e7a01dc00b008900e618f801b0f360e5418c83250016011401c8025063e006c3cd8291072a1c4419281e900161894315803702aa43640788103073e096403e8043012d00de1ca80368073009418f801b0f360e5418c832503d2002c0cb81a10112018c0168041006f0ecc01e4025863e006c3cd8291072a0c6419281e9001600942fa8467016610c406c822f007200b41cf809b0259009600d81e90282002c2fa80b080370e5418f8319064a002c00d8bdf028e00dc0a9803b007a0094022c04102ea0e72020c25905ca290a012c00b064a0e5400d8147006e00ec01e81530e220c043128591033a17bc363802500a100f65ef82910c56094c0bf401b8046006c0a580450c56065200dc01b009217d4869401b85220c64002822f00120e54388831f064a002c04790a5007a010403a80db09d61894315834b005600b412c80970036143c0ab81690362019a015c625063e0c940058301005601ea00dc01b046e03cc5934075807a42940478291063200141178009072a0c7c19281e9001613f403a906b21b201e409580c104b2025c04dc62b0085025e4ce809714b1011e082809b008d02b62f985ef05da078a052c05f014900c6018812e802b039455080ad154e149400589a503ba0c9404887f709ea1f443fd831f063229cc00a8a76815b002c05689e503c2017c0b2853906360692056c00b134a07545508533015a29cc05b80b90122037c3fb864d1e821f4454387fb0632350453b40b9816e02b45398325154214cc7a08a86816f13cc55040ad954202b427a8323012102b618f8a871542425c52a403381f200ca018c2b5006207ca04bc0bb0159024e0fb8ecc8113017c8e7407d82b2024c04b404b88b6042a00fc08900be0224025837303ca148c0d2815f03520f4c05b870d006a429400f810300fa0942025c0890a62149c0258a9e809b017c87d404b8016268423e8c7b02ca1ab45418707054209e4527870b0c0e025407d804d069a03bc89880b903c2012a05bc1e502ca017c0d2408988320882042c089010a02dc29b8a4a816f11f423d8133133502162918085120e2922042c08901c60764005899b0a6e292c0c78a4f010a02dc06e81b30176443452087030522295205bc72b0fa6057419280908113064c291853d217229543819053090a1f4c3ef843b20aa4334520845b14990216089831f148501c6086828c80c704440f9405f8276047c09081e100c6017c0c5804b01960ac2031c13b023e04842f280c480bf04ec08f812100160c040a58147018e0e6401a80f50216032c0e38071031a021400f86cf0236017c82e8063002202dc2fb808881eb18ac2fa8c290329031e08f81210246002c18082790542071c08380c7045a03d2083c60700bd03de0ee811c8143181405040f183820712043c5e5010d036600580d88063000401840ef8c82066a073c52302cd02260e1808881b306ec06c40a38146114a06ac5e502f1033e0a1806f006e3b3402a829900bd03361a2829a815711d40e8409f80e6098a04bc4511369024e0ac8093012e26a2048ca57013e279c06a80911556027c4f3800b134e0b4c067827a812300044d3809f13ce295c2fa8a9508fa14d41c78a89015602445548001134e17d454a847d14ae027c4f38535071e2a241d387630eee0c7c1488a630176033453e8369063205ba048c001134e17d454a847d14ae027c4f38535071e2a24048815b01ce0d4405d80ee81cf027c4f38001134e17d454a847d14ae14d4067c38f151202ae1b0831f04b1027e05580e70016027c54a8a5701e22aac23d89a703ba025407b91b30ee20ebc3e7879f07e210ca04fc09f015703c4555409f80160dcc29d80850e1a18540f28a5705360ccc55480cf02c2058c055809f0f6204340838138821b0a1413086ab009902ae14d853b010a22640558189065a022c144822d009a17dc05b40cf9132069403880cf038d041e2928aa281ef14c455140f18002269c2fa8a9501e22a240d78aa281e300044d385f5152a11f40ee81e505220e5452b8a63012a02ec88387270e5640e43e983331552149c2a686d504fa090c122875b14f903be1488a6281ab14cc55140d183520e1a01fc1a9007d03261d1850f1495022e150870d06e600d4156801f211a0f4c041828c80b7034422a808b079d00fe092803e80af271c1fd89c28063181c30280d480533dac077826504d637fa008c00b03f21c3414d82890022015c01485f10bee023407880b6805300448ce8319210900463868029002215842f8811b049a0f5463383d8805303c414d4011802212b42fc859307b1004614d8289050207e438685f7005200c405b80a9011a003c0088395072e1b3c7c4817100b500a6064802881e316bc2d98117021a0a3c8ce80f1028604540c3822281e30a3c4e5831f0b5e16cc08c870d01fa1abc2b481f50ad608ac07881a3051e0a0407b8a6b1486267453983b5074503de147839701ed))) (q (q (ReplayFast.packedGroup 5 0x18b4001814d027a051c041811903c6045c0684001800a17d400040058016005c000c00b138e18ac00589c700ba181400080530005000600589c700ba181438585f30bde434c0118301000a0004356802f215a003c13c40018012001c00280ff138e1c2c02e860500020c048e4808100ae0ce48e381bf033a01ac02d86bd047d0066106844500360e8a00bc30113960a6c150845b01a642b43088399072a10ec2f1840d001b17dc05e8073055a05b403840018156000409a40038006003c005830100461c2c2fa85f30bde18ac00c8323001a0d3408786bf0d9a00940d5862507e602bc00b850f01fa02340a280051fc601dc0ca40178166063c16b801f1c3d0036385862b00320c5c0118017001e09e431281df028a003485680bf0d5e0272006c0230e1617d43158019002e002c0078003062e18940ef814504f20c8c05985ef0be6009c0438073050e03f42d986bb0d7a1abc00681ed035605441d18128804f002c05980270356049401f850f13b6007c48340278d7a027420e40198bde17cc2fa870b001e002c18082790c4a00a401380190d5a027c85640198bde17cc2fa80230006003c005830104f200a435686bd0d5e00640d58f6305820d72014c06908ca0c9a013c0ad03de0c9a012c45b04f1000e2fa80030be618ac1d880328007005c00782790c5a18942f985ef00e6029c00180ed0049000e0f08003039606dc35e804c804b078486c808923a2471c22e806103ae045c35f908c803701941fb8028802f052c07a400f8c56003c0a3814b032a101c007c291072a0c7c18c81e9001e0094015843d004a005c007831f00361e6c1ca800b0602009c86c86250b22064401a85f5033a082c02e80b30745009e00b800f001600d42fa8093006d00960128017001e006c14883950e220c7c18c81e902a6050401685b900161e6c01a843d0bea086405a83a3004e02aa016c00f05220e5418f8319064a067c31f80d68057002c0cf82a700de4362012c325001e0c7c1488395063207a401291670c7e26fc35781f0804b009418f801b0f360e5431581ac804b0c7c18c832500160964012899d14ca199c8b74025864a0c7c12c800f0c960a4418c800b004a00ac34484f7137100ae18c800b063e26cc14889af0436003c3fc876d0db200ac4dd402584b200942828b00804b02ec07b401780160c9418c831f0082003c00d879b072a07a400b8afb004a07240a0813e804b0c9400b8afb00160c6418f8041001e006c3cd8291072a1c440f48047059a13f406040178056003e18f801b0f360e543888319064a07a40058301002e01040168031001e17cc35785ef08d1003e00b81e9072a) (ReplayFast.packedGroup 4 0x29a44ce801f1a160dfc53585fb08b6034c1a280e9039d0036005800305420e5400a8023000207ac14d800914d2290c4ce801f012a414c68587cf092229aa004c00b00060f72003c00300160a840018001004605f4287801500160c041cc83950012111c5f6843f053600cc22d83bb000e00642f28285050601fc0064009872a000c000802302fa143c00a800b0012110421d829b006606648048a2508b60eec135800680130e541cb80090002000c011817d0a1e003c0d480a505aa069c0b084070016060c0668222801f000c011817d0002002c0078099033240240758a24801f13ac00a8593086e455409280c3131a116c0ee82eb13a900260118009001e11042228003004605f4000800b05420e540a483fd030a028c135818101ce017c071400f82fa0652004c00b000600040be850f002a0eec004800702fa065421b8003009500260be80010046143c0be81950006002c000829b05420e54011817d0602164c22084450746179414281bd003a02f4048842f02da0c7c16e40079336293438182fe800b04944eb40038bea000c005817d06020ecc002862d000e1b942f785f306de00cc02c8176800f189431683170016000c0a3806f004604640f1811700d90016007800104f2000c233800b00460c0400286e50bde17cc01440058c4a)) (q (ReplayFast.packedGroup 3 0x93c7678f6504ca09ac7968e21050a033a002c00702a6000c011817d0002002c1508395000a2024001800b00020a84003802300de0c7c1928319028e3e440b5839e800b002c001800105420e541cb829b000e008c037831f0632051c3638f91011605ac0498004800f000c011817d0002002c28780070012164453d829b01c21aec364834f0d8e00d40e180b3031e147c06482af1c3d00260008003004605f42878007001a002c1508395072e0e6400a829b009e00240098a691486267404a800e8027002c00182a1072a0e5c1cc80230002068c14980d50d5e05b47e18101024e3f040a780210616004c1d18084801f) (ReplayFast.packedGroup 1 0x4043800300160a6c150831905a20042000c0030016001c002829b05420e541cb8153004605f4000831f064a051c18c803b03d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27092 : (runProg 6 (evenMask 217) (s27092,get4 s27092 0) p27092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u100 := (R u36 Z1818 36)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z5093,Z875,Z875⟩,⟨Z1881,Z6128,Z1881,Z1881⟩,⟨(R u63 Z2826 63),Z6982,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4212 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z5260 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6298,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z3085,Z7169,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨Z2300,(R Z6604 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3271 63),Z7353,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,Z4676,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6774,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3615,Z7754,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5141 u106 106),Z926,Z926⟩,⟨Z1929,Z6166,Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7019 u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z277,(R Z4259 u86 86),Z277,Z277⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5295 u84 84) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2137,Z6412,Z2137,Z2137⟩,⟨(R u92 Z3117 92),Z7217,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u76 Z496 76),Z4478,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u92 Z1433 92),(R Z5492 u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2347,(R Z6652 u104 104),Z2347,Z2347⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩,⟨⟨Z718,(R (R Z4777 u84 84) u106 106),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6838,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3675,(R Z7802 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5193 u84 84) u86 86),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u118 Z1967 118),(R Z6208 u104 104),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2952 113),Z7053,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4290 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1293,(R (R Z5333 u86 86) u106 106),Z1293,Z1293⟩,⟨Z2154,Z6514,Z2154,Z2154⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7254,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4524,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1493,Z5563,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6708,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z7604,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R Z4842 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z6032,Z1783,Z1783⟩,⟨Z2665,Z6873,Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R Z5215 u84 84) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2031 36),Z6254,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z3015 u106 106),Z7127,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z379 u24 24),Z4340,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1321,(R Z5371 u86 86),Z1321,Z1321⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨(R u127 Z3251 127),Z7294,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4616,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R Z5725 u106 106),Z1517,Z1517⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3539,(R Z7713 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1826 36),Z6080,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6914,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z5104,Z887,Z887⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6989,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4224 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5266 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨(R Z3095 u28 28),Z7177,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z449 65),Z4416,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1369 92),Z5423,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2319 u47 47),Z6616,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7359,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5956,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6786 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3619,Z7762,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z5160,Z960,Z960⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨(R u118 Z2896 118),Z7031,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z288,(R Z4266 u86 86),Z288,Z288⟩,⟨Z1248,(R Z5305 u84 84),Z1248,Z1248⟩,⟨Z2141,Z6434,Z2141,Z2141⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7224,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R u48 Z2352 48),Z6664,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7448,Z3393,Z3393⟩⟩,⟨⟨Z722,(R Z4785 u86 86),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6002 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6843,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3683,(R Z7824 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,⟨Z1032,(R (R Z5197 u84 84) u86 86),Z1032,Z1032⟩,⟨(R Z1972 u104 104),Z6216,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2958 113),Z7079,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4304 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1297,(R Z5340 u86 86),Z1297,Z1297⟩,⟨Z2191,Z6522,Z2191,Z2191⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7264,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u76 Z606 76),Z4534,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1497,(R Z5569 u106 106),Z1497,Z1497⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6716,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3488,Z7631,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z6040,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2684,Z6884,Z2684,Z2684⟩,Z3739⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4180,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1084,(R Z5226 u84 84),Z1084,Z1084⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6266 u104 104),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u63 Z3037 63),Z7134,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,Z4348,Z390,Z390⟩,⟨(R u92 Z1325 92),(R Z5385 u86 86),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2241,Z6558,Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z7303,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4630,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1530 126),(R Z5789 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2530 113),Z6749,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z7723,Z3560,Z3560⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5073 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1830 36),Z6088,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2743 113),Z6922,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z5115,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1919,(R Z6144 u104 104),Z1919,Z1919⟩,⟨(R u127 Z2852 127),Z6996,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,(R Z4232 u84 84),Z261,Z261⟩,⟨(R u88 Z1217 88),(R Z5280 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2107,Z6330,Z2107,Z2107⟩,⟨(R u92 Z3106 92),Z7187,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u92 Z1376 92),(R Z5436 u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2338,(R Z6630 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3299 127),(R Z7380 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z706,Z4754,Z706,Z706⟩,⟨(R Z1630 u24 24),Z5964,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6813,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3639,(R Z7777 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z5167,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1948 u54 54),Z6192,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2920 49),Z7043,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4272 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1260,(R Z5315 u86 86),Z1260,Z1260⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u127 Z3162 127),Z7243,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4496,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R Z5535 u106 106),Z1471,Z1471⟩,⟨(R u48 Z2359 48),Z6676,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,Z7483,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R Z4806 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6010,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),(R Z6849 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3701,Z7837,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,(R (R Z5202 u84 84) u86 86),Z1045,Z1045⟩,⟨(R Z2001 u47 47),Z6224,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2987 u62 62),(R Z7100 u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z4318,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z5354 u86 86),Z1307,Z1307⟩,⟨(R Z2214 u47 47),Z6534,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7277 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4548,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1502,(R Z5591 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2509 49),(R Z6724 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,Z7692,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R Z4887 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z6060,Z1817,Z1817⟩,⟨(R (R Z2697 u84 84) u100 100),Z6900,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R (R Z4192 u84 84) u86 86),Z194,Z194⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5230 u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u48 Z2039 48),Z6274,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3051 127),(R Z7155 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4370,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 Z1329 92),(R (R Z5397 u86 86) u106 106),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u48 Z2248 48),Z6572,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3259 127),(R Z7325 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4642,Z669,Z669⟩,⟨(R u126 Z1539 126),(R Z5797 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2534 113),(R Z6757 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,Z7736,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),Z6102,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6929,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5129,Z917,Z917⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨(R (R Z2881 u24 24) u54 54),Z7006,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z268,(R Z4246 u84 84),Z268,Z268⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5287 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6346,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u92 Z3112 92),Z7197,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z483 u12 12),Z4460,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z5481 u106 106),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2342,(R Z6640 u104 104),Z2342,Z2342⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨Z712,Z4763,Z712,Z712⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5980,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2576 113),(R Z6832 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3665,(R Z7797 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R Z5175 u106 106),Z973,Z973⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,⟨(R u113 Z2940 113),Z7048,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,(R Z4282 u86 86),Z300,Z300⟩,⟨Z1285,(R Z5328 u86 86),Z1285,Z1285⟩,⟨Z2150,Z6504,Z2150,Z2150⟩,⟨(R u127 Z3166 127),Z7248,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4508,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1481,Z5554,Z1481,Z1481⟩,⟨(R u126 Z2384 126),Z6692,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,Z7587,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R Z4819 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u106 106),Z6020,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R Z6865 u104 104),Z2647,Z2647⟩,⟨Z3716,Z7850,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R Z5208 u84 84),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z6242,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u126 Z2998 126),Z7118,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z366,Z4328,Z366,Z366⟩,⟨(R u92 Z1316 92),(R Z5365 u86 86),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2224,(R Z6542 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3241 63),Z7284,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4596 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z6731,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3528,(R Z7698 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5061 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1822 36),Z6072,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2713 49),Z6907,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3764⟩⟩,⟨⟨⟨Z218,(R Z4202 u84 84),Z218,Z218⟩,⟨Z1142,(R Z5247 u84 84),Z1142,Z1142⟩,⟨(R u36 Z2043 36),Z6282,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3062 127),Z7162,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4390,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1334,(R Z5403 u86 86),Z1334,Z1334⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6588,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u127 Z3263 127),Z7347,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,(R Z4656 u106 106),Z685,Z685⟩,⟨Z1553,Z5825,Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3598,(R Z7749 u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1838 36),Z6110,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6939 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z876,(R Z5095 u106 106),Z876,Z876⟩,⟨Z1885,Z6130,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6985 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4218 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5261 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2049 36),Z6306,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3092,Z7171,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4410,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1363 u28 28),Z5419,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2303,Z6608,Z2303,Z2303⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7355 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z693,Z4684,Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6776,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3616,Z7756,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,⟨Z934,Z5146,Z934,Z934⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R u118 Z2886 118),Z7023,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z282,(R Z4260 u86 86),Z282,Z282⟩,⟨Z1235,(R (R Z5296 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2138,Z6416,Z2138,Z2138⟩,⟨Z3118,Z7218,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z497 76),Z4480,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z5509,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,⟨Z3378,Z7441,Z3378,Z3378⟩⟩,⟨⟨Z719,(R Z4779 u84 84),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5994,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3677,(R Z7818 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5194 u84 84) u86 86),Z1023,Z1023⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,⟨(R u113 Z2953 113),Z7058,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4294 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R Z5335 u86 86),Z1294,Z1294⟩,⟨Z2155,Z6516,Z2155,Z2155⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7256,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4526 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1494,Z5564,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6713,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3464,(R Z7615 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),Z4868,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z6034,Z1808,Z1808⟩,⟨(R u36 Z2666 36),Z6875,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R Z5220 u84 84),Z1075,Z1075⟩,⟨(R u48 Z2032 48),Z6256,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R Z7130 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z380,(R Z4342 u106 106),Z380,Z380⟩,⟨Z1322,(R Z5382 u86 86),Z1322,Z1322⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨(R u127 Z3252 127),Z7296,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4622 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1522 u62 62),(R Z5733 u106 106),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u113 Z2527 113),Z6744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R Z7714 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z786 79),(R Z5068 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1827 36),Z6082,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6917,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z888,Z5106,Z888,Z888⟩,⟨Z1899,Z6138,Z1899,Z1899⟩,⟨(R u127 Z2847 127),Z6992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4226 u84 84) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R Z5277 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2087,Z6316,Z2087,Z2087⟩,⟨(R Z3096 u28 28),(R Z7181 u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1370 92),(R Z5424 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2326,Z6620,Z2326,Z2326⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7361,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6790,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3620,Z7763,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5162,Z961,Z961⟩,⟨Z1939,Z6182,Z1939,Z1939⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7037,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z291,(R Z4267 u86 86),Z291,Z291⟩,⟨Z1256,(R Z5310 u84 84),Z1256,Z1256⟩,⟨Z2142,Z6436,Z2142,Z2142⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7226,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4488 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,Z5521,Z1452,Z1452⟩,⟨Z2353,Z6670,Z2353,Z2353⟩,⟨Z3395,Z7450,Z3395,Z3395⟩⟩,⟨⟨Z723,(R Z4787 u86 86),Z723,Z723⟩,⟨Z1712,(R Z6004 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6844,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3684,(R Z7827 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,⟨Z1037,(R (R Z5199 u84 84) u86 86),Z1037,Z1037⟩,⟨Z1977,Z6218,Z1977,Z1977⟩,⟨Z2965,Z7096,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R Z5341 u86 86),Z1298,Z1298⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R u126 Z3222 126),(R Z7273 u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4536,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1499,(R Z5570 u106 106),Z1499,Z1499⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6720,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),Z4880,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z6042,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z6885,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4184,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1093,(R Z5227 u84 84),Z1093,Z1093⟩,⟨(R u36 Z2036 36),(R Z6268 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4352,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1326 92),(R (R Z5390 u86 86) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2242,Z6560,Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z7304,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1532,Z5790,Z1532,Z1532⟩,⟨(R u113 Z2531 113),Z6753,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3566,Z7724,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z792 79),(R Z5074 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1831 36),Z6090,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),(R Z6925 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z5118,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1920,Z6146,Z1920,Z1920⟩,⟨Z2855,Z6997,Z2855,Z2855⟩⟩,⟨⟨Z262,(R Z4234 u84 84),Z262,Z262⟩,⟨(R u88 Z1218 88),(R Z5282 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z6334,Z2108,Z2108⟩,⟨(R u92 Z3107 92),Z7191,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z478,Z4440,Z478,Z478⟩,⟨Z1393,(R Z5447 u106 106),Z1393,Z1393⟩,⟨Z2339,(R Z6632 u104 104),Z2339,Z2339⟩,⟨Z3317,Z7387,Z3317,Z3317⟩⟩,⟨⟨Z708,Z4759,Z708,Z708⟩,⟨(R (R Z1631 u24 24) u28 28),Z5966,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6815,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3641,(R Z7778 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5169,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u54 54),Z6194,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2921 49),Z7044,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4278 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1262,(R Z5316 u86 86),Z1262,Z1262⟩,⟨Z2146,Z6494,Z2146,Z2146⟩,⟨(R u127 Z3163 127),Z7244,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z5537,Z1478,Z1478⟩,⟨(R u48 Z2361 48),Z6680,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3417,(R Z7581 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z4813,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6012,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2635 113),Z6851,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3703,Z7839,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R (R Z5203 u84 84) u86 86),Z1046,Z1046⟩,⟨(R Z2002 u47 47),Z6230,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2989,Z7102,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4320,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1308,(R (R Z5356 u86 86) u106 106),Z1308,Z1308⟩,⟨Z2217,Z6536,Z2217,Z2217⟩,⟨(R u63 Z3233 63),Z7279,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4590,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1503,(R Z5601 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6726,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3515,Z7693,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5057 u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1819 36),Z6062,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6901,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4194 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5232 u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2040,Z6276,Z2040,Z2040⟩,⟨(R u127 Z3056 127),(R Z7157 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4374,Z406,Z406⟩,⟨(R u92 Z1330 92),(R (R Z5398 u86 86) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u48 (R u36 Z2253 36) 48),(R Z6576 u104 104),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u127 Z3260 127),Z7331,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨(R u126 Z1542 126),(R Z5818 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2535 113),Z6759,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,Z7738,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5079 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1835 36),Z6104,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6931,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5131 u106 106),Z922,Z922⟩,⟨Z1925,Z6156,Z1925,Z1925⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z7009 u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z270,(R Z4254 u86 86),Z270,Z270⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5289 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6406,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u92 Z3113 92),Z7198,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨(R u92 Z1427 92),(R Z5488 u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2343,(R Z6642 u104 104),Z2343,Z2343⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩,⟨⟨Z714,(R (R Z4768 u84 84) u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5986,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),Z6834,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3668,(R Z7798 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R Z5176 u106 106),Z974,Z974⟩,⟨(R u118 Z1958 118),Z6202,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2943 113),Z7049,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4284 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1286,(R Z5329 u86 86),Z1286,Z1286⟩,⟨Z2151,(R Z6506 u104 104),Z2151,Z2151⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z7250 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4518,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1482,Z5557,Z1482,Z1482⟩,⟨(R u126 Z2394 126),Z6698,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3455,(R Z7590 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),Z4820,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨Z2654,(R Z6866 u104 104),Z2654,Z2654⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z5209 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),Z6244,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u126 Z3002 126),(R Z7121 u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z376 u24 24),Z4334,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u92 Z1317 92),(R (R Z5366 u86 86) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2230,(R Z6544 u104 104),Z2230,Z2230⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7286,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4600,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,(R Z5680 u106 106),Z1511,Z1511⟩,⟨(R u49 Z2518 49),Z6737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3531,Z7700,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z766 15),(R Z5062 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1823 36),(R Z6074 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2718 49),(R Z6910 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4204 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 Z2044 48),Z6284,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3063 127),Z7163,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4392,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1339,(R Z5406 u86 86),Z1339,Z1339⟩,⟨(R u76 Z2278 76),Z6590,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3264,Z7348,Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4662 u106 106),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5835,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6769,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,(R Z7750 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1843 36),Z6118,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,Z5102,Z885,Z885⟩,⟨Z1894,Z6132,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6987,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4220 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z5263 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2050 48),Z6308,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3093 u28 28),Z7173,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z446 65),Z4412,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u28 28),Z5420,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u47 47),Z6610,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3273 63),Z7356,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,Z4698,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5850 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6782,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3617,Z7758,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z5157,Z935,Z935⟩,⟨Z1933,Z6170,Z1933,Z1933⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7027,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z284,(R Z4262 u86 86),Z284,Z284⟩,⟨Z1236,(R Z5301 u84 84),Z1236,Z1236⟩,⟨Z2139,(R Z6422 u104 104),Z2139,Z2139⟩,⟨Z3124,(R Z7220 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z510 u106 106),Z4482,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5510,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u48 Z2349 48),Z6656,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩,⟨⟨Z720,(R Z4781 u84 84),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6841 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3680,(R Z7820 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5195 u84 84) u86 86),Z1025,Z1025⟩,⟨(R u118 Z1969 118),Z6212,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2955 113),Z7062,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4296 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,(R Z5337 u86 86),Z1295,Z1295⟩,⟨Z2156,Z6518,Z2156,Z2156⟩,⟨(R u126 (R u118 Z3218 118) 126),(R Z7258 u104 104),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4528 u106 106),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1495,(R Z5566 u106 106),Z1495,Z1495⟩,⟨(R u48 Z2465 48),Z6714,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,(R Z7617 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z4869 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z6036,Z1809,Z1809⟩,⟨(R u36 Z2667 36),Z6880,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4170,Z139,Z139⟩,⟨Z1081,(R Z5222 u84 84),Z1081,Z1081⟩,⟨Z2033,Z6260,Z2033,Z2033⟩,⟨(R u63 Z3024 63),Z7131,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4343 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1323,(R (R Z5383 u86 86) u106 106),Z1323,Z1323⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨(R u127 Z3253 127),(R Z7300 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1525 u62 62),Z5741,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u113 Z2528 113),Z6745,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,(R Z7715 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z787 79),(R Z5070 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1828 36),Z6084,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6919,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,(R Z5108 u106 106),Z889,Z889⟩,⟨Z1901,Z6140,Z1901,Z1901⟩,⟨(R u127 Z2849 127),Z6993,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,(R (R Z4228 u84 84) u106 106),Z244,Z244⟩,⟨Z1181,(R (R Z5278 u84 84) u106 106),Z1181,Z1181⟩,⟨Z2095,(R Z6322 u104 104),Z2095,Z2095⟩,⟨(R Z3097 u28 28),Z7182,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1371 92),Z5426,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2327,Z6626,Z2327,Z2327⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7367,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z704,(R Z4751 u84 84),Z704,Z704⟩,⟨(R (R Z1627 u24 24) u28 28),Z5960,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2570 113),Z6808,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3632,Z7765,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,Z5163,Z962,Z962⟩,⟨Z1942,Z6184,Z1942,Z1942⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7040,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4268 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1257,(R Z5313 u86 86),Z1257,Z1257⟩,⟨Z2143,Z6440,Z2143,Z2143⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7238,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4490,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,(R Z5525 u106 106),Z1465,Z1465⟩,⟨Z2355,Z6672,Z2355,Z2355⟩,⟨Z3397,(R Z7471 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4792 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1723 36),Z6006,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2632 113),Z6845,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3686,(R Z7831 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5200 u84 84) u86 86),Z1038,Z1038⟩,⟨Z1978,Z6220,Z1978,Z1978⟩,⟨Z2981,Z7097,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1305,(R (R Z5345 u86 86) u106 106),Z1305,Z1305⟩,⟨(R Z2210 u47 47),Z6530,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u118 Z3223 118) 126),(R Z7274 u104 104),(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4542,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1500,Z5579,Z1500,Z1500⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6721,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3493,Z7689,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R Z4883 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2695 u84 84),(R Z6894 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4190 u84 84) u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1097 u24 24),(R (R Z5228 u84 84) u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u36 Z2037 36),Z6270,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3049 127),Z7144,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4360,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u92 Z1327 92),(R Z5392 u86 86),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u48 Z2243 48),Z6566,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3257 127),Z7306,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4638,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u126 Z1533 126),Z5793,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2532 113),Z6754,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,Z7726,Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z5075 u86 86),Z811,Z811⟩,⟨(R u36 Z1832 36),Z6092,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2745 113),Z6927,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3986 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),(R Z5120 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1922,Z6148,Z1922,Z1922⟩,⟨Z2859,Z6998,Z2859,Z2859⟩⟩,⟨⟨Z263,(R Z4242 u84 84),Z263,Z263⟩,⟨(R u88 Z1228 88),(R Z5283 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2121,Z6336,Z2121,Z2121⟩,⟨(R u92 Z3110 92),Z7192,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4444 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u92 Z1421 92),(R Z5457 u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2340,(R Z6634 u104 104),Z2340,Z2340⟩,⟨Z3321,Z7388,Z3321,Z3321⟩⟩,⟨⟨Z710,Z4760,Z710,Z710⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5968,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6829,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3656,(R Z7779 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z5172 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z6196,Z1955,Z1955⟩,⟨(R u49 Z2927 49),(R Z7046 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4279 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1282,(R (R Z5320 u86 86) u106 106),Z1282,Z1282⟩,⟨Z2147,Z6496,Z2147,Z2147⟩,⟨(R u127 Z3164 127),Z7245,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z5540,Z1479,Z1479⟩,⟨(R u48 Z2363 48),Z6686,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3418,Z7583,Z3418,Z3418⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4817,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1761 u100 100),Z6016,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2636 113),Z6853,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3704,Z7841,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R (R Z5205 u84 84) u86 86),Z1048,Z1048⟩,⟨Z2016,Z6232,Z2016,Z2016⟩,⟨(R Z2990 u62 62),Z7104,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z349,Z4322,Z349,Z349⟩,⟨(R Z1314 u28 28),(R Z5361 u86 86),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2218,Z6538,Z2218,Z2218⟩,⟨(R u63 Z3234 63),Z7282,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4592,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1505,Z5654,Z1505,Z1505⟩,⟨(R u49 Z2512 49),Z6727,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3517,Z7694,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z5058 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1820 36),Z6064,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6902,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4196 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z5233 u84 84),Z1129,Z1129⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6278,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u127 Z3057 127),Z7158,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4378,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1331,(R (R Z5400 u86 86) u106 106),Z1331,Z1331⟩,⟨(R u48 Z2254 48),Z6580,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3261 127),Z7343,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z677,(R Z4652 u106 106),Z677,Z677⟩,⟨(R u126 Z1545 126),(R Z5821 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2536 113),Z6761,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3591,(R Z7741 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5081 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1836 36),Z6106,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6935,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,Z5136,Z923,Z923⟩,⟨Z1926,Z6158,Z1926,Z1926⟩,⟨(R (R Z2883 u24 24) u54 54),Z7012,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z272,(R Z4255 u86 86),Z272,Z272⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5292 u84 84) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6408,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u92 Z3115 92),Z7199,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z485 u12 12),Z4470,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5489 u106 106),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2344,(R Z6644 u104 104),Z2344,Z2344⟩,⟨Z3335,(R Z7437 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z715,(R Z4770 u84 84),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5988,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6835,Z2594,Z2594⟩,⟨Z3671,(R Z7799 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z5184,Z980,Z980⟩,⟨Z1959,Z6204,Z1959,Z1959⟩,⟨(R u113 Z2946 113),Z7050,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4286 u86 86) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5331 u86 86),Z1287,Z1287⟩,⟨Z2152,(R Z6508 u104 104),Z2152,Z2152⟩,⟨(R u126 (R u118 Z3211 118) 126),Z7251,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4520,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1490,(R Z5559 u106 106),Z1490,Z1490⟩,⟨(R (R Z2396 u106 106) u112 112),Z6700,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3456,Z7594,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),Z4821,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),Z6028,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2660,(R Z6868 u104 104),Z2660,Z2660⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R Z5210 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),Z6250,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u126 Z3004 126),Z7123,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R Z377 u24 24),Z4336,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u92 Z1318 92),(R Z5367 u86 86),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2231,Z6546,Z2231,Z2231⟩,⟨(R u127 Z3249 127),Z7289,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4604,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5688 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,Z7702,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5064 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u36 Z1824 36),(R Z6076 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2719 49),Z6912,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4206 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5256 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2045 48),Z6290,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3068,Z7166,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R Z4394 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5409 u86 86),Z1341,Z1341⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6592,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z7349,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4664 u106 106),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6770,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3613,(R Z7751 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5088,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6942,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z886,Z5103,Z886,Z886⟩,⟨Z1896,Z6134,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6988,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4222 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z5265 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R Z3094 u28 28),Z7175,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1366 u28 28),Z5422,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2318 u47 47),Z6612,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7358,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z695,Z4700,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5860,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6783,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3618,Z7760,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z937,(R Z5158 u106 106),Z937,Z937⟩,⟨Z1935,Z6172,Z1935,Z1935⟩,⟨(R u88 Z2892 88),Z7028,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z286,(R Z4263 u86 86),Z286,Z286⟩,⟨Z1247,(R Z5304 u84 84),Z1247,Z1247⟩,⟨Z2140,Z6430,Z2140,Z2140⟩,⟨(R u63 Z3140 63),Z7222,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5514 u106 106),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u48 Z2350 48),Z6660,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R Z7446 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z721,(R Z4782 u84 84),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6842,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3682,(R Z7823 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R (R Z5196 u84 84) u86 86),Z1031,Z1031⟩,⟨(R u118 Z1970 118),Z6214,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2956 113),Z7067,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4302 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1296,(R Z5338 u86 86),Z1296,Z1296⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7262,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4532,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1496,(R Z5567 u106 106),Z1496,Z1496⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6715,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3467,Z7626,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),Z4873,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z6038,Z1810,Z1810⟩,⟨Z2678,Z6882,Z2678,Z2678⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4178,Z141,Z141⟩,⟨Z1082,(R Z5223 u84 84),Z1082,Z1082⟩,⟨Z2034,Z6262,Z2034,Z2034⟩,⟨(R u63 Z3025 63),Z7132,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4344 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1324,(R Z5384 u86 86),Z1324,Z1324⟩,⟨Z2240,Z6556,Z2240,Z2240⟩,⟨(R u127 Z3254 127),Z7302,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,Z5750,Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z6747,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3559,(R Z7717 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5071 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1829 36),Z6086,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2739 113),Z6921,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z5113,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1918,(R Z6142 u104 104),Z1918,Z1918⟩,⟨(R u127 Z2850 127),(R Z6994 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R Z4230 u84 84),Z247,Z247⟩,⟨(R u88 Z1216 88),(R Z5279 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2096,(R Z6324 u104 104),Z2096,Z2096⟩,⟨(R u92 Z3101 92),Z7183,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z455,Z4428,Z455,Z455⟩,⟨(R u92 Z1375 92),Z5429,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,⟨(R u127 Z3295 127),(R Z7378 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z705,(R Z4752 u86 86),Z705,Z705⟩,⟨(R (R Z1628 u24 24) u28 28),Z5962,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2571 113),(R Z6811 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3637,Z7767,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5165 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1946,Z6190,Z1946,Z1946⟩,⟨Z2912,Z7042,Z2912,Z2912⟩⟩,⟨⟨Z295,(R Z4270 u86 86),Z295,Z295⟩,⟨Z1259,(R Z5314 u86 86),Z1259,Z1259⟩,⟨Z2144,Z6446,Z2144,Z2144⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7241 u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4494,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,Z5530,Z1470,Z1470⟩,⟨Z2357,Z6674,Z2357,Z2357⟩,⟨Z3399,Z7480,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),Z4799,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,Z6008,Z1737,Z1737⟩,⟨(R u113 Z2633 113),Z6847,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3697,Z7836,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1044,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1044,Z1044⟩,⟨Z1990,Z6222,Z1990,Z1990⟩,⟨(R Z2986 u62 62),Z7098,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4314,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1306,(R Z5352 u86 86),Z1306,Z1306⟩,⟨(R Z2212 u47 47),Z6532,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3226 126),(R Z7275 u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u76 Z609 76),Z4544,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1501,Z5584,Z1501,Z1501⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6722,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3495,(R Z7690 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z6058,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6896,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4191 u84 84) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5229 u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u48 Z2038 48),Z6272,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3050 127),(R Z7154 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4364,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u92 Z1328 92),(R Z5394 u86 86),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6568,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R u127 Z3258 127),Z7321,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u126 Z1536 126),(R Z5796 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2533 113),Z6755,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,(R Z7734 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1833 36),Z6098,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6928,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3988 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u86 86),Z5127,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1923,Z6150,Z1923,Z1923⟩,⟨(R Z2880 u54 54),Z7004,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z267,(R Z4244 u84 84),Z267,Z267⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5285 u84 84) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),Z6338,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3111,(R Z7195 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R Z481 u12 12),Z4452,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R Z5474 u106 106),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2341,(R Z6636 u104 104),Z2341,Z2341⟩,⟨Z3324,Z7389,Z3324,Z3324⟩⟩,⟨⟨Z711,(R Z4761 u106 106),Z711,Z711⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5978,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2575 113),Z6830,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3661,Z7788,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5173 u106 106),Z969,Z969⟩,⟨(R u118 Z1956 118),Z6198,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2932 49),Z7047,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4280 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1283,(R Z5327 u86 86),Z1283,Z1283⟩,⟨Z2149,Z6500,Z2149,Z2149⟩,⟨(R u127 Z3165 127),Z7247,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5552 u106 106),Z1480,Z1480⟩,⟨(R u126 Z2382 126),Z6688,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3420,Z7585,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),Z4818,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6018,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,(R Z6864 u104 104),Z2645,Z2645⟩,⟨Z3706,Z7843,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z5206 u84 84) u86 86),Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z6234,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2992 126),Z7106,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨(R u92 Z1315 92),(R Z5364 u86 86),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2223,Z6540,Z2223,Z2223⟩,⟨(R u63 Z3238 63),Z7283,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R Z4593 u106 106),Z618,Z618⟩,⟨Z1506,(R Z5656 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z6728,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3527,Z7696,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z761 15),(R Z5059 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1821 36),Z6068,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6906,Z2700,Z2700⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4198 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R Z5244 u84 84),Z1141,Z1141⟩,⟨(R u36 Z2042 36),Z6280,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3061 127),Z7160,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4388,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1332,(R (R Z5401 u86 86) u106 106),Z1332,Z1332⟩,⟨(R u36 Z2256 36),Z6584,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3262 127),(R Z7346 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z683,(R Z4654 u106 106),Z683,Z683⟩,⟨(R Z1547 u86 86),Z5823,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2537 113),Z6764,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,Z7744,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1837 36),Z6108,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6936,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z5139,Z925,Z925⟩,⟨Z1928,Z6160,Z1928,Z1928⟩,⟨(R Z2884 u24 24),(R Z7018 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z275,(R Z4258 u86 86),Z275,Z275⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5293 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,Z6410,Z2135,Z2135⟩,⟨(R u92 Z3116 92),Z7216,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u76 Z486 76),Z4472,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z5491 u106 106),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2345,(R Z6650 u104 104),Z2345,Z2345⟩,⟨Z3366,Z7439,Z3366,Z3366⟩⟩,⟨⟨Z717,(R Z4775 u84 84),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5990,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6836,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3672,(R Z7800 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5190,Z986,Z986⟩,⟨(R u118 Z1960 118),(R Z6206 u104 104),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2947 113),Z7052,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4288 u86 86) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1288,(R Z5332 u86 86),Z1288,Z1288⟩,⟨Z2153,Z6512,Z2153,Z2153⟩,⟨(R u126 (R u118 Z3212 118) 126),Z7253,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u76 Z600 76),Z4522,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1492,Z5561,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z7596,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),Z4824,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨(R u36 Z2664 36),Z6870,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4162 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R Z5211 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,Z6252,Z2029,Z2029⟩,⟨(R u126 Z3009 126),Z7125,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R Z378 u24 24),Z4338,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1320,(R Z5368 u86 86),Z1320,Z1320⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨(R u127 Z3250 127),Z7291,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4612,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5718 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R Z6741 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3538,Z7708,Z3538,Z3538⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5065 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1825 36),Z6078,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6913,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4210 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5259 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6292,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z3071,Z7167,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R Z4396 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z5415 u86 86),Z1355,Z1355⟩,⟨Z2295,Z6600,Z2295,Z2295⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7350,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z690,(R Z4668 u106 106),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6772 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3614,(R Z7753 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z864,Z5090,Z864,Z864⟩,⟨Z1873,Z6126,Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6943,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27092 ok27092)
