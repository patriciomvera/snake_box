import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s22885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783712100156801052) (lf 57349) (lf 57349)) (node (lf 32439150206995) (lf 129755190755366) (lf 32439150206995) (lf 32439150206995)) (node (lf 1126021967331868826) (lf 882803390479368242) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178765)) (node (node (lf 42334217707533) (lf 1135002771930857516) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959857197) (lf 14497079400) (lf 3959857197) (lf 3959857197)) (node (lf 8255266859) (lf 1099008065946943596) (lf 8255266859) (lf 8255266859)) (lf 3309941)) (node (node (lf 99516339626131) (lf 9150512901047276126260) (lf 99516339626131) (lf 99516339626131)) (node (lf 99740291233317385855918146) (lf 129756868476936) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7852679219) (lf 1080971125033140276)) (node (node (lf 221199) (lf 122608700391432) (lf 221199) (lf 221199)) (node (lf 131955087179920) (lf 81370840088596) (lf 131955087179920) (lf 131955087179920)) (lf 8255332411) (lf 8043483061248158040088))) (node (node (node (lf 1204363) (lf 9297942725255005323292) (lf 1204363) (lf 1204363)) (node (lf 1089973376620322962) (lf 1099000916034355242) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 876647) (lf 972886384317087812) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 1171471) (lf 918836583665713196) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 76968364179464) (lf 565315) (lf 565315)) (lf 68727060930637) (lf 702645107102547992)) (node (node (lf 5838659603) (lf 9298077847537477845046) (lf 5838659603) (lf 5838659603)) (node (lf 59928551710789) (lf 8707529812508821061644) (lf 59928551710789) (lf 59928551710789)) (lf 13724936103172250681396) (lf 918844288233209928)) (node (node (lf 10805813401) (lf 1004400582834143244) (lf 10805813401) (lf 10805813401)) (node (lf 14564352149) (lf 9002920916466635718676) (lf 14564352149) (lf 14564352149)) (lf 8389566557) (lf 6641611576436974796824))) (node (node (node (lf 1105927) (lf 7527109337371195686940) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1004418178778546244) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 1062957271447470148) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 1140965388) (lf 1135026961187029036) (lf 1140965388) (lf 1140965388)) (node (lf 8412634141899923931268) (lf 1062930883167813640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1135039063399416012) (lf 878304192388087836)) (node (node (lf 119307817394325) (lf 8043708267617806041160) (lf 119307817394325) (lf 119307817394325)) (node (lf 130305886871749) (lf 9002812825677532119052) (lf 130305886871749) (lf 130305886871749)) (lf 16980549861) (lf 6715299469142098378768)) (node (node (lf 1400875) (lf 105013292875796) (lf 1400875) (lf 1400875)) (node (lf 64877025181718) (lf 882803388063301670) (lf 64877025181718) (lf 64877025181718)) (lf 2105583) (lf 8855247886883911794712))) (node (node (node (lf 5033271307) (lf 8043708243428550230044) (lf 5033271307) (lf 5033271307)) (node (lf 991257) (lf 122609103241290) (lf 991257) (lf 991257)) (node (lf 6912794663) (lf 118760812642378) (lf 6912794663) (lf 6912794663)) (lf 3260771)) (node (node (lf 14161191059) (lf 9298122879135705120814) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 1098976173398310920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 136352529055788)) (node (node (lf 14698111115) (lf 9298276019115222040654) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092016033906830) (lf 8707773006888699510796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577650871) (lf 9150395787665754980368)) (node (node (lf 7315234859) (lf 1062954525352886292) (lf 7315234859) (lf 7315234859)) (node (lf 14564384921) (lf 801734199140040746) (lf 14564384921) (lf 14564384921)) (lf 141304157634800) (lf 9150485864056349065240)))) (node (node (node (node (lf 548869) (lf 900805692213264412) (lf 548869) (lf 548869)) (node (lf 92487031301390908245950482) (lf 882810541734133802) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 9002920932959310135346) (lf 8389369947) (lf 8389369947)) (lf 3326221)) (node (node (lf 81000834017453136196747268) (lf 918833285130780716) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 434221) (lf 134154915668084) (lf 434221) (lf 434221)) (node (lf 15906726091) (lf 1099008059235991656) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 99516339658901) (lf 9150566944242804670516) (lf 99516339658901) (lf 99516339658901)) (node (lf 99740291233317385788735498) (lf 134148203970568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577896691) (lf 1135014320561684532)) (node (node (lf 1319063) (lf 14497079304) (lf 1319063) (lf 1319063)) (node (lf 63228026183699) (lf 7305676346494193844244) (lf 63228026183699) (lf 63228026183699)) (lf 16980599019) (lf 783709901133545496))) (node (node (node (lf 1089541) (lf 7527082315773431414812) (lf 1089541) (lf 1089541)) (node (lf 3557187605) (lf 1004418177570586674) (lf 3557187605) (lf 3557187605)) (node (lf 1892581) (lf 9002902928456405270596) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 5301739535) (lf 1135009369000722476) (lf 5301739535) (lf 5301739535)) (node (lf 1614019) (lf 891789696731021320) (lf 1614019) (lf 1614019)) (lf 110016824881924623630630988) (lf 878300893584719896)) (node (node (lf 12282175639) (lf 9298140897932261146678) (lf 12282175639) (lf 12282175639)) (node (lf 59928551710733) (lf 891789696731234316) (lf 59928551710733) (lf 59928551710733)) (lf 139104933028083) (lf 1117002671837872200)) (node (node (lf 319523) (lf 1004413776973873164) (lf 319523) (lf 319523)) (node (lf 16443449541) (lf 1062968269248233492) (lf 16443449541) (lf 16443449541)) (lf 141304224719085) (lf 7600842268271616311320))) (node (node (node (lf 13355835527) (lf 9297996768450533867548) (lf 13355835527) (lf 13355835527)) (node (lf 135252682399922) (lf 122608700686404) (lf 135252682399922) (lf 135252682399922)) (node (lf 7315693637) (lf 9003074065242245660740) (lf 7315693637) (lf 7315693637)) (lf 3195211)) (node (node (lf 1187983) (lf 7600869301964008489006) (lf 1187983) (lf 1187983)) (node (lf 98531217785703672605851654) (lf 6174326792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211047) (lf 1080971123422527516)) (node (node (lf 118757524684948) (lf 9298239987019668127816) (lf 118757524684948) (lf 118757524684948)) (node (lf 13758931085) (lf 882782498953134092) (lf 13758931085) (lf 13758931085)) (lf 2023543) (lf 6641530507245635469328)) (node (node (lf 90068884532266470469812234) (lf 1004400583371014164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748119) (lf 107758314094630) (lf 119311441748119) (lf 119311441748119)) (lf 2056431) (lf 7379517368183718068248))) (node (node (node (lf 10403029131) (lf 8855401011470265925660) (lf 10403029131) (lf 10403029131)) (node (lf 8254873643) (lf 1099000918181838922) (lf 8254873643) (lf 8254873643)) (node (lf 66528037642343) (lf 1062960569982451786) (lf 66528037642343) (lf 66528037642343)) (lf 3228009)) (node (node (lf 14161240211) (lf 7379517383576880857140) (lf 14161240211) (lf 14161240211)) (node (lf 57729259986953) (lf 1062957271447273480) (lf 57729259986953) (lf 57729259986953)) (lf 62129789829224) (lf 878304193596047406)) (node (node (lf 51129237020685) (lf 9298276025712291807322) (lf 51129237020685) (lf 51129237020685)) (node (lf 16174932169) (lf 118756651794444) (lf 16174932169) (lf 16174932169)) (lf 8121147497) (lf 9150422809263519252496)) (node (node (lf 1433647) (lf 105014769303590) (lf 1433647) (lf 1433647)) (node (lf 14564270233) (lf 972885283060613162) (lf 14564270233) (lf 14564270233)) (lf 3219847) (lf 9298077831044803428376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713892892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133602945179827) (lf 1004418177033715754) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241755165) (lf 118759201931314) (lf 6241755165) (lf 6241755165)) (lf 3293461)) (node (node (lf 112710479093899) (lf 837769590141796396) (lf 112710479093899) (lf 112710479093899)) (node (lf 1024045) (lf 134155384815708) (lf 1024045) (lf 1024045)) (lf 16846250187) (lf 878297594512916496)) (node (node (lf 12147957909) (lf 9298276004821570879540) (lf 12147957909) (lf 12147957909)) (node (lf 120410416439435) (lf 666609713215078412) (lf 120410416439435) (lf 120410416439435)) (lf 16577880243) (lf 918841538581725238)) (node (node (lf 1269911) (lf 129755190755336) (lf 1269911) (lf 1269911)) (node (lf 12470512453668770955282) (lf 7453367392674450538516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846315707) (lf 900803493190008856))) (node (node (node (lf 1409392645) (lf 9297969746852769595420) (lf 1409392645) (lf 1409392645)) (node (lf 958517) (lf 105015306682418) (lf 958517) (lf 958517)) (node (lf 1925351) (lf 8707773037675025088580) (lf 1925351) (lf 1925351)) (lf 3178809)) (node (node (lf 13892722831) (lf 981896874993221676) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 76971988058120) (lf 1613893) (lf 1613893)) (lf 110016824881924623227781164) (lf 1116999920173121560)) (node (node (lf 12282159239) (lf 9298059835337991585850) (lf 12282159239) (lf 12282159239)) (node (lf 59929625468941) (lf 1062926485121449996) (lf 59929625468941) (lf 59929625468941)) (lf 139104664576181) (lf 963883583041880142)) (node (node (lf 1876149) (lf 122610043158540) (lf 1876149) (lf 1876149)) (node (lf 134154915823812) (lf 1098959680724238356) (lf 134154915823812) (lf 134154915823812)) (lf 140754468946156) (lf 9297942723055982067736))) (node (node (node (lf 13745036271621) (lf 9150485866255372320796) (lf 13745036271621) (lf 13745036271621)) (node (lf 3691421721) (lf 1099000917779185732) (lf 3691421721) (lf 3691421721)) (node (lf 1941733) (lf 118760544206918) (lf 1941733) (lf 1941733)) (lf 3342667)) (node (node (lf 1204243) (lf 7600878309163263246382) (lf 1204243) (lf 1204243)) (node (lf 127008023060679) (lf 891806189405683720) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 107214463729708)) (node (node (lf 3959644179) (lf 9298140910026889052236) (lf 3959644179) (lf 3959644179)) (node (lf 1695823) (lf 972886380558991372) (lf 1695823) (lf 1695823)) (lf 16712130803) (lf 810727101253910544)) (node (node (lf 129204361715851) (lf 1004413777510744084) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116066455) (lf 945864778902454310) (lf 135804116066455) (lf 135804116066455)) (lf 2023647) (lf 8855256894083166552088))) (node (node (node (lf 11476885643) (lf 9150666010240467468316) (lf 11476885643) (lf 11476885643)) (node (lf 1126004372998078634) (lf 115461539561554) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282160193960349040712) (lf 115455700992082) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178861)) (node (node (lf 10182728842672787832836) (lf 9150422829054728552500) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13490512069) (lf 118760543928328) (lf 13490512069) (lf 13490512069)) (lf 16175194349) (lf 1080971124630487086)) (node (node (lf 86322065875085) (lf 105013292728328) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963857) (lf 76972794019852) (lf 13758963857) (lf 13758963857)) (lf 141303956283609) (lf 9298275985030361579536)) (node (node (lf 16040452267) (lf 107764957872166) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 891806191687614506) (lf 51133398278219) (lf 51133398278219)) (lf 3318163) (lf 8043744270026546003992)))) (node (node (node (node (lf 1597573) (lf 7379481341585722294300) (lf 1597573) (lf 1597573)) (node (lf 837769598330101906) (lf 105014769811498) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1827023) (lf 1098976173398655026) (lf 1827023) (lf 1827023)) (lf 3227943)) (node (node (lf 702640716170477700) (lf 1080963973643681836) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8388976669) (lf 134155384815720) (lf 8388976669) (lf 8388976669)) (lf 1941613) (lf 900827137522073616)) (node (node (lf 6641530511650192507012) (lf 8855337975369133785142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8634058123378647646346) (lf 7453151215494289850380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007157) (lf 900827140340645946)) (node (node (lf 1237135) (lf 860268902083624972) (lf 1237135) (lf 1237135)) (node (lf 14698569875) (lf 9002893894868871446548) (lf 14698569875) (lf 14698569875)) (lf 9298289549712696230074) (lf 981868287690637336))) (node (node (node (lf 1155205) (lf 8855256896282189807644) (lf 1155205) (lf 1155205)) (node (lf 16443154611) (lf 1099000916571226162) (lf 16443154611) (lf 16443154611)) (node (lf 1925315) (lf 118760409989188) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 13892706439) (lf 1117005965339246636) (lf 13892706439) (lf 13892706439)) (node (lf 11953940561512599404548) (lf 882786895388639240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 139104396091597) (lf 107212853051420)) (node (node (lf 1253401) (lf 9298276008120105762874) (lf 1253401) (lf 1253401)) (node (lf 486439342458830860) (lf 765688909446594572) (lf 486439342458830860) (lf 486439342458830860)) (lf 139104933028021) (lf 1135043458626453624)) (node (node (lf 56628540137479) (lf 122604942589964) (lf 56628540137479) (lf 56628540137479)) (node (lf 134154513055892) (lf 882798990016725030) (lf 134154513055892) (lf 134154513055892)) (lf 974959) (lf 7527082313574408159256))) (node (node (node (lf 9740205138888510980100) (lf 8043699236229295472668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8120623129) (lf 1062972120894373958) (lf 8120623129) (lf 8120623129)) (node (lf 1892455) (lf 1098987168514932806) (lf 1892455) (lf 1892455)) (lf 3293523)) (node (node (lf 3025491222364862709779) (lf 9297996778346138517550) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8486466157489772093634) (lf 945853783786012680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943823) (lf 109964249595948)) (node (node (lf 14698127515) (lf 8855401038958056620110) (lf 14698127515) (lf 14698127515)) (node (lf 60478441701390) (lf 9002902897670079692812) (lf 60478441701390) (lf 60478441701390)) (lf 16577880279) (lf 6641611572038928285712)) (node (node (lf 128654538793098) (lf 122610043224084) (lf 128654538793098) (lf 128654538793098)) (node (lf 9076798002144061472918) (lf 134148203970598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445859000902036996286) (lf 9297996766251510611992))) (node (node (node (lf 1155085) (lf 819750793317302316) (lf 1155085) (lf 1155085)) (node (lf 483381) (lf 1098993770618060882) (lf 483381) (lf 483381)) (node (lf 7315742763) (lf 129756868477020) (lf 7315742763) (lf 7315742763)) (lf 3178869)) (node (node (lf 10182836931263069331460) (lf 9298059832039456702516) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 118760746303684) (lf 1062960569982205960) (lf 118760746303684) (lf 118760746303684)) (lf 1974509) (lf 918841538447507508)) (node (node (lf 87971467575444) (lf 105014769303560) (lf 87971467575444) (lf 87971467575444)) (node (lf 113263389507728) (lf 1098955282677825548) (lf 113263389507728) (lf 113263389507728)) (lf 136905708437720) (lf 6715317487938654404632)) (node (node (lf 16174669969) (lf 122609640030246) (lf 16174669969) (lf 16174669969)) (node (lf 549489738181591066) (lf 1062968270724628522) (lf 549489738181591066) (lf 549489738181591066)) (lf 3211529) (lf 9298140881439586730008))))) (node (node (node (node (node (lf 90117) (lf 810733698323677212) (lf 90117) (lf 90117)) (node (lf 63225878437907) (lf 129757338239014) (lf 63225878437907) (lf 63225878437907)) (node (lf 1126021967331803290) (lf 8707746006181656166450) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195149)) (node (node (lf 42334217805837) (lf 819754091852234796) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959791645) (lf 14967046248) (lf 3959791645) (lf 3959791645)) (node (lf 7181262891) (lf 129749620686940) (lf 7181262891) (lf 7181262891)) (lf 3342709)) (node (node (lf 10537312403) (lf 9298086853637220974644) (lf 10537312403) (lf 10537312403)) (node (lf 99739700883462732043010058) (lf 134154915053576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8255332435) (lf 1116991671687872547)) (node (node (lf 188431) (lf 122608834625544) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 1062930883167961108) (lf 1728595) (lf 1728595)) (lf 8255266907) (lf 8855139800492854706200))) (node (node (node (lf 1597579) (lf 6715425576528734748700) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 882810542271004722) (lf 1482805) (lf 1482805)) (node (lf 942183) (lf 891820484533469252) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 1140973579) (lf 927843783054671916) (lf 1140973579) (lf 1140973579)) (node (lf 581699) (lf 765688905285599240) (lf 581699) (lf 581699)) (lf 68727060930605) (lf 878287699444989976)) (node (node (lf 5838921751) (lf 9150512902146787754038) (lf 5838921751) (lf 5838921751)) (node (lf 42336231399437) (lf 9002677717688710758412) (lf 42336231399437) (lf 42336231399437)) (lf 13724918087124272316468) (lf 927851487487967304)) (node (node (lf 10805813393) (lf 882810539720867852) (lf 10805813393) (lf 10805813393)) (node (lf 16443400389) (lf 9002956945263654748180) (lf 16443400389) (lf 16443400389)) (lf 8389501021) (lf 6715398552731947221016))) (node (node (node (lf 2617319431) (lf 7600896313666168111132) (lf 2617319431) (lf 2617319431)) (node (lf 3691405351) (lf 122610043617348) (lf 3691405351) (lf 3691405351)) (node (lf 7852597349) (lf 1098986069003305028) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 1140965384) (lf 1117024657037197356) (lf 1140965384) (lf 1140965384)) (node (lf 1630279) (lf 1098959680723648520) (lf 1630279) (lf 1630279)) (lf 1135039063399366860) (lf 900827138327379996)) (node (node (lf 87971199107220) (lf 9150512912042392404040) (lf 87971199107220) (lf 87971199107220)) (node (lf 112713566560397) (lf 7305793435686459179020) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 9150269686876188377104)) (node (node (lf 32438747504683) (lf 122605478920212) (lf 32438747504683) (lf 32438747504683)) (node (lf 64877025083414) (lf 1098976173398310950) (lf 64877025083414) (lf 64877025083414)) (lf 2105567) (lf 9150395792063801491480))) (node (node (node (lf 2885902347) (lf 8855364982673246896156) (lf 2885902347) (lf 2885902347)) (node (lf 1405189058061565976) (lf 122609103339594) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 16040911047) (lf 1062968272872112202) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 12013723795) (lf 9150666020136072118318) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 909834881834975240) (lf 1646665) (lf 1646665)) (lf 8855513644349823500462) (lf 138551552344108)) (node (node (lf 14698373275) (lf 9298140915524447191126) (lf 14698373275) (lf 14698373275)) (node (lf 13893214409) (lf 9002920912068589207564) (lf 13893214409) (lf 13893214409)) (lf 9150697582724241866934) (lf 9297969740255699828752)) (node (node (lf 59926403964941) (lf 1062972117538930708) (lf 59926403964941) (lf 59926403964941)) (node (lf 136903762043081) (lf 9002812842170206535722) (lf 136903762043081) (lf 136903762043081)) (lf 3162371) (lf 9298059816646293913624)))) (node (node (node (node (lf 155655) (lf 918820090991181852) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 1004410480452206634) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869853) (lf 945853784457363506) (lf 6241869853) (lf 6241869853)) (lf 3178773)) (node (node (lf 81000834017453136398098436) (lf 1080962874132037676) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 434205) (lf 134155385634932) (lf 434205) (lf 434205)) (lf 15906726059) (lf 878285499884830736)) (node (node (lf 10537345173) (lf 9298140896832749518900) (lf 10537345173) (lf 10537345173)) (node (lf 120410416455883) (lf 129749620686856) (lf 120410416455883) (lf 120410416455883)) (lf 16846332147) (lf 837769590745808950)) (node (node (lf 1319055) (lf 14967046152) (lf 1319055) (lf 1319055)) (node (lf 12470512453668972421186) (lf 9002776801278559600660) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980599003) (lf 810731499300421656))) (node (node (node (lf 872488965) (lf 7600869292068403839004) (lf 872488965) (lf 872488965)) (node (lf 7852171315) (lf 118760075051058) (lf 7852171315) (lf 7852171315)) (node (lf 1925349) (lf 972888583340376132) (lf 1925349) (lf 1925349)) (lf 3195187)) (node (node (lf 5301985295) (lf 1080973869248479276) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 909804095508938760) (lf 1630403) (lf 1630403)) (lf 110016382146554406048989228) (lf 878304192119652376)) (node (node (lf 14429659287) (lf 9150666024534118629430) (lf 14429659287) (lf 14429659287)) (node (lf 59929625468997) (lf 909804095509151756) (lf 59929625468997) (lf 59929625468997)) (lf 16712114419) (lf 1135017070347386952)) (node (node (lf 352291) (lf 945860934504169484) (lf 352291) (lf 352291)) (node (lf 14564237461) (lf 1098997066267262996) (lf 14564237461) (lf 14564237461)) (lf 1153060609606975724) (lf 7895990173451506008088))) (node (node (node (lf 13355901063) (lf 7527172387765978988572) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161174) (lf 1062957277017636932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564549) (lf 972888583474593862) (lf 7852564549) (lf 7852564549)) (lf 3244363)) (node (node (lf 10805715085) (lf 9150395804158429397038) (lf 10805715085) (lf 10805715085)) (node (lf 118211393167559) (lf 129749620146184) (lf 118211393167559) (lf 118211393167559)) (lf 7584211023) (lf 1116999920441557020)) (node (node (lf 118757994471574) (lf 8043708269816829296716) (lf 118757994471574) (lf 118757994471574)) (node (lf 15906480269) (lf 882782499758440460) (lf 15906480269) (lf 15906480269)) (lf 8121147479) (lf 6862891436130552741904)) (node (node (lf 90068884532267569981440010) (lf 882810540257738772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804250415303) (lf 107759119400998) (lf 135804250415303) (lf 135804250415303)) (lf 2056415) (lf 7527091320773662916632))) (node (node (node (lf 11476770955) (lf 9298122869240100470812) (lf 11476770955) (lf 11476770955)) (node (lf 102816351084699) (lf 118761350226002) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 9003074068540780544074) (lf 66528037642341) (lf 66528037642341)) (lf 3260777)) (node (node (lf 14161436819) (lf 7527091336166825705524) (lf 14161436819) (lf 14161436819)) (node (lf 57729259970569) (lf 1098986069003108360) (lf 57729259970569) (lf 57729259970569)) (lf 7584202860) (lf 918841538044854318)) (node (node (lf 6241361941) (lf 9298276037806919712880) (lf 6241361941) (lf 6241361941)) (node (lf 13893181585) (lf 118756651892748) (lf 13893181585) (lf 13893181585)) (lf 8121131113) (lf 9297996761853464100880)) (node (node (lf 60476293988366) (lf 122606955348006) (lf 60476293988366) (lf 60476293988366)) (node (lf 16711884953) (lf 882798992432857130) (lf 16711884953) (lf 16711884953)) (lf 3260675) (lf 8855364980474223640600)))) (node (node (node (node (lf 1106053) (lf 1080949679992438812) (lf 1106053) (lf 1106053)) (node (lf 102816485367955) (lf 118760074985514) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389369885) (lf 118759202029618) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 86321394720901) (lf 900819985864507436) (lf 86321394720901) (lf 86321394720901)) (node (lf 1024029) (lf 129755190755432) (lf 1024029) (lf 1024029)) (lf 16846250155) (lf 878300893047848976)) (node (node (lf 99516339626117) (lf 8855274924974350483510) (lf 99516339626117) (lf 99516339626117)) (node (lf 8634058124478226456770) (lf 6567707499954620760076) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846315699) (lf 927848737836482614)) (node (node (lf 1269903) (lf 129757338238984) (lf 1269903) (lf 1269903)) (node (lf 14698602707) (lf 882786896999645204) (lf 14698602707) (lf 14698602707)) (lf 16846250203) (lf 918817891967926296))) (node (node (node (lf 4630618117) (lf 6863008536317934354460) (lf 4630618117) (lf 4630618117)) (node (lf 7852171285) (lf 122607492726834) (lf 7852171285) (lf 7852171285)) (node (lf 1990887) (lf 9002920942854914785348) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 11745222795) (lf 1117004865827602476) (lf 11745222795) (lf 11745222795)) (node (lf 11953940561512800755778) (lf 76972793364488) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 139104396091627) (lf 1135014318682636312)) (node (node (lf 14429642887) (lf 9298077849736501100602) (lf 14429642887) (lf 14429642887)) (node (lf 414373501882368012) (lf 1098955282677284876) (lf 414373501882368012) (lf 414373501882368012)) (lf 16443662517) (lf 1080977173353726030)) (node (node (lf 15302295684) (lf 105012756447244) (lf 15302295684) (lf 15302295684)) (node (lf 118761350267028) (lf 1062930883168501780) (lf 118761350267028) (lf 118761350267028)) (lf 139105000128748) (lf 6715425574329711493144))) (node (node (node (lf 40133315338245) (lf 9298059818845317169180) (lf 40133315338245) (lf 40133315338245)) (node (lf 8120623157) (lf 1004413780866187334) (lf 8120623157) (lf 8120623157)) (node (lf 16443547845) (lf 1062968272603676742) (lf 16443547845) (lf 16443547845)) (lf 3162451)) (node (node (lf 3422724115) (lf 7896026214343152943150) (lf 3422724115) (lf 3422724115)) (node (lf 118210990497927) (lf 118758664650760) (lf 118210990497927) (lf 118210990497927)) (lf 16175194347) (lf 100060054863916)) (node (node (lf 10537361555) (lf 9150666036628746534988) (lf 10537361555) (lf 10537361555)) (node (lf 61028197556295) (lf 891789698207891468) (lf 61028197556295) (lf 61028197556295)) (lf 16712130791) (lf 819734300642869264)) (node (node (lf 129205167022219) (lf 945860935041040404) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798002144061571270) (lf 118760543928358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023615) (lf 9150404799263056248856))) (node (node (node (lf 13624369291) (lf 9298239962830412316700) (lf 13624369291) (lf 13624369291)) (node (lf 1126004372998078618) (lf 122609640210514) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196222757368004680) (lf 1062964968028962898) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244397)) (node (node (lf 10182836931263069331474) (lf 9297996781644673400884) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 119310502125765) (lf 108857825738760) (lf 119310502125765) (lf 119310502125765)) (lf 16175194349) (lf 878301994975412276)) (node (node (lf 88521223348365) (lf 122605478772744) (lf 88521223348365) (lf 88521223348365)) (node (lf 16174915729) (lf 1062926485121892364) (lf 16174915729) (lf 16174915729)) (lf 1153058410315284696) (lf 702645107706527768)) (node (node (lf 1071961176664260750) (lf 122608700391462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978123) (lf 945849387216158762) (lf 67626206978123) (lf 67626206978123)) (lf 3326211) (lf 9150548914451132366872)))) (node (node (node (node (lf 1138823) (lf 7527055294175667142684) (lf 1138823) (lf 1138823)) (node (lf 1089973376620331187) (lf 122606955855914) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 843877) (lf 1062947375842918450) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 918813498284261508) (lf 1116992771199516716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564859) (lf 1099008064269221996) (lf 1564859) (lf 1564859)) (lf 62129722712141) (lf 927848735286345744)) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 8634058124478159274122) (lf 972858892767887372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867061) (lf 927848738104918074)) (node (node (lf 1564823) (lf 1004384090159480844) (lf 1564823) (lf 1564823)) (node (lf 8929206034056095482002) (lf 891794097059708948) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 1080947480969183256))) (node (node (node (lf 13221601413) (lf 9150404801462079504412) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 909834889686761540) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990851) (lf 1062968272469459012) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 13892968591) (lf 1135020364117164076) (lf 13892968591) (lf 13892968591)) (node (lf 13758963909) (lf 891794094777597960) (lf 13758963909) (lf 13758963909)) (lf 139104127590605) (lf 878297595318222876)) (node (node (lf 1677893641) (lf 8043699260418551283784) (lf 1677893641) (lf 1677893641)) (node (lf 13758980293) (lf 7231925394598193938444) (lf 13758980293) (lf 13758980293)) (lf 16712114405) (lf 5756068777307456864272)) (node (node (lf 10846928735012479320070) (lf 1062972117002059788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 134154915709076) (lf 118758664650790) (lf 134154915709076) (lf 134154915709076)) (lf 8188248174) (lf 7600869289869380583448))) (node (node (node (lf 9740205143286557491204) (lf 8855355975473992138780) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434201) (lf 1004418179181199434) (lf 434201) (lf 434201)) (node (lf 7986815079) (lf 1062958370959196230) (lf 7986815079) (lf 7986815079)) (lf 3342675)) (node (node (lf 10134659219) (lf 9150485876150976970798) (lf 10134659219) (lf 10134659219)) (node (lf 7896134315035445444742) (lf 118759201587208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040943791) (lf 113262784528428)) (node (node (lf 12550627475) (lf 9298122896727891165262) (lf 12550627475) (lf 12550627475)) (node (lf 13893198023) (lf 972888579582279692) (lf 13893198023) (lf 13893198023)) (lf 16577880247) (lf 7379508356586416799760)) (node (node (lf 128655344099466) (lf 122605479362580) (lf 128655344099466) (lf 128655344099466)) (node (lf 9076798001593970114710) (lf 129749620686886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050873) (lf 7527172385566955733016))) (node (node (node (lf 24740152582155) (lf 900815587817930796) (lf 24740152582155) (lf 24740152582155)) (node (lf 483373) (lf 1099000918718709842) (lf 483373) (lf 483373)) (node (lf 7449960523) (lf 134154915053660) (lf 7449960523) (lf 7449960523)) (lf 3195253)) (node (node (lf 86321931657363) (lf 8043699249423435006004) (lf 86321931657363) (lf 86321931657363)) (node (lf 1663051) (lf 1098989367538040840) (lf 1663051) (lf 1663051)) (lf 2105585) (lf 927848737702264884)) (node (node (lf 87971467575436) (lf 105015306240008) (lf 87971467575436) (lf 87971467575436)) (node (lf 1080977173958426768) (lf 9003074034455920082956) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 140754200477912) (lf 7379400274593406222360)) (node (node (lf 1974417) (lf 14967046182) (lf 1974417) (lf 1974417)) (node (lf 138003407790235) (lf 1098971775352242218) (lf 138003407790235) (lf 138003407790235)) (lf 3260681) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 155653) (lf 819740897712635932) (lf 155653) (lf 155653)) (node (lf 92484965266054652776169490) (lf 134153237332006) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956382669815962) (lf 9002893911361545863218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260685)) (node (node (lf 81000834017446539126980612) (lf 837768490630152236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389091373) (lf 129756869156972) (lf 8389091373) (lf 8389091373)) (node (lf 16040960235) (lf 134148204068956) (lf 16040960235) (lf 16040960235)) (lf 3252619)) (node (node (lf 12147925139) (lf 9150548929844295155764) (lf 12147925139) (lf 12147925139)) (node (lf 99740291179273090748661770) (lf 6980075528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7718199347) (lf 1116991671687995444)) (node (node (lf 1745010702) (lf 122609103093768) (lf 1745010702) (lf 1745010702)) (node (lf 63228026216531) (lf 1098959680723795988) (lf 63228026216531) (lf 63228026216531)) (lf 8255266875) (lf 9150287705672744402968))) (node (node (node (lf 1597587) (lf 6862999529118679597084) (lf 1597587) (lf 1597587)) (node (lf 3557187605) (lf 1004410480989077554) (lf 3557187605) (lf 3557187605)) (node (lf 942187) (lf 891820485338775620) (lf 942187) (lf 942187)) (lf 3309867)) (node (node (lf 1140973575) (lf 1080966172666970156) (lf 1140973575) (lf 1140973575)) (node (lf 614467) (lf 801717702841434120) (lf 614467) (lf 614467)) (lf 62129722466349) (lf 83565836787736)) (node (node (lf 10268893331) (lf 9298086854736732602422) (lf 10268893331) (lf 10268893331)) (node (lf 59929625469003) (lf 801717702841647116) (lf 59929625469003) (lf 59929625469003)) (lf 13724936101522781798452) (lf 981894683016511560)) (node (node (lf 10805780625) (lf 1004410478438940684) (lf 10805780625) (lf 10805780625)) (node (lf 14161584277) (lf 118757188665364) (lf 14161584277) (lf 14161584277)) (lf 563017031416119388) (lf 6862972505321892069400))) (node (node (node (lf 4764803079) (lf 8855274910680699322396) (lf 4764803079) (lf 4764803079)) (node (lf 7986405415) (lf 122608700588100) (lf 7986405415) (lf 7986405415)) (node (lf 7047258181) (lf 1062957271447568452) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 1140949000) (lf 1135039055815114796) (lf 1140949000) (lf 1140949000)) (node (lf 47834058006599) (lf 111055640772616) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 927848736091652124)) (node (node (lf 972865490711134356) (lf 9298140907827865796680) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 130305886871693) (lf 7453367388276404027404) (lf 130305886871693) (lf 130305886871693)) (lf 16980549813) (lf 9297843639466133225488)) (node (node (lf 90067113590792198824411146) (lf 860280997248581652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 531472590289027094) (lf 909834881834975270) (lf 531472590289027094) (lf 531472590289027094)) (lf 2105535) (lf 9297969744653746339864))) (node (node (node (lf 5033517067) (lf 9298086840443081441308) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 1062960575552520266) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 111057654480970) (lf 16577781959) (lf 16577781959)) (lf 3178857)) (node (node (lf 14161207443) (lf 9298239972726016966702) (lf 14161207443) (lf 14161207443)) (node (lf 57729259987013) (lf 118760409694216) (lf 57729259987013) (lf 57729259987013)) (lf 1974385) (lf 878300895061114926)) (node (node (lf 1286173) (lf 9150666042126304673878) (lf 1286173) (lf 1286173)) (node (lf 16174932173) (lf 945832894541742092) (lf 16174932173) (lf 16174932173)) (lf 2039929) (lf 9150404794865009737744)) (node (node (lf 7315234829) (lf 1098983322371915796) (lf 7315234829) (lf 7315234829)) (node (lf 136903762043033) (lf 7305793452179133595690) (lf 136903762043033) (lf 136903762043033)) (lf 3187075) (lf 8043699234030272217112)))) (node (node (node (node (lf 155659) (lf 927827290380140572) (lf 155659) (lf 155659)) (node (lf 102816619602099) (lf 1004411579963850794) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 945853785262669874) (lf 68725718605853) (lf 68725718605853)) (lf 3195157)) (node (node (lf 86321394720907) (lf 1116991671687872556) (lf 86321394720907) (lf 86321394720907)) (node (lf 1024053) (lf 14966128732) (lf 1024053) (lf 1024053)) (lf 16040943819) (lf 878287698908119056)) (node (node (lf 99516071190661) (lf 9150666023434607001652) (lf 99516071190661) (lf 99516071190661)) (node (lf 129207314784459) (lf 134148204068872) (lf 129207314784459) (lf 129207314784459)) (lf 16443662547) (lf 878304194132918326)) (node (node (lf 1564833) (lf 14966030344) (lf 1564833) (lf 1564833)) (node (lf 12470404365078690807826) (lf 9002812830075578630164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16980598971) (lf 819738698689380376))) (node (node (node (lf 1409359877) (lf 8855247889082935050268) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 122610043469874) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 909834883042984004) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 9731956875) (lf 1117002666804314156) (lf 9731956875) (lf 9731956875)) (node (lf 1663171) (lf 945832893064773640) (lf 1663171) (lf 1663171)) (lf 110016824881924623630434348) (lf 900827138058944536)) (node (node (lf 12282159251) (lf 9298239977124063477814) (lf 12282159251) (lf 12282159251)) (node (lf 51132458639373) (lf 118756651352076) (lf 51132458639373) (lf 51132458639373)) (lf 136905641320629) (lf 1135019264605519907)) (node (node (lf 417827) (lf 1004418175020449804) (lf 417827) (lf 417827)) (node (lf 16443449493) (lf 81370840530964) (lf 16443449493) (lf 16443449493)) (lf 1153060609606975724) (lf 8855220865286147522584))) (node (node (node (lf 108861718642823) (lf 8043681221830785957916) (lf 108861718642823) (lf 108861718642823)) (node (lf 135252682399894) (lf 1062972120760156228) (lf 135252682399894) (lf 135252682399894)) (node (lf 16443613413) (lf 972892981521170502) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 1187981) (lf 9297969756748374245422) (lf 1187981) (lf 1187981)) (node (lf 127007486189767) (lf 134148203528200) (lf 127007486189767) (lf 127007486189767)) (lf 7584210991) (lf 1135014318951071772)) (node (node (lf 118757994471572) (lf 8043744298613848326220) (lf 118757994471572) (lf 118757994471572)) (node (lf 130305886822541) (lf 8707745985290935238668) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447) (lf 9150287701274697891856)) (node (node (lf 102816082649227) (lf 1004410478975811604) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441649815) (lf 1062957271447273510) (lf 119311441649815) (lf 119311441649815)) (lf 2056383) (lf 7600878297068635340824))) (node (node (node (lf 13624254603) (lf 9150566931048665137180) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109995) (lf 122610043732050) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642313) (lf 118761349513298) (lf 66528037642313) (lf 66528037642313)) (lf 3309929)) (node (node (lf 1220629) (lf 9150404814656219037748) (lf 1220629) (lf 1220629)) (node (lf 57179504164932) (lf 909835981346619400) (lf 57179504164932) (lf 57179504164932)) (lf 7584202856) (lf 927848737299611694)) (node (node (lf 6241361933) (lf 105012755791880) (lf 6241361933) (lf 6241361933)) (node (lf 16174932113) (lf 1062968268711362572) (lf 16174932113) (lf 16174932113)) (lf 66528373276776) (lf 9150485859658302554128)) (node (node (lf 60476293955598) (lf 105015306240038) (lf 60476293955598) (lf 60476293955598)) (node (lf 1117012018962432152) (lf 8707746001783609655338) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3285391) (lf 9150512885654113337368)))) (node (node (node (node (lf 1138821) (lf 1116978477548273692) (lf 1138821) (lf 1138821)) (node (lf 133603213615283) (lf 122610043404330) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 1062968271261499442) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 112710479126669) (lf 918834384642424876) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557138461) (lf 129757338239080) (lf 3557138461) (lf 3557138461)) (lf 15772246187) (lf 878301992559493136)) (node (node (lf 10537312389) (lf 9150422830154240180278) (lf 10537312389) (lf 10537312389)) (node (lf 8043708269824413548682) (lf 7231790286609372577804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16309182643) (lf 1080971125167358006)) (node (node (lf 1564827) (lf 134153237331976) (lf 1564827) (lf 1564827)) (node (lf 16309215443) (lf 882786897804951572) (lf 16309215443) (lf 16309215443)) (lf 16846250171) (lf 927825091356885016))) (node (node (node (lf 4630683653) (lf 7379517370382741323804) (lf 4630683653) (lf 4630683653)) (node (lf 7852171285) (lf 1062954527366152242) (lf 7852171285) (lf 7852171285)) (node (lf 1892547) (lf 8707809066472044118084) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 13892706443) (lf 1135019264605519916) (lf 13892706443) (lf 13892706443)) (node (lf 97926681079912863791333380) (lf 1062926485121237000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127639757) (lf 85764860043292)) (node (node (lf 14429905047) (lf 9298086856935755857978) (lf 14429905047) (lf 14429905047)) (node (lf 486431095920295948) (lf 7231889365801174908940) (lf 486431095920295948) (lf 486431095920295948)) (lf 139104933028069) (lf 1117012562409111587)) (node (node (lf 30239724199943) (lf 122604942491660) (lf 30239724199943) (lf 30239724199943)) (node (lf 134154915823764) (lf 1098959680724336660) (lf 134154915823764) (lf 134154915823764)) (lf 140754468897004) (lf 6862999526919656341528))) (node (node (node (lf 40133852274697) (lf 7600977378459460927516) (lf 40133852274697) (lf 40133852274697)) (node (lf 450585) (lf 122610043633734) (lf 450585) (lf 450585)) (node (lf 2007269) (lf 108858631225414) (lf 2007269) (lf 2007269)) (lf 3227987)) (node (node (lf 5570207763) (lf 9150404811357684154414) (lf 5570207763) (lf 5570207763)) (node (lf 127008023109831) (lf 93465468026888) (lf 127008023109831) (lf 127008023109831)) (lf 16175194343) (lf 107214597963820)) (node (node (lf 10537361547) (lf 9298239989218691383372) (lf 10537361547) (lf 10537361547)) (node (lf 43435675926542) (lf 891789699013197836) (lf 43435675926542) (lf 43435675926542)) (lf 16712130775) (lf 1116971880478507024)) (node (node (lf 102266259726474) (lf 1004418175557320724) (lf 102266259726474) (lf 102266259726474)) (node (lf 8191327264458147414166) (lf 129756868476966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1958111) (lf 9297978751853001097240))) (node (node (node (lf 13624500363) (lf 9298275991627431346204) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998013082) (lf 1062964973599031378) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925227) (lf 9003074072938827055186) (lf 1925227) (lf 1925227)) (lf 3260781)) (node (node (lf 10182836929063844724740) (lf 8855337974269622157364) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14564270279) (lf 1062958370958917640) (lf 14564270279) (lf 14564270279)) (lf 1974511) (lf 878304193998700596)) (node (node (lf 720662262378037388) (lf 12818104328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16174882961) (lf 1098955282677727244) (lf 16174882961) (lf 16174882961)) (lf 140754200477940) (lf 6420169582758764707864)) (node (node (lf 1433745) (lf 122608834625574) (lf 1433745) (lf 1433745)) (node (lf 414381199000682522) (lf 118758665060394) (lf 414381199000682522) (lf 414381199000682522)) (lf 3350935) (lf 9298122867041077215256)))) (node (node (node (node (lf 1204359) (lf 7600842270470639566876) (lf 1204359) (lf 1204359)) (node (lf 1089971177462849682) (lf 1062954526829281322) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 876645) (lf 1098976173398753330) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 918820095555379338) (lf 1135007169977434156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564855) (lf 1099008066416705644) (lf 1564855) (lf 1564855)) (lf 62129722662989) (lf 963877532305375248)) (node (node (lf 5838675991) (lf 9298059833138968330294) (lf 5838675991) (lf 5838675991)) (node (lf 1679437) (lf 666609716838957068) (lf 1679437) (lf 1679437)) (lf 13724936103172250681444) (lf 963877535123947578)) (node (node (lf 1826967) (lf 105012756004876) (lf 1826967) (lf 1826967)) (node (lf 14564352197) (lf 8707754996888236507156) (lf 14564352197) (lf 14564352197)) (lf 68727329366109) (lf 1116976278525018136))) (node (node (node (lf 1220741) (lf 9297978754052024352796) (lf 1220741) (lf 1220741)) (node (lf 16443154581) (lf 1004413780731969604) (lf 16443154581) (lf 16443154581)) (node (lf 1089999768121016514) (lf 1098997069488488516) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293509)) (node (node (lf 1187857) (lf 1117010363385823276) (lf 1187857) (lf 1187857)) (node (lf 15369576645) (lf 81370034634760) (lf 15369576645) (lf 15369576645)) (lf 1135039063399416036) (lf 878300893853155356)) (node (node (lf 13745371906056) (lf 9150503904843137646664) (lf 13745371906056) (lf 13745371906056)) (node (lf 15906480331) (lf 801717706465624076) (lf 15906480331) (lf 15906480331)) (lf 136905641205941) (lf 684626311150501904)) (node (node (lf 10847144907794593103878) (lf 1098983321835044876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 93465468026918) (lf 1761367) (lf 1761367)) (lf 2105595) (lf 7896017195049270280216))) (node (node (node (lf 1138699) (lf 9150503880653881835548) (lf 1138699) (lf 1138699)) (node (lf 991285) (lf 118760813355082) (lf 991285) (lf 991285)) (node (lf 7047274567) (lf 1098987168515031110) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 10403094675) (lf 9298059828740921819182) (lf 10403094675) (lf 10403094675)) (node (lf 8486430125394151096454) (lf 97863514603528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911055) (lf 117660831105068)) (node (node (lf 14698111123) (lf 9150666037728258162766) (lf 14698111123) (lf 14698111123)) (node (lf 16040714443) (lf 909804096717406220) (lf 16040714443) (lf 16040714443)) (lf 16577781975) (lf 7527082309176361648144)) (node (node (lf 1053944579064422538) (lf 105013293416468) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564384969) (lf 1099008059235991590) (lf 14564384969) (lf 14564384969)) (lf 17249050865) (lf 7600959361861928157208))) (node (node (node (lf 24740957921293) (lf 927837185984806956) (lf 24740957921293) (lf 24740957921293)) (node (lf 483357) (lf 14497079388) (lf 483357) (lf 483357)) (node (lf 7449960491) (lf 129756868477032) (lf 7449960491) (lf 7449960491)) (lf 3228021)) (node (node (lf 99516071190675) (lf 9150503893848021368884) (lf 99516071190675) (lf 99516071190675)) (node (lf 50033081294923) (lf 1098993765584617480) (lf 50033081294923) (lf 50033081294923)) (lf 1990771) (lf 963877534721294388)) (node (node (lf 86321998758028) (lf 122607492284424) (lf 86321998758028) (lf 86321998758028)) (node (lf 131955221430416) (lf 882786895388786708) (lf 131955221430416) (lf 131955221430416)) (lf 140754200461528) (lf 7526974227183351070744)) (node (node (lf 16107552912) (lf 14966030374) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331868874) (lf 972885283597484082) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293449) (lf 9298239960631389061144))))) (node (node (node (node (node (lf 286725) (lf 837755296490553372) (lf 286725) (lf 286725)) (node (lf 92487031319406406334308386) (lf 134155384815654) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241869901) (lf 7748542335944778924082) (lf 6241869901) (lf 6241869901)) (lf 3293453)) (node (node (lf 81000834017453136398098442) (lf 900818886352863276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8389091357) (lf 129757339123820) (lf 8389091357) (lf 8389091357)) (node (lf 16846266603) (lf 1099008059235991644) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 86321931657349) (lf 9298122882434240004148) (lf 86321931657349) (lf 86321931657349)) (node (lf 99740291233316286277107722) (lf 129749620588552) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 4501537042520552914994) (lf 1116999922052169780)) (node (node (lf 1319067) (lf 122609640030216) (lf 1319067) (lf 1319067)) (node (lf 50033618214931) (lf 7231889370199221420052) (lf 50033618214931) (lf 50033618214931)) (lf 16980599027) (lf 9297861658262689251352))) (node (node (node (lf 873778601320824964) (lf 7379508363183486566428) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7852171315) (lf 1004413779524010034) (lf 7852171315) (lf 7852171315)) (node (lf 106994141370981130044981282) (lf 8707755023276515573828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326251)) (node (node (lf 3154255887) (lf 1116994970222805036) (lf 3154255887) (lf 3154255887)) (node (lf 680003) (lf 882782497342062600) (lf 680003) (lf 680003)) (lf 68726792233005) (lf 107212584615960)) (node (node (lf 10268893319) (lf 8855401025763917086774) (lf 10268893319) (lf 10268893319)) (node (lf 51132458688525) (lf 882782497342275596) (lf 51132458688525) (lf 51132458688525)) (lf 13724936103172250566708) (lf 1080973874818842696)) (node (node (lf 88521156264080) (lf 1004411577950584844) (lf 88521156264080) (lf 88521156264080)) (node (lf 16443400341) (lf 118757188763668) (lf 16443400341) (lf 16443400341)) (lf 139105067245805) (lf 7379481339386699038744))) (node (node (node (lf 4765048839) (lf 9150422815860589019164) (lf 4765048839) (lf 4765048839)) (node (lf 104465887019158) (lf 107764958167108) (lf 104465887019158) (lf 104465887019158)) (node (lf 7852630117) (lf 1098986069003403332) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 9731956877) (lf 1135043453861691436) (lf 9731956877) (lf 9731956877)) (node (lf 47834057990151) (lf 14495825928) (lf 47834057990151) (lf 47834057990151)) (lf 7584211051) (lf 981870486713819164)) (node (node (lf 972865490711134356) (lf 9150666034429723279432) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15906480325) (lf 972885281047347212) (lf 15906480325) (lf 15906480325)) (lf 9298276040563618513076) (lf 702640709660016656)) (node (node (lf 90068884478223274941366282) (lf 1004396185324437524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 118760409694246) (lf 119311441748167) (lf 119311441748167)) (lf 2056439) (lf 6863008534118911098904))) (node (node (node (lf 9597722763) (lf 8043744272225569259548) (lf 9597722763) (lf 9597722763)) (node (lf 3959840811) (lf 1062972121162809418) (lf 3959840811) (lf 3959840811)) (node (lf 135255904018630) (lf 1062960569982353482) (lf 135255904018630) (lf 135255904018630)) (lf 3211625)) (node (node (lf 12013756563) (lf 9298276001523035996206) (lf 12013756563) (lf 12013756563)) (node (lf 40136939708425) (lf 107758314094600) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946281) (lf 878301994572759086)) (node (node (lf 1946329101) (lf 9298239994716249522262) (lf 1946329101) (lf 1946329101)) (node (lf 13893214353) (lf 9002956940865608237068) (lf 13893214353) (lf 13893214353)) (lf 66528440393833) (lf 9297978747454954586128)) (node (node (lf 59376648142860) (lf 1099000914557960212) (lf 59376648142860) (lf 59376648142860)) (node (lf 16711885001) (lf 7453367404769078444074) (lf 16711885001) (lf 16711885001)) (lf 3195139) (lf 9150503878454858579992)))) (node (node (node (node (lf 286739) (lf 963856087935975452) (lf 286739) (lf 286739)) (node (lf 100617462112403) (lf 945860936517435434) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369933) (lf 8707809056576439468082) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 112709673787531) (lf 1135006070465789996) (lf 112709673787531) (lf 112709673787531)) (node (lf 368669) (lf 129757338239068) (lf 368669) (lf 368669)) (lf 16040943787) (lf 107212047745040)) (node (node (lf 10268876933) (lf 9298239976024551850036) (lf 10268876933) (lf 10268876933)) (node (lf 120410282221707) (lf 1099008059235991560) (lf 120410282221707) (lf 120410282221707)) (lf 16443662515) (lf 900827140072210486)) (node (node (lf 1826977) (lf 14966128648) (lf 1826977) (lf 1826977)) (node (lf 12470512451469747699730) (lf 7305793440084505690132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846315739) (lf 837753097467297816))) (node (node (node (lf 4630585349) (lf 9150395794262824747036) (lf 4630585349) (lf 4630585349)) (node (lf 434197) (lf 122607492628530) (lf 434197) (lf 434197)) (node (lf 1876163) (lf 909834883848290372) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 9731956871) (lf 1135017065582231596) (lf 9731956871) (lf 9731956871)) (node (lf 1728707) (lf 118756651139080) (lf 1728707) (lf 1728707)) (lf 110016824868412175078228012) (lf 1080971123154092056)) (node (node (lf 14429642899) (lf 9298276005921082507318) (lf 14429642899) (lf 14429642899)) (node (lf 59928551661581) (lf 76972793577484) (lf 59928551661581) (lf 59928551661581)) (lf 16980549875) (lf 1135019269370642508)) (node (node (lf 1482885) (lf 118760074739724) (lf 1482885) (lf 1482885)) (node (lf 16443285653) (lf 1062930883168403476) (lf 16443285653) (lf 16443285653)) (lf 140754468946164) (lf 9150368770466037219352))) (node (node (node (lf 40133852209159) (lf 8855337961075482624028) (lf 40133852209159) (lf 40133852209159)) (node (lf 450613) (lf 1098986074036666436) (lf 450613) (lf 450613)) (node (lf 15906676933) (lf 118760544108614) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 1319057) (lf 6863008546213539004462) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 882798990016725000) (lf 113812943986823) (lf 113812943986823)) (lf 7449960527) (lf 107214061027372)) (node (node (lf 6107144219) (lf 9150566957436944203852) (lf 6107144219) (lf 6107144219)) (node (lf 1062962225558880396) (lf 9002893890470824935436) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575) (lf 9297861653864642740240)) (node (node (lf 129205167055019) (lf 1004411578487455764) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 1098986069003108390) (lf 118211661586583) (lf 118211661586583)) (lf 2023663) (lf 8043600154838469885976))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 855786745484361882) (lf 122609640112210) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860044900) (lf 1098997070428012626) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342697)) (node (node (lf 29139004497941) (lf 9297978767246163886132) (lf 29139004497941) (lf 29139004497941)) (node (lf 40136872591368) (lf 945864778902454280) (lf 40136872591368) (lf 40136872591368)) (lf 7584186472) (lf 981891932828155950)) (node (node (lf 414347110381682700) (lf 122604941836296) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 16174915785) (lf 1098997065730392076) (lf 16174915785) (lf 16174915785)) (lf 136905775554777) (lf 9298059812248247402512)) (node (node (lf 11745452175) (lf 122607492284454) (lf 11745452175) (lf 11745452175)) (node (lf 1794139) (lf 9002893906963499352106) (lf 1794139) (lf 1794139)) (lf 3293443) (lf 9298086838244058185752)))) (node (node (node (node (lf 1204357) (lf 1134992876326191132) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 122606955757610) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 97863514947634) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 112710479093893) (lf 927841584031383596) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389042221) (lf 134153237332072) (lf 8389042221) (lf 8389042221)) (lf 9224444023324234301610) (lf 878304191582781456)) (node (node (lf 12147990677) (lf 9297996782744185028662) (lf 12147990677) (lf 12147990677)) (node (lf 8634004080183119200394) (lf 7305577262904345001996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9224480056519836713138) (lf 1135014320695902262)) (node (node (lf 1826971) (lf 134155384815624) (lf 1826971) (lf 1826971)) (node (lf 14430134419) (lf 8707745989688981749780) (lf 14430134419) (lf 14430134419)) (lf 16846119099) (lf 963853888912719896))) (node (node (node (lf 10000375941) (lf 7527091322972686172188) (lf 10000375941) (lf 10000375941)) (node (lf 12148170901) (lf 1062972119552196658) (lf 12148170901) (lf 12148170901)) (node (lf 1990891) (lf 118760409890884) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 11745222791) (lf 1080977167783411756) (lf 11745222791) (lf 11745222791)) (node (lf 11953940559313576148996) (lf 1098955282677071880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104396091621) (lf 85766403620892)) (node (node (lf 7896026202252887867526) (lf 9298140900131284402234) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 486439342458880012) (lf 972870987395973132) (lf 486439342458880012) (lf 486439342458880012)) (lf 16980582645) (lf 1135039060579942512)) (node (node (lf 56628003266567) (lf 105012756545548) (lf 56628003266567) (lf 56628003266567)) (node (lf 1098997070428668052) (lf 9003074038853966594068) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1007727) (lf 7379508360984463310872))) (node (node (node (lf 9739988966106397196292) (lf 7896125283639350624284) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 991287) (lf 122608834904134) (lf 991287) (lf 991287)) (node (lf 1876165) (lf 1062958370959097926) (lf 1876165) (lf 1876165)) (lf 3277139)) (node (node (lf 5570453523) (lf 9297978763947629002798) (lf 5570453523) (lf 5570453523)) (node (lf 118211393151111) (lf 1098971775351734280) (lf 118211393151111) (lf 118211393151111)) (lf 16175194319) (lf 107214866432044)) (node (node (lf 12550643867) (lf 9298276018015710412876) (lf 12550643867) (lf 12550643867)) (node (lf 60478441734158) (lf 8707754992490189996044) (lf 60478441734158) (lf 60478441734158)) (lf 16712130743) (lf 1134986279256424464)) (node (node (lf 128655344124075) (lf 118760074805268) (lf 128655344124075) (lf 128655344124075)) (node (lf 9076798002144061571222) (lf 134154915053606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1958079) (lf 9150422813661565763608))) (node (node (node (lf 7453250302387237781643) (lf 810743593928343596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 1062972121699680338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 14496366684) (lf 7315742795) (lf 7315742795)) (lf 3285391)) (node (node (lf 10182836931262867980292) (lf 9150485879449511854132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14564270277) (lf 1098987168514752520) (lf 14564270277) (lf 14564270277)) (lf 17248952557) (lf 900827139937992756)) (node (node (lf 720662262378037388) (lf 14965587976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 131955221430472) (lf 1062926485121990668) (lf 131955221430472) (lf 131955221430472)) (lf 1153058410315284696) (lf 6641530511643681980440)) (node (node (lf 1974447) (lf 122609103093798) (lf 1974447) (lf 1974447)) (node (lf 549489738181656602) (lf 118758665158698) (lf 549489738181656602) (lf 549489738181656602)) (lf 3178761) (lf 9150566928849641881624)))) (node (node (node (node (lf 1597575) (lf 8855220867485170778140) (lf 1597575) (lf 1597575)) (node (lf 1089973376486105234) (lf 1062972119015325738) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 942181) (lf 9003074055346641010738) (lf 942181) (lf 942181)) (lf 3326247)) (node (node (lf 918820095555379332) (lf 900822184887795756) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 666609712007053320) (lf 1564847) (lf 1564847)) (lf 62129722662957) (lf 981891930814890000)) (node (node (lf 3691175955) (lf 9150503894947532996662) (lf 3691175955) (lf 3691175955)) (node (lf 51132458688581) (lf 666609717644263436) (lf 51132458688581) (lf 51132458688581)) (lf 112434676557187077582389300) (lf 1080971125435793466)) (node (node (lf 8191210140627507527822) (lf 122604942049292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443449555) (lf 972888580119150612) (lf 16443449555) (lf 16443449555)) (lf 8389566573) (lf 1134990677302935576))) (node (node (node (lf 1613957) (lf 7379535384781250838556) (lf 1613957) (lf 1613957)) (node (lf 134152566751380) (lf 945863686705791044) (lf 134152566751380) (lf 134152566751380)) (node (lf 1876069) (lf 107759119597636) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 9346855575561) (lf 1135024762163740716) (lf 9346855575561) (lf 9346855575561)) (node (lf 13490495621) (lf 81370839941128) (lf 13490495621) (lf 13490495621)) (lf 1080994218402152652) (lf 878301993364799516)) (node (node (lf 119307280507029) (lf 9298077857433082495048) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758980237) (lf 8707664920497642422284) (lf 13758980237) (lf 13758980237)) (lf 16712114357) (lf 6641512492847125954576)) (node (node (lf 10847144912192639614982) (lf 1099000914021089292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 65426781003847) (lf 1098971775351734310) (lf 65426781003847) (lf 65426781003847)) (lf 2105591) (lf 8043591147639215128600))) (node (node (node (lf 2885787659) (lf 9298077833243826683932) (lf 2885787659) (lf 2885787659)) (node (lf 8120606745) (lf 122610043666506) (lf 8120606745) (lf 8120606745)) (node (lf 7047274535) (lf 118760812544074) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 12013707411) (lf 9150512897748741242926) (lf 12013707411) (lf 12013707411)) (node (lf 8486466154191170060422) (lf 1062947375842476040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 131954482479148)) (node (node (lf 12550627467) (lf 9298239990318203011150) (lf 12550627467) (lf 12550627467)) (node (lf 13893165199) (lf 909804097522712588) (lf 13893165199) (lf 13893165199)) (lf 16577781943) (lf 7600869285471334072336)) (node (node (lf 3020251149) (lf 122605479460884) (lf 3020251149) (lf 3020251149)) (node (lf 16711885015) (lf 7748434245155675324458) (lf 16711885015) (lf 16711885015)) (lf 17249018097) (lf 8855337958876459368472))) (node (node (node (lf 42333143965709) (lf 1116988373152940076) (lf 42333143965709) (lf 42333143965709)) (node (lf 1024059) (lf 14967046236) (lf 1024059) (lf 1024059)) (node (lf 8255266891) (lf 134154915053672) (lf 8255266891) (lf 8255266891)) (lf 3277173)) (node (node (lf 10268876947) (lf 9298077846437966217268) (lf 10268876947) (lf 10268876947)) (node (lf 43435877294091) (lf 14496366600) (lf 43435877294091) (lf 43435877294091)) (lf 7852679251) (lf 981891933230809140)) (node (node (lf 87971467526284) (lf 107764957872136) (lf 87971467526284) (lf 87971467526284)) (node (lf 131955221397648) (lf 118757188222996) (lf 131955221397648) (lf 131955221397648)) (lf 8389615707) (lf 7600761203478323494936)) (node (node (lf 1466419) (lf 12818645030) (lf 1466419) (lf 1466419)) (node (lf 999919527894007962) (lf 882803389674061874) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326217) (lf 9298275989428408090648))))))
set_option maxRecDepth 524288 in
private def p22885 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c327806b00da2f9c5c08bb9179217c2312c455088200bc00480030c4a193c18e89f1867e30cc23b83050c9217a430b8cbb179d193e014809b00d601b46218be717de2c746194625805200bc3128b810c9e05c40b98091179610641b1842f13e2067c1188c9903621eda5e5c42f13e627c40cf8231193206c43dd46258052110404d806b00da2e045e48be708aa18925e4cbc9064a2f125c0c44108be32ec30a85e50cca32a230fc02d0052187c5e582a908ae2e0430f8007179700bc0168b95005e00a4595cb2b036608f46234b2b88aa311a30fc02d00522cac15484570c3e2e066128b8105e200045cd461f9656001e1a480068beb17d430f40078052329a000c009000e000423081bd05921874321c65d0c852cae017802d00522e5459584c3836608dc01481b30446001c00280011802130c5e54b2b805a00bc5ca8b2b063a0024001842d067e327c23b83050c9217a430b8bcb000e00040dd824104863004652c0df046e0872595c02f0052026c035806d185e2f9c2238519187e2fac58ec3250be12c660e280a700a602a46528cb908ae0c74015802d00520024001862d03662c74659823d06762c645958b1099670c74004800306762ccc5b18b2b997611dc18286170d12192258ec441063a00ac016800900062cac19d8b19163a11dc182859d0ad633046594b2b844608dc6578441063a00240018b25067615ac2cf8501165632b628f8477195933063438646995f117c65d86150bca19946574cb980a6014464ec02f005632743164ca580a2329466082a90052115c160802b005a32e4653c45703660ebc6534cc1805e00ac0168029162a2d3c65fc23d197b11540d94ca580a6014465246418bca190265dc0070002117c0de4ca58a3200a43168ca50552115c0d982c11976329e08b8ca6997700ac0168cb985ee2c6a65ac6870cc9329e24c81110ee61df425284a70f061e1c2ee85b4994b00bc0158c9d994e2c9a316cc9d0c592fb63438620838b2fb40e28165014e014c05480bd194a32d43274cb7800e000c23c81c6996b05940148349013d193e017802d0052027c04c806b00da2df418e80290c9e06cc11e8bb9178a2f3c1a58483088617c45e6464f88a22f345f38cb48c4b2ee42f8c009000e000c0f081c70c4218942f285f10ce2193c25783050b3e30ca65ac455196a2f3a5f3c47908ee2f9a65ac43f063a00240018bc50ad60c145e486470b3a1794659c6650cf232ca32bc5ed0cad32960e28bed196a00a422b81b3044600ac0168b11047a08dc5998b25088614042b58523000e001465246678bd2199a65ac02f00562c9a659c47308461472652c6790bca18a413e820a97db071405e862d02ca00a404f8349005e2f2a316c02b165d18ae2f6862c838b029c0298051015202f40e28165194a117c0008007037a185c2f48649005e18ac014809f013201ac0368349063a00240018be706960c1423b8bec8c57117c0048001000e06f430e85f10c860b2430b85e90c9218ac30a85e50cca00a465384570366115c154802b005a00a4004800319662c5c17882c1063a0cec1a38b19164211dc1824cb38446117c11b823d195e2d040038005048609f41024caf888632a62b58472994f0004003845f037a18542f28665005e00ac0168029162a32bc0d98223195208f46538ca2995f10fc22a8473194f15ac5a74ca5805e00a464e809f013201ac1a48bea993b00ac017802d0052001c0028001195e32741118b1f047a2de4261c2430a0206ec10486170d1218aa0e2c0a700a6001c00180010986071422f81bd0c2a185c2f285e90cca188c65381c6838b07142618165014e02a405e8ca499532c5411b8b3a994b00bc015802d005232bc04f809900da32a42418ca49953001c00181c70c4a17c43278ca896bf1a2430b41c58986029c003800300022d7c0de86170bd2188c13381c49963115c2288c4496bf001c00180010842071c5af8622984b0d2416044c3814e014c00380010986117c0de86150c2e17942f486650c463094653c41d08f211f42758470984b029c00380030506072a261c4c3014e001c0008c25037a185c2f4862302ca029c05e802f005600b4014800700060a0c0e58483195e027c6538098995f32bc64e4c258986059405380a9017a001c001842108b2118414181cb0c4a17c4327802f005600b40148c25195232be59e8237163d32a60148009000632a404f4cad8d020c14649c5f10c9d309664e81b3013e0264216842f08ae006c0108a47184a2e546008119192608742b0812b049932ae30b86890c45130e14a80a7000e000426181bd0c2e17a4133862b0c46001c0028003041610940e544c3814e059405480bd000e0004261864916bf17a430b82430375130e230845f084200bc01580290012000c2618b5f19530c7404c8305194f01b4652c349185d328e00380010486098c31881ba99431a1c30a4b5f805e00ac01480090006130c18e830516960cec5af46318c2a1a1c3184c9f88ae30ba261c09f09862d2c15482c116aa0bd45b54c9d8366130e22b8b4a825f04bc09980268983130c21584c0993704c409680269933049c0928026992f162c0ac8400992b029c06147d384ba093c12d87d299270b7c1b182e09923037c647c50f043932360c4819102f5322e221856b0a392bc617282eb15e11ac612d825d0d61) (q (ReplayFast.packedGroup 6 0xe2a1c6c2a70719004631980108c1318cc30445ff8c6617fa2f7c65d0bdd181e32e86068cb3197432c46618cee19fa325c6850c95197e343865e8bc71a1c2f146538d0e194a213c661084d197e32f84268be7198c21340118be600422f7c5ef002117ae2f580108bcf179c00845e38bc6004267cc35b06350c0e1528302860f0a941834301854a0c021c8c2a7072133ce20a8cf899a30a6c67944ad882a12b2663c29b19a1120e04a8cc680cb120c0324b9f855a2e7a5dcc2ad17712f2e28a8bca97030ab45c04615854218525c8c2ad172112c615484b081b700ec06d40538536014a0f9c29f03e50d8620c836085830aa416043fd882a0ff218dc2ad06350c56156831486270ab41894249853a0922126c29d049909de14d827684e30a6c138426f853609ba1cdc2af07350b7e15582de87b7105c1ed43d9882e0f621ebc41707ad091e14e824684970a7412542e185560b8216ec2ab05b90b6615582d885b70aac16d4317855a0c5a18cc2ad06310f4e20b83d287ab105c1ea4405882a1012200c41508010ffe20a83fe880710542014623853a188a685c035056d342606a8ce88c5318a434386790a45341e1f481489a0b148c15b8d038c7a1a02680c1ef19ff01bc0ec4cfd8c221a0267dc4b3096e10f267cc161095933de05b80b3004d0ade15082b699eb06940a14cf38b1a09c25c4c07d171205ba678c4d509a610f2677c29d0252091a55ecabd02d605b454f4abd957a059c5584ced86420cbc5b14ceb8b7e171c2d54ce9854200d407a8c9d056d339e15782a9076d3396670884704f62052671c7d704f61e72670c28f19bf09f44534cdd806e10fa139c29b04e5336e0c381910285189e319862699b3063c0ce814299af334c0d0819102f133561108027039a057c13a4209835a0822669c1a1028533462c68272999f11740228473199b016c665c66d0bfb19742fe4cc9814e07b2663c1a3198509d614d8274998b0a6c2c682749987055c0bd4cbb892a01d40ed4cb588aa08e40d947d38fa632d265cc44508e532de26f84db087932d60d5805f039131466288c3905d230822f2c1e30bc9314617582e718a12d7609d8b1a91db23b45ae8b4906422dca5aec8ed16ba0c7c5a64b6185d6111415b4b5d864a23b65b08b5d06562d123e9cbed0c011ece3e987b304aa098447647b38fa61f0c12b87b2996700f408c4cb18b8e16f42bd4c41864e0c8c6204caf80660ae2656c29b0a16143c1384065835601940e442b988920ae22f2c32f089211e415081ab00be00cc2f2463d8cba18f2654c1870322052a653c4550a8d184632e8610994700e40d94c9f85420cb40b486150d12327631f86138c66184a612c32b065a2ad25f3c4cd014e07aa5e7c2ab0832105c170414d8d0e18a20a4c149031205325e5c0eb07352f262fc8636978b00bc15a4bc18556012405d82e0977301b418a4b9f82b2055418a4589882e04bc0138153033d161e095814a813f16242c3843c813b027400a809e972301b418b4b89830203025c3c58b0b612e06036831896fb00dc003802696570a6c2ca84d30bb12c7620a829b0b2e176258cc3e70ae505fe28a80eb043905f60be818702fd1dfe213877f095d1a2611680d301ed17e634485f8962f033404d457d8b1a17622bcc57d0b7e15e24f8c59d066212ba159c2a105651dfe33886870cbd1dd615082b8883b167c20e4673856a12bc327c6390c8f1a14339462d88560762310c59f0a4917b62f6867f0a4917960e486210bca18d415c46238ac204d4125461f8c8e1a1c31a461782d2022230ac44b006a0ae2307c5130b2e087a2f4c0d501ed130e33b860e896300ec16044ad8b16100221fc06b0131037615680dc883b12c420e84ac838b11dc19284ae81bb125403a831681b70aa41a482f70581014e2ca8270800f037406d819e8003028405e80a900a2014c05381c5000e17a4016843f069200a404f809b00d600a422b81b300520aa408b82c105e2000427c84c10a8a185a000cb8300022e7221fc02f005a1854261843f06962e5a21fc02f005210fc0d98223047a08dc1a5861e887f00bc21f4615898600a4017809b00d600b431189cb172e114427c84bf090a1852311c029013601ac014843f0366088c11e82370c2e187e6248c03179a15ac651461789f2130425f8487090a16bc2e2861583e607f221fc43f08aa1144624856b179a117c65d84730be332d430a44c3805e32c4017802d00522e542618b2a8bd3327431685e9068e00a422b81b3005600b4590823d166232bc5bd45e9993a0aa4014845705820bc4015802d0bd22c5c0008b108bd300a464e8457036600bc015811702221dd43be877f09c210641b082fb0669001e0e280a700a6014405480bd0142001c58c45b5883213841b045b38b6616f42da400984763242003c02d0c3e002400383490052115c15482c1013601ac03685e905ee2dfa2f4c0010bd211dc31182f1171117a617b8b9e801300bc0168009000617c4327831d067e2e4423b83050c9217a430b8cbb16f9193e017802d0052026c035806d170e2e445f3862316f9189609481428c471104004800308be32ec30a86170bca17a433286230c9211c465b84a5060917c601780290c4a06cc1118237047a002400185f1063a27c418e84410012000c5c08bc10b3e15ac19f8501195a2f122f8c4410052) (ReplayFast.packedGroup 6 0x18fc31b85ff0cce016c12c8cb89b4710a421884be972312245c84da18b8a174c6cfc53f0ae93676022805a9b3710dc2a34d99808a04ec02d4d9785360a745278d8f1445021602f80849b2b0a6c14f81dd892a01d40ee4b818fce095448f4a0588620c5a4ffc22319451d0612b874093db2a242b58a8093d312245c049c1853e13e406681fc933b0a6c14e897581d6145411047d7869a0b023dac99d140227a43da829b0b8a0a742e989ff0fae270411e8237140a15d44f6856b19ca099c48a810904aa338a3ebc99d140227a43da819b0536063414e80ed0fae08e44f6826712ea050c09d87c70f1e095c1488ce30a721f623ebc0ed13fe267450089e903360a6c2e2818d0ba60a7c50285750ad625d40a1813b0f5e1e740e187d694030a6c14f8d82933b26743da829b031a065414e8a011b2a08f44e0817502ce2014403825704fe339429c88169b2b2674500829b0b8a06340ca829d0ba636544e0817502ce201412b857519c93656502899d14021ed42e285d313fe15d42b5829b19ca3654084879c940307940ef8a009b2b0a746c9c2551135280650089e91b230a6c14f8d3c9b1703d467e85228f6b362c4e08d9103360a6c0c68975028604ec3da827b0f15364614d829d046a08a450289ed1b1f143c10d4d8d88a2328a6c5cd87053a0a6c48489ed007a0a7c0d9842b08a2075c50089e9093228142e6829b0b8a16b4115859f04ce23ca6c4c05f0111361e01e8cbc9b0b209413f88309b0701ac0ea4d8185ca117465c4d7f8a0a035c1c74d7d91d209543db4d7b87d615da289c4cd09d51446289851088a7114c2584d798a5e150465b4d778a9615b26a8c0ab1aa135d60d1817a9ae7058c2cb84009ae3176c29b85769adf02b405780269adb0aec1dc4d6b8812253a6b4cc9b004e083c1254d67899613aa5bec06b16f92c6e0b5816d163535966b288c19182102c40b4d658812104c4084c67826a0f6a616c4090f0d03a64768685185a0cbc63340e581d203940cf4c6398c62db41918c3a9ac7129425088c69ac3103c208840710dd0f4e1c983d29abf045c0ba4d5d82f6330c0aa81da9aab055c0ba4d4f8536055c0cf4d4d82ae09d26a3c159061a100a6a1c7ff08121fda69fc2371a9134de0358d3189160762690c157198d1f0e18781630f8609d264bc0ff021e009a5e2c657072124461c983d6921b010c0df460f843e183c28a84009213037c10c4905826a0f62480c2af055a0ffa47ec15702f123de0c88127024a34646988bc4861f0c3c0b0840291e300dc04c48cb8cce18da446c29b1a9d20be23282de8f8707640ea84951a411c1e22881b2870b0e1438381f9111a0e14383828f105e0a44488827b11e2055c66281c106da2404465876189a202ac0f5458981261622383c70711fa24341c2888d094a34dc275415382a605540134707870a34fc0d180951a8d1c0e1618360870b1d841c2888d0e0623f40408d411a851c160ab8cc48e070e146a18761070a0d94480888d015235340ef80c0870b1d8469f890d111a355438388fd06fa0e04252841909c202ec47b8385081e101c488890902b2325c2c583830726100c482806d013600dc0bc81a10f8604741e085b909d50e161718351094a0204382870318820cdc19c80c109d613bc17d802f088a060c05185b9098e13241b082c3059624141e282b70c6a330432f8385061123de6aa80bb09c2106447e888d121a34fc47b840f080e05f4488890902b2325c2c583a50742100c6abc35b05f123de252876101020cdc06084eb05f6060c2dc836105860b2c1e189048e0f355444687611a7e0a444888d5700f21c1c0d087c31a5e23dc1b18901192302a40604707869616cc69f8091012e01e414f87610e0e030405080a904f62404478841902ae331c0bc819f193632426abcd55111a0a444888d3f1aba061c383827b11e233140e78d569abb34fc6a3cd471119356e0a9810302f1356630f82b69aaf16340ab8cc7191a330c0d087b3049a085c2df855f0b6212ec21e4d55911a24343b088cb1a9713340538be71a9603026a9c5bf0b8e16c22acc5590bb1354626883569a9f164413985118a2217626a6c4d103d5352e0f184ea9a9300f40d94d47998609ec4784d458b2a09d26a1c1f71195350605380c09a7f20bc147888c9a7b122c0eb4d3b8b1615fa69cc10701f6009a69bc4cd03ea232a301c6670c0534d605d81f29a67042c0a44d1b82b2346a698c097022a05da697c055018934b664d824c9a5702ac1ac44058b2e1012694c2c50247153c09183c29a4f04a41254d258996343a691c42d043934860b184029a3f04a41264d1d86160ffa13bc1d904ed15fe0ac840287f315fc1fc4d1b8616100a68cc1a1021605da68bc30b1a2b058c2cb84029a2712ec2a085aa9a23178c30580f49a1f02a41ab4d0d899613b2667c58b080532be2f1863483db13440f64c9f8c7a17ca620c08101892f16048802696c302a406149f181d6145410f4673854219ca344c2e9199d1a1e22389f08d0b0ca4620467f865e32ba33bc02f16c10ae615082b88cc70a845e2465d806a327a319c0350d1108160d68204839306ac0e441cb8356072a0e3c1ab038d0c261528308837f06a40df41bd835206f20ddc1a903750c161528304841706b41054207835a081a15ac2a105690e3e153838e85930a8c164438b854e))) (q (ReplayFast.packedGroup 6 0x19764ef865d1492113c4ff465d82d20d0453183270cba1854519863f1a26184c5398a1b81aa03c24ffc9df0682298c28d819d031e00fc0d982231b2e051c1ce8a72877f115c01f81b28683105c20a84191bde286c1df8a730c0a0d044ef83a501c20e9c524839b151a2a6421b844b063601b44dc80330fe218e432389e9067a2a524f4c1e31b75181620b841508320c541898021086e0e6a1a0c9e91372105c20a82ad077e29cc5e58a330832181454a848906820c6c5248a8d004219741cd850d1531181618e89e9137200c46f78a1b00be105c20a82ad077e29cc5e58a3301a6078c54681690112181426180f093d3105c20a82ad077e29cc5e58a3301a610644f48bb900da2a5418e8343063629242158449006a1dd431f861313fe03d21dfc41508320efc4dc8df3867e2ee21dfcdef0a360efc4ef8de9152a2a346f985cb032e1054088810b04ea168c0b6893704f220c26f9c3bf13be37a42e585c30fe537c62d1816d102d37be20a84191bdb01d424a831a9bd7143c10f43bf877e2a546f4c33d1ba50efe07683bf1bd2377c52483a91532126403c85cb0b86063c0cb8a8d02ee16ac198859d0676217a6efc03101aa0a9c6ef867e9bd303b428d819d031e05121dfc16915190d4e1df83530b75379e00d80989a8711546514d13882e10546ec4867882e105420c82d905b610c400d831a8fe737842d547f1865a1dd228dc5cb0b861fc42d785c30ba21fc42ba8a99151a10543f98d4310ce102428d87be90cf06742e887c504a609343ea47f3951a105443387808fe32a3420a87f10fe6344c6c3c5450f031e0420584130ff1344e3f887f310cf063c0cb811702f11fce54685cb0b86063c0cb84150f7e1024203840b0f8a1ee43bb8d1315060eb46f347f1951a1fc43f9822308aa37a41118d868fe7088c20a878108aa328c4dc81691a92277a3f8ca8d0fe2088c0ce85d108aa328c4dc8d8713be05a429b878504a609343bc47f18446172c2e1818f032e05ec6c685b08f7b105c20a88670fe22a3420487f51bca14dc2a287bd0fe537a60c781971bcf328c0bb4de58b96170c2d747bd84ba1ef2433c86719b1378e6ec83b890d70de425c837e90cf2a340ce818f02160444433886b15320eb40a5486b8b96170c28c8de290cf219c20b841510d5378e6ea85aa9bc300f465f496382123522435c963081621aa433c417082a102420988669bbf32740784ddd882a10645dc8dd313720cbc54a4dcf952a0cc45464dcd81c20e6a4d6c9b91b9a11146e7899b006a0adc31f8613134226d40b5822f01ed268620b841501a2035406989ad134214541cd4ddb81be32ca6e7cdd51372172c2e1818f032e17446e78035133608f411b89bf0aea09cc2b58d5f19c9373e11189b91b9a111415b863f0c6e184c3338dcf0ad626fc11e82391336268406980f702d626d26ecc2af1795375e31f85ff0c6a190454b8045192201626eac4511a91374e20a84191ba312241894dcf888a267c22f84731b9b0bac4b74dc38b2e058c13a4c2d8892370a3c0cc2d0f01372e2ef857a8afb17742be4dc989f213026dcc061064e36e26cbc06101aa05a419383f101ee182c6608653060e33f621283908cb303dc26186048c5f19643174ce18b160ff2633c48b097d2d7e24483169537117c02181bc860b018423b8304952f11741748045059129e61748c5294eb117c4864a7188ba0ba423945e796be179a182c3290609283e2e385bf0a8616b24f2c56118cd274e215842906b60b7400d8316938b033404e49bd81ae14141c849b3864211dc25749ab801a082a49bc9370816212233ac6610ce9266614988a8932b0fc41c8467b8bc6182a310c5cd0b8a16ba0ffc29b053a07fc2f4c2190436005c21681b2893719e428f41ff83fe088c4de8a4b121237244ce87b50352126c4d18a3f14020a9c27f8621141219e423c865f08be291a24dc2230f6a06a4150849b13a6266427f8a010b3e271429284790cf2197c22f89dc8937171424c85cd0b5a088c14e85d3093629c42f48a010aea28640f0859f118e095c44e45e9806a188434086110bd205ac4d9449b8b8a12642e685ad04461ed40d485d308be15ac2ba849b09fe26ac500859f141e0784463449b8542148c33c86810cf6197c31e86670c2a126c23741ff8446292c4848dc903fe279453c8a97132a278609d8cfc937b292c4f089bd13822a6a525c29b053a365a4f0c9091b92267414d85c50ba614645258dcb13c229d401a80d509fe08cc2ba8ce11525372e48489c11b95242614d829d046e24226e5c18d032a05d428c829b0b8a174c4db85750ad6339267ec2eb19d133862b58ce10a4633f407b4a4b8a32066c14d85c5031a174c52584511a7e272c523857512fe050c2b5813b19c537266e484430896291a6e4c29b053a07fc2228a971b2f143c11c821a83ff07fc6cb8239149d371e00b80210135371600d809a9b871dd432784aa94f3034453c4057808604ec02b462189fe18823d1c25704c21e8a6e0c56b0a4536fe28783b893d30d144f44dbd819a36da6ddc4790d0d36e61f883069b6f0a7c0fe4db580b2332c2384db3873e15ea6d8cdb1005e00ac4d14db192fe00cc4b64daf84aa1d4a53cc0d505360a744ce82210a1e29e26d6c05f00c228246ca8a3a9b5700bc15b8bc900b136a631a82b69b4f04440a14da5805e) (q (ReplayFast.packedGroup 6 0xe840308421070e0bac33b86350c6e32846608667060e27e422f804314ea06f423984710a9a13344dc4421865a00cc6dc861f0ee90e1e1d08986817f212c0148655071600341d08421017e296c53d847b08fe261c1968033088a1dd431b866710ae0d5e2b385ba817f109442580290caa0e2c1968033001a11143ba86350c82194c32b898505d6160c1c8800b070e133c1ab80bf1b550e1e20a8419152e0e1c4a0458385d60cb401984450eea18dc3338635194210842c189f7008629d40de847308e2153426685ba870f0bd452942c7870e0b1c2f14657909600a432a838b065a00cc00684450eea18d432984770ce2195c54e88111471215e22288568caf00a4425865507160cb4019800d088a1dd431a86530ce211dc31b86670cae0bac2b5842108e5195e4be881113250e2e0068a3d14a215ac1c5400f87e20a946dc864d1926195c2f9800f0721116e22f89f2871729441d08a4113be0032090c3f109fe110c1528db90c9a324c32b85f307160e4422d845d02420f0a4efc44313fe28941f884ff054a277c1c58391001e04845198db9192617cc22d845d078528ce23b8811149927fe27f867113bf194c33c85a10a39195632a8a4293730fcc2dd46558052212c0068a8b0ad6195454549b3882e10546e64655806611143f8863b0cc219541d8498f81be087a32ac445082e1054070839b09fa10b432a852290af0bac239484b805229840068a911096215c522832308861dd431b86670ad6003452288610f7a110c239486185d6263242bc3ab14fd212e015898c9023114469f47bd88be27f2363c9fd00862632027c48b097900a60068de113b6274419380610052013c1d189cd088a00cc3f8863f0c1205b4044404f93b601e40c7819702ee27541f8841502da2042014cde113b6274402789e3054a00340148635089a077c4e386c7036600fc4b98677139900a622689db13a20c9c65081df138e1b1c0d98029007e25cc4e189cd05d6010c22f81bf088a36943ba46c7891611342e581970472151413984bd03ee075a338c3f11379013e193800d088219c44ea83a3139a00cc3ba86390c8e013a338c477001a36e4660867103ca11042d181c48477143c06f823b043d17ae2b28cb8809f168c0f289b2801b013c54183ad13be003409d898e8593105420c8df2828b011c23082c8809f0514524804f063a3774531831f1519051602781450bd626e20a2c14514c60c9c5464145863a374c6e7404f828a292402785eb95060d061a4841905ee03341bc404f828a29240278a6315062a344dc818f032e0eac4ef817702d2105c20c833b05ee215442b886710960b1452b404f9372263c015814514922a64006818f032e10541528061151a2a0c17b839d075629cc4ef817709fe0fc406a81690d8e21341c8804f0cae17aa0a2ca99068200d44ef8a83074229cc27f803313720014225800d0272170c20b85d1082a10642ba83ed05c62a3415986350c76194c330839107e2298c5dc8345028a2a5232dc1e31b1119561118d4886832a6422587750c76198431f8613082e10541a08a73055e2f2c5198501151a2a0c1d089df0c6708b428dc633082614921a0ca8d1532112c3ba84ff0c76198411885a10a490c0e2b283ec828b1674292825f0a3900361a08a63060611dc0a28a4906422a3428d8a7307e2192c32a8a9909fe0e440068005060e187c15c46558a3629cc546834114c60fc40a28a490606192c4de8a330cb6277c3de80088c970c8423b86550cae192c31d830700060ae23dec19d0ba2093232dc14514922a3428d8a730682298c1f88303064211dc01a80d5057218d431f8cc10ca6184c6dc839101ea26e427f82230cb5146e54683030682298c0a28a490642105c20a82af179628cc28d89df006a034c15c863f0c2603c407a8169044608b44dc865b9a862a6228dc417082a367428d41459b762a640a28a7309fe0d045318a830756196c54689df0c9a0fc406a8bc48cb705145398dbb15320d04531830308ee12642e585c3082a2a342d5832507e236e42ce89b9069225420a2c51b033a063c1d2839d02890c0e28d819d031e1ef418189ff14910c0e3de830313722a541a08a6315060e7c1d68a7313be2a3406a8035063e0fc46fb8775083e0e44430865a9bef1ef4541839f14e62a341d689df006a035431f861302d603c2430c61301ea088c6c647bd8f7a2a322f6c5ed0c751ef628d8a950f7a292422783031372218425883e915051ef618189b9152a0d04531851b05620c7c3de4df59052102c47d4861860626e454a851b063a0d343dec7bd022236323deca491532105c20a89df077200d430a82af179618fc519861301a608b407a430386061ef4539839f15051ef66dd87bd075a2a0a3deca8d0682298c1f883830a3601e40cb8d19149200cc03082a50f7a105c20a841913be0ecc0b480d507d21b1c43080f1109a182c16285e314ae010416d4dbb8a3606740c789ff87520ebc0a2430386062a3232ec3230ee90c0e54a8303006200cc4ef89ff14910c0e54c851b082e105432e89ff060629cc6cec0e102220e6c6cbc42d1a910c0e54c8a4908961fc431f85ff0c6a194c660834114c60c9c030851b0f7a0e0c27f83f106060e444de80d1146604441d883e9131e365c52b82c51b39365e0ce84170ba2106416c824d086608724ffc3ab1505) (ReplayFast.packedGroup 6 0x27f232bc383070e03b41dc465585ea0fb2327c22d13c118ce503861313e603b420b841507720abc5e5841b0c6627ba322c45b19d203c4111861f82d2328c4cf45eb92ee0bac0d685ea88b70354069845b13f214544f7445b882e105406880d5073627e220dc417082a13fc280841a835b06b4111845d08be116422d89ef13ea2f3c0098387045a32f4503445b835a088c22e845f08b2116c503850f033a17444fa824d179e007410e445b835a08cc1c344238bf218320d6c45f035a27ea20dc9f9179627ba0d6c45f035a344c4bb8387005a27e406a841a835b117c22e85e5035a187c4fa441b8276117c20d842313c203d422d861107521a046e08a068c3f117c20d8459082e106416c89ef12ee0b8c17980d3027633a422d45e581da0e1a2c1cca10bed159e03581d889571204255451d8bfe1912255c9ad134912061a5841909f20e2a213c44f00761f5a0fcc1f901350e2e066837c870f172c2e18387084e1fcc2138387071600f465f8481153a168c54844818b42167c547438b884e00f4014800d0b86174465f857507162a442b5819d0ba209344fe892f048628bc23fc0df046e348c69f438b8b86174401e8cbf0aea003423f8481095614742c18a7b0716159a2c1c3f1001a160c1648a688b0715ac2b3c231022e0e1228ec9b3022e365a255c41512d206742e8841504ae09344944481882a1204255828f10dd12ae205819d0ba221d412b824d107911fe0c78197082a26fc0bd856b12d2102c43a4427870e00a400685cb0b86105c20a8419133606b44f189db088211fc4f385ab0b3a12ac5dc89d1054a11dc192872d0e5e25441f889d51796272428084270cc2322a255c9db070e278c23f89e70b3a172c2e185ab0052266c00685d1083212ac205851d012a15d42b5896119221dc228ec9e7001a170c2e885750ad621d2255c9e7001a170c2e884150aea15ac4b44481882a230223fc38713c600a44cd803913b6172c2e1818f032e105465a89c904e605e42d885a3126e099c4e3806b03aa07d421f43878052063c0cb838713360d2c0bc89c4870f0e1c11e8d8d135a0ebc4d24387870e0d2c4d6834713490e1e2e185cb0b5e37221abc117013902fe0fd84c0805300a46f4838713b200a46f789c706ae00344ed833108f2078c0d6844108fe279c1d489cd006602fc2d1867288ff0cc423c81e3035612ac2ce89cd073a2754153847e870f0d5c1c3802888fb232c65c4387870e00342208def08fa120450b8a0b054228541d08a110cfe18ec31b86610cce159c27f851c8acf37bc0068583197236041718867141914762ce851c89030e1c006861f0ace13f44d984811516290c27e89b314da1414516823b04ca17922b3c61f070e0034521856708be27ea2b3c4410acd187e1c3800d0742120430f83ad14a1187e0068387074212042c184410ace13f41d68a7b0a0a179451c826501be08dc10f4583801a117c1d68a068acf0a8423c81ab0acd120623c81ab0882120415084ab0f7a29bc27f8567993e19fa240c47903c606ac2208a4108b6159c522447d870e00342208def09020e841d6847d1416290422d8a4514a206ac0f184790acf0a9c198859d08ff13fc3bf447d9bde160c23e856b144111f6197803303c611f42b3847e8b070b8c17282eb10ce260a2b3c47903c60cbc01984410ce60ad431f86090826362223fca9110c208f423f447d83c60cbc01983a1095629bc43084ff08f912066f78481142a290c53f84ab854227a4327867e890337bc0068a1514862a2c0f18033065e08f423f82e305ca219c52a447f88f21594220867308fa166c27e8ca688fb11e40d5844105420ad431a86390cbe191c23484aa870f0ebc1d58a8b075637bc50a85cb0b860ebc2d583ab074a37bc006838708ae35221c3c47903c606ac22080790b96063c0cb8223046e357c13a838708fa0a9c27f85230cf219f432f86470d0e1ef223ec41514de28a42cf8267126d0d5e00689e306ae1114221847d14990d5e006802913c6160c53b8def143e11fc2b3841508320d5c18984750856120452680331b520a9c0d5865f0a0a34fc51b448187562a1a1abc3570056264a1abc31d001a00a44f1847f06ae0ad4526847d08fe1204335866108ae160c53b803d09fe06cc1118dc08903159c239856b08fb0ebc54e435793c60d5c6f08a9c86af18dc33386350b0629dc1538def143e06ac23f856709fe197c23e848106ae11ca2c1c3a1150d159e22f8a02899f008408c447f85c6219c52c82e5150e0eac526420b81ae082a23dc2eb0cc510861758da4871715ac53d43898916076a090c5e30712197a05fc2eb12e500a60068029017e276c4e889e7088604844e680330fe218dc33381ad12e60bac2b58cb8835b117c4e1412193ce00344ec8443064e105c20a8419073a27541f884ff05ee04844e7845d001e11dc4f18347129a252c162893a8243105c20c82d905b610a422c80130582003c1a3847713c502fe014884b017e06b421083ab074a00342e185d10ae60c9c20a8a8b14da0fc44a7873507160482210c029017e00341d58386871711dc1a38a86870f15ac54541ad8756297a05fc84b005201e400685cb0b8619541d0838b05421114019832d017e0e1c52d8a6909fe1dd431a84210cbe06b451388110b560d3c533859d0e59108622f89f6870f0cb400684450542)))) (q (q (ReplayFast.packedGroup 6 0x3132274c4c509d1316e0fd84850ef706c425f44e984c21dec2744c598b9217042d7823914a931562e085cf18a314e42ba4c4f851e09f44524a5599a229546634c4d989a279c6724c4d90760a3c501879c8ef70a3c13e878e89d31dec274878298970aac15482f8907720ec12a878491db1ffc12a892e8607113418146858322066403b8c9881d323b4074868506620cb46184047808e06fa3a5c11702f91d0e13f82930e951cfe39f825b04ba1d0a39fc38504c21cfa4f1c10919a51d9610689e304e51d063b282610e811d963a182550ec9309e613828d05261d22613c74f05161d8a16bc2d700992f4e07083b0859f0b3c0264b5196a20ba45b5420b8a02082a5e7c2570ef12f2e057804c8fa3095c3e84927808a010c5e9454d8a9615344934bc98fae35a25e2c46305b11ac600d801319360132354c6b1070a0984354427984f20a2c14688488f6f098412e87b6973b11144944b1984ba246a586c4491251138e21a84e295ef310c64282e518b12bc662a82e7187d2b962878ca6953b01a4033819e93b7152c16289db0785123e24781d8953301c40cf4a95816e0132548c01303652a361f48a5a9507042466b4a7b8a8a16ba53bc2eb155d29ce2b58c7a91f7103c20488fa8beb17d43414a698946129447f4a63807210fa47bc21511ed296e088814890fb029c43e4a5984b60e1252bca57100609f44424a57851609e44034a5582be0762256c1910959138e21c84e294a70aec1dd4a51890a12f2524c157041a09ca51cc5450c2d28de2e485c10b5d28ce24284be89b3137426c4a278b82173c58c4a21842a09ca50fc8130526231250ac255113928466bc8616842308441244a0d8b82173c2968574940f09544494a0384c2364a4ffc2af0a2a10f24fdc5c10b9e0f9c2bd49f98d4e10f24fbc6e1087927d605582c506b127ce130825d0f15147628e805893df17042e7857493d7098412a892a93d3083466349e7841a331c4f1c191049527862a583c289d311b427449df900a0a4c44e49db83060d624cfcc51133d2756003813693a3096c12a888288b710bc22d49cf84c21e224e6c135049927265bb8ab505d22d5a4e3cb0b188a0b9c62d49c398d22ddc1918c44937f31f45b5832f187124f65ce82e917651f6e3ed8261127926e62ba83ec9233246412a87de9367328433849ad88be2a6c2f8c5f108e1267e57f8af115c9266e57b8b0d05ca2baa4cac04b079a0b7a4c9c0131bcd261612e824f113525de13088ac929f095c3c6494d8b82173c29e857492830b141e1493b81be087208cc0070231022e17482eb184d021e2b58c808007022c0018086925300bc02c89059792198a47bc15704e5232e31e847a91830a3413c88a890cf01ac04d4861916a09fc450467b8cf603da42bcc4918d60c8c5bd484b805e0bac0218a9b0b07160c02c4811888a27823f9c4431b811f0e2cb87c28fe3062447b465d806619722bec29b0af9071e0f181c68faf04c4126467f854219fa33bc2a10ced11ee222847a838f017c23c81c68f7b1584482473587261002397cc6118ee0fc4636440182b21002396cc4f189a0fc4625468780960b6a33ec191031205da339c049033d19c622f81bc8cb7144410f44d989b210f232bc4a309d5195605484cb06b1191603581da8c2f17042e485aa8a8f176c2b9451b8b1a08341398191048d14361f385038a7e15e222dcc9902850e462808208871b10243f44353882e1054286839a8607143c2a3422d870e27f4077830313e60b943058445056e18fc30486350ca608b44fc845b01da105420c83b90a360d4c4fb8def062a374c5dc89eb00ba280c4cf81e30662185a1a9c41508320fc418f838d0722252c28183528a3703bc18189f305ca182c22282b70c6a194c660822d13f2116c18e851b13ee0fc41c68391084a140c1a983008a3708b44fc830313e6182c07782e5088a0adc31a8cc10ca618fc30986090592116c20a8419133e05a407b82230a36113432289f709120c6c327c015036519161f88cfd1b71146e4cf831d14060d3c6f7865b13d50c0e11689f901da27ec0d6818f032e0ea450389fd088613fc1a082f7133e05dc0b4830306760d1c4fb8a03001f11dc007430393fa281c2e585c308320ddc27c8a030b560cc42ce885e845b27ec116839d13e508b618182e313f6111430582b70c76198431f8613082e10541578bcb13de0e7c4fe8a07045a140428d430393f603bc1ce89f3088a182c172839d13e6105c20a82af179627bc22d839f140e08b42808ce91a0a04e418146338446350a30fc021002e0262305c035070d106e15d809a85e700b46cc40ef81de110c50384450c6627ca077c977070e04ec07789fb073a27e41548645140e106c4bb8387005a00fc22b845b13ea27f4179861f10ce182c4fb8653132919160778633875227ea30fc45b01ea17ae11181b281df03bc4fc85eb073e27ea2f5c9f3054225dc33b863b0cc218fc1c3863313f903be4f98977070e116c07789ef0bd6193c50345eb88aa27cc15089770cee0e0c20b89f50c6e199c31f861305d60e1c01680ed076627f42f5864502721952077c41713ea27cc15089770cee18dc333863f0c260e1c22d802d0cae08e407780f1027227ec2f5865481df25dc1c389f305d60a8433b863f0c26187c22a802d01de19144fe461f88aa116c01680f70c3e) (q (ReplayFast.packedGroup 6 0x99c3da829b053a06e20a3c1b5150a364450982b10f6a0a6c2e2829d0ba607fc5158267028e37842bb824313da24520a3c1b5150a364450982b103fe28ac13387b503360a6c0c6829d13ae051c12187c7027626220dac1b7151206d45258a2a836b06d450987b505360a740f081c784ce06e61218890836b0a7c14d81dd14ba0c84224849905620a843da81a9053a28044d7803300c206e44eb80d3038e0d3c53e8169103620dc32e81b5195d071e14f829b03ba28040dc818d032a05da0dcca5d036e2a2453e83a714d60fc432541b788920a8414d829f036e284c0ee8a5d08ee0c8450089af006619fc03086350c7e18ec66086130cc20c1c18281c713ae08d432984770f6a06a40dc8a2b133a29ac27f80d5071e0a8c29189e101e906e60a681a90a02034c32f85e303720e420e3c7b5035224245158501038d06de0db832b14f906de0db8a2b0a0211245108775005e2622510c47908920a843da81a90c6a071e32f845f150106de23c844905620a843da81a9121226740ff89d714d600cc02f867f01aa13fc31a85e317da197c0db81c68ab3105c2ac4a178a220882504c4ff01aa362a4fec3d105c127d60d1817893ab27ac3fd49cb832209ca4dac2f506c1268e2c88a2092ff12642d6496b808624ce22282eb1b5507560ea806f15311f9e29c85788f731ee452c87e68f73097413087b881af035c6cb489b96ee15ac5bd48618ad62d623d2c9d5033d1c2e430829104f624ca369c449088a112c64445ef888a112c63f44a79ac6230c253896a8bcf155c125420f841e091a0a9c15302e9081601f8457058106f62f381bc840306d42f141c38f6a26d45118a4712fe117c0218243037e186c31582010386081410380d30a02272c6f08a4e8387070c4da8a230446089c6a18a4e8403070c5008a09136a099c51141c38f6a291c22f89b51446090c4bf8043037e18743d281a9053a268c6d88dad0e1608042f782a50da628ec0e18d95141108063da8a4708be26d4511824312fe010c0df861b0cc2171414e85d30402080c06989cb1bc2293c2ba856b0886226c142851e8e17268c6d68db10f6a291c22f89b51446090c4bf8043037e18740d4829b0b8a0a742e9870b0bde034c4e58de1149e15d42b58914845308a40b388248f4b1ed414e829f0f4a26d4511824304f621e24dac7b505360a744ba81ff1496242451f8dad149e272c15380d5006208cc4bf88cf8352010c09d8d108f4b1ed40cd829b031a0a7414f88cf0486095451187a51212050a4c6c89504ae22ca363c45f08e1151e26889f4859314e42a342b58566340c3f9420988be090c2398665194205340df800b0411017653f8a4500ba375c4c6405d94fe29141c38035001a111415b82b50c6a27f418e8a7f148a105420c82c900ba0c545308323064229ba15ac2b513190b2653f8a45070e00d451782a103521b1c2f142b594fe29140068445070e00d415a8635145e0a846ed8ddd14c237bc1648a17136a06ac02f85e29bbb376c53f8a45001a11141c38035056a18d46508a2f035a0a8407981a9037a178c49480a700c2030253fc5e50b86105c2e88a7f05ee0ea466c89b89bb7010c4fe4dd785d60032547c34908a529be4da8481151d28be06a80d3145e344c537452b8a7614ac21e4dc1853e137c2ec416182c237026e7c23904e5373613082570f9d37260b1859704e53696156844d1b4937060ae8026861b0c341fe440582c610122c7c58f0b2610f26ddc03901313696244843c89e713cc2ec4d9d83f602722b9c5df0aaa15ca20ec1e5083905461a2806d0135018e5f68063039205442f14d99889e0d1c1604d978a0a08226c9c477060d362622f80430c6a1084650890c97cb0a742ab85d8959f2f945f582e9159d35e65b88b5305d22ac26b4c5110435142e28585090bb1357e28080d7072218bc1c741138206045467b41018202044c67b4d4787d635c20f6c0ab03d915462a98551087934e62aa8d7099f7177c67d85510a5215d2695c55507be15ca691c5571a3d278608e89e09a0b176c2d5456d8ada16e42764cfd85b22f14679c4650bb132fe08380fb053e33dc0cf81551a71012602482da997b152c4a046d98db2009a65cc429086212f2442c88504fe223a653c4910625327e24384bc95b314dc2ba422d8a6e16ca07cc5450b6503ce116800c800b03e400280f280af00b402b44f189e22b62572c23915c9322e11b8dda8423156c10849cd89a234aa47bc59111ed15862b089cc98db164c6a342c785d2375a090c2a702410a8e15182c698bf04441dd4c37986e2da41918c5e914322844054c6b841a3342554caa905ca2aca62ec2eb05ce317256cc34715b12d7e6798b5e95b3113c51949bd89fe140456c464b8c9626f262dc4ff0a491f3612b87cc98b311042248c3898ab32640a547cb9876314c63e87cb1601313e627828f04fa227a627c80904f620fa5e7c11119b5280e0d78026929f280c4a7879c90772f3c41d48a184fa0a3c4504845989e204c13d8844979f09845e74c4d894a13aa5cec1c30ec128e623684ec89c7138c51c497792ee1e423e5c04517391a1612b82610f9513a61738b5489c7138c27480950e9513a60fd8485097e150c51b44e383f607d424284990b92170406780cd18b60d9c1b8833d09c6315462c81d7035e13a43428143047a16ba274c4e90b9e) (ReplayFast.packedGroup 6 0x4ac011843905560ab405380a90dca1bb42f3820d04ed02ae36080a107f20bf441981fb0d2202ac34d427783220d842e4827687f304ac361870885fb1b0409583f905fa1b0c38043f98256155c05082ab055a1a4434980ab0d361d3c3b242fd8d82060415782ad080a1b2c377840907f20bf437583670972195c36742fd85fa128437684eb098a02c2365c0ab099a1b2c37d83670cbe1be2365c12b0d87083439646c18dce1bcc05380ab0d2a1c4c35fc36d01620d9c38a84c509c61c4427584a10e2d1ae62ab824c8aef00bc2bb467f82ae10ec0128d210cfe0872354c5c70b5d161642b8ced18660ca45a744b989721cbc37645818b7616042c2877e8973132c26886f086e72b9c57982e516090aa60408d40825704ac21d842f087210d44fb812b0d720a241478385120a1b2a095c6a902560aa435c825d0dfa241435f86dc86ab1c3c02a869485530dcc17183550d721aa401182a900320ab436186d70d8226243668099069e12e41bf88cf0dc601f46a0825d0dc91b8e3648d4b0d751b3635c86a913120dcc36182a9055e042c36683b30a3235dc236827b04ba1bd437187008d831b0c1aa86a90046006404d828f0d821bde085817c8d831ae4354898904ba1af235fc545022209ec12b828f047e1b0410686be8daf0d5435c86a91312097434946c38d721aa44c4825d0da10dce35c8025003e008c00c83730db209ec38c828f04ae163436186f714921c3a1b9c9cb0d510d5635486b913122784484835504ba1bfa1aac25d0dae1b9446786fb13b60d5426582fd0e020dcc37c46d78dae151c37d836d14721c024f0c9cb13121bda4e5c3e905911bde12e86f693130aa4157854502220ee21aaccbd058a060c1aa40b185560ab405846a98d520984351843b085e10e421a828f13f11b1605480a70d8a233c35d46a98d721aa4482c2a9055e15144c448fd80fe08bc0b747398e32015434b46e38bba008c00c858d02ae16bc2d883ad097205f44fa809a8dc301544cd46d7899a1344380836d0df51b3608589048d73275c37086cd02220a4c148827f0d721b5c0d088fc8d9b1b8c36686e103421ce4088862504ae1c5a371c28f0dc504ae1f0812a924f0aac1578af307e22bba482c2a9055e0ee2398c2ab055e1c4c4f2873087ab0aac15783d48dc31b8435982610e711f2e26885ba8dc30a4421d842f087210d44fc82610dc102c605883608e6701fc6a0472f899a1cca095c2ab055e04aa314c44b0a0218a406b472d8aae0922394c15704dd1c9e008865106111c86631872118560ca45a34725986e1c946158327168d1c8619087208e4b0c7c1968b5a8e430cbc5ad42c985520aac4cf89d70592008c012801f0032312c36c845d04f61c6222ec20d0492091c2e389ca8843079459642c993ae312c38782c9085e2b1c1218adb1a7e08e467342c998961c3c16489d7189610bc21c82ab055a0abc49387210e4e13e425e89090e4a1cbc396847b08ba1082393c439063a13e43bd47218046009400f801918961b6415482ad0e521c9c390831d094a2c5c631472198960aac49382c905520ab439087cb120a0d3a4e9cd8908f51f2e15482ab161a1f2a482cc4b085e008c00c80bd12091ca60118025003e006462586d9059210bc0fd86990e521c8439589058132274c12a86ac8e570aa4156834e8e53008c00c82ad063a020404d890516d90b264eb8c4b004a007c217802300321b6416486ad0292258c39542c984aa098438782c90e511cae14786c28593008c012801f00321b6421784390552155c1648dcb0e5612f439384a31875275e2178019036524161908b5a8aef241402d44618b8e16f42bb404788c2011a4e9c963029126be6f0817c93571334626499d83b21c121eac69513ca1a72095c12b07a9262608b83b8922f0794648491587ce312a484c2ad055e3382467c4e105560ab405d8360912306440c4817890670aac15684d706c1206e1748c228e9f17241b045b5817616d233fc1a1021205e22f3c20d0bcd197e25084ea8cbb06846a746538772376411f464b865e0c8c53246018bb62b622e6c073063508d619d82348af7121424385d886b313441ac4535851e1d3a291c5bd0a2d11f62158d9a87cb0e5c1d943b78b9e17042bd438f8a5214d421e4087810e31f21a2c4650aaa0b82183cde10af10c161a28b908393099c4d581c8854704ac2aa83e507ad0826280822704110a86175847d08f508a6197822906622ffa13cc37903f60dda03ac075092a076211ac9d306b60b040098015140a0b72114c331063a3044100c2f7040906e63208a96836f09e46c24147836e051c1df81c2836f06dc51581b91212275a0dcc1b7145626740768a4b076906de3da81b70486174c2e2823d0aee2a242e6829b053a29f42d785a1125e245c130827d0faa2a0c41e41b78f6a06a42e6829b0b8a06340ca829d053e275c0698a7d02f205ac0db8a1303ba36445008a5d150a16c44d782a500c207942d18031036a20f441082010c0106de3da829b053a099c1218832836b01840b683270111051e3da82a1036a2a146c88a13028e00cc02f81b713ae06e411182291456034c4678988845306dc1588228837306dc15881b9145608a6525899d076d06e60da8a851b22284c13381b713ae051c03c829b031a06540ba8228836f051c0da8a851b22284c0ef89091456))) (q (ReplayFast.packedGroup 6 0x105401c81791b0e06ca320c0290b86105c2e88575076a35b41f646058486035a240c9731436261a1c6c3f110dd0dd622280350ee90c9e4be847b14490c4e4c5813b13b10b0600689d301e509de1da82f7077100a618982c10052174420a838d064e096c1ba8261090214fc13b438d862600a41c687b90b86174456c45cb94be0fc4536438d8b96170c53d40ef808603ba189c38d062512066b58956871b06740c7810b02850c4e1898029033a1744240838d10ba095c302438d8ba2351a160c2c1062700a420a840b051e22c2160c31300521054160838d02160c9c12d811706e90e361898de11bc90c9e1c687e4858300a442d84810582172c2e18d67093216c2189c18f032e0c4c0bb84ab0b9612042e185af005212042a28537064e21740ce85d104a618161268836895705ac1c34481805210541c5c38b10be102442c438b8816104c4a84375805210541a0c8fb11fd0c9e01484151be90c4e20c838a85ff10dc21684be858300a420a84191296102c42a402980520dd419382c109560b040148375064e0d0417f841906ee0bc424089a685ff0b040148375064e0bfc240896e85ff0b040148375064e00341a080f3070e00b40d482e9008a0a9420c837d017a01642fb8641152e0bfc2f1848113410b061608029882a10646e9802906250dd61ba8605147a299c196848113510dd61a0841906ee0bdc52f42c1868210641c582c08683105420c837506261b0427c82c114ce18141a08a5e8d8313e41928419082a0dd4189831f149a0b041a08a868a2f145c21e437589f20dd22eac0131b890dd62ea85cb0052125c16083750c0a299c18f8a4c8c0b0cac1928a3c86eb00ec21584b106ea219a160c2c113760c9c53342c186620c944d440298856105420c860517720c54360801505821b0c014833105ee26c2014c6c113760bdc01480ed07691b0e36083a9150e0cc44d846c18d82293419889a48d830cac19689ba8d7f14dc67545ed8b7a171c6bd44f389ee13ca29ec4b509761542296c53d0a5a10f20e4c501088e167c23c85250cf22fb40a681c88b2f08cc09d8a088573112c195859d0bda0ae2202c1630b2e370c139807502fe101235ec36503f919ce02586728d77068c04a815287f32924106867f07f11ace0d086b199b605d2357c3f70b0f04846d444ad8172009a1b6c393095a24420fcc06b1a6e07e4633434380da00ec1a1809b089e12241b684be88c70f842c3438f88c633ca00cc019071d14ae00c852a8b1f00642c74161803205820a9c01902a5044e00c81128b1300642c446ad803233ea2a8c0190aa1040600c81008d57006465f46a7803234b2351c01918a91a7e00c8a028d3b0064358469b80322f2226cc01909b11a6600c8a108d2f00646b746958032325a349c01916f91a4600c8cb68d1f00643f8468d803233c2345c01919a9027e00c809e8cff006464d465780323262097c019025d009e00c8026887b006421e462988da35da282c3a916fd12e61b884be887715541f18dca8873162c2d5443588ca27f2107c12d041d08d61788234885f006467b42cf81720b3a1fcc5c704950f5629b857886ab0aec1a742fd9aa60092164c2f7069d0abe0cc81f2855b045c52942ab819a0262151c243167d07b626d81f2825709cc13784930acd02862b785710bb101962a9846680470a3442f401f937a2b842828afc803300640f68291003e04ac03286b280330b2400c801f00461abc36f827b0e3e0a3c14486c90e02146c33f4023803e008c21c81f703b20284353827b0d560a3c38286a281430fac09540198032139405040b186c20dfa050c0a1017a0b8c1bf88cf03f90066050801f025610ec2178439086a006415782ab0d1e27e415181f50dba1b3c2a386db0162138c0d942ab84f60a2414782ad03ea04ac2ed80230872076417e87050b1a0aac35e84cd0a7225fc27542fd8142007c09582af0d561ba437a82a309c61c7405885470e350ab60118439055a1a5c4ce868c83db007c0f642ad919e028400f812b055e1a2c34d82a31a461a74694869483db04ac16483eb0d4d028600f80a10d5a04ac032c3eb0591007e032801f04b61bd413d86d0803f019400f82550e1a09ec36a401f83da007c050812b0a7e155c272842f087200942ba85c1016212f41bb80cd0e550aae367828f0d7507b60f68065025614fc2ab82770e3e0aac09585570a7e09dc38f890504fa1b22155c27f0e6d09de2ef857483db007c12a81ec803f007c050c915025500962ed8c50803f0194050825504ee1ce400f827b0d1d007e012801f0046006402a827b0db109de467827707aa2d84398427784ee233c155871316c21a52155c8cf02561ae40c8818905fa0aac156869b058a2bb448089270d3d0bf608e80c3018a04f403c80ed02ea059c3624277919e1a645b0872284cb089c31440ab85d62fc2050c12b0142155c032843b004a1cb410f82390aea177c0fe40a184aa0d5434a8c950dcd019612a825b014202ac37980650d2a04ac061850d06a9019612a80ab04b61bcc13281f50dce01940f6c1fb0e29019635f871309a213ac0f68761139a354402381e119560192055c12b0d86275a050c25b04aa04ac05088cf015602a438986c30df502ae12a825b014202ac0fa8694815704ac361825504b602840fa8692814304ac36085570142180405540a18142) (q (ReplayFast.packedGroup 6 0x64403b867e90230a2414888308fe709ec147884089ef09ec147882487e312dc25984f70aa21b5c2d383f082b709d40ad85d104e11fc614e867f004e03bc073824a8fcb0a4442f448182c212023eec20d1a4d1f4e1f082da8abb157423342d18aba0b423e8c29b01dd1f3e29b8d048be3117c2f88a748b2f00b42cb47bf85a6009a31fc63f0c291d3e147874e8f4f124c07843cd801a0f3407747a58d9234ac0d646e583ca07843d286e515451e960f281e116711dfe27480ab03c6022a3a9c4e903ca022a0dbc28f036d1d3e13d829110911ce61e3839a8b5b17742d6473785221cc613d89308e5f1cbc3f082570f911cbe12a826112351a163428b80892f125c21e472b831a066c0a146ff80da0d82317c29b01e203cc37f420b841618bc6bf472384921c6e2e3871a8e3f0e1c25e40e581ca0e6a2c4c08d0b111c7612c892d10720a1c489471b892e1bba38cc975077111f6226847d09791c5e25d84b50ddd1c56269852b144d04de00d81368e27004c04d471196d615ac5b7462d8026006c31681b28e1f329c07447018dde03c2274c70115520bac274470d960230ec1758c7c8e13155c012419f8bb6067a380cb4316960ba45534487890e1bfe2c8843c8ab315642ae843c8dfb30f45fe8c3904122f1a168c2d108cd1bee5a88aae8df300e443346f5803227ba379c3e70af10d0e1a18b008de32d7455742e797662e5c1758ac085cb0b945ca8abf05ce2e6a172c6f105d60b9455d46f195720ba45c746ef8abe156c21e46ed82c2100a20dc03b08351bae0ed84370441124624880f08dd3158c07846bb822e1aea09bc021026d1b9e00a83888dcb0bac59a46e3969a2ad41758b7681fb062c0cc80fd02851b7e2718a508dbb090c6af43d180960f4236dc8d504aa1eba36cc2eb15a5022e4e3808b15d20b9457a40ab959e1b640558ad08db30b941738ad48daf15442ba46d5827e050407746d196d629dc5a342098ad6110c10446cf8b8e119c04f459584ea1654020409980d2026233bc451009d0b1e1638676868704ec5d4430586860c12366c1cf008306c402046cb8326062c0bc46c98b8e16f42ba46c585220a3c4294535852214d2361c28f109d1b0601d834910cd1ab632b83748d5716a4128444f889e0d1c25f43cd879a0b6a349c34909611a06021845f1b6919ce3d3826111b51976129809a8cb7117462740df81be009a065c0cb018e03ba042c7d3010916ae04f85aa8b1f163c18d46598f121e443ca85470f2d19064c288830c6f095c1c2460b8ea6095c3aa43fd8b1e0ff2285c50b12e917ee4f587d113a9179612a89228bb309843ee400381aa059c0188659000517460cb821c8b9709fc40343fb87f60c6e248831a8b87044411f457d917e22bc45d8547110115ee2c784028a2327c4285cd151bb113ce0af80268987104c204884c8957057c0ad802687a30f44417448180e60c62086c29d025203ba07ec0fd021a10ba1c9c3eb14b50c361c9830c88331a4420bc42f03e510562258d0a801b0034339438f801a0e3a1f8c00d09e5028600680a0871700346b44119801a04621c3c00d0af50dd6006865c86a700343d241d5801a0752193c00d142d0c4e0068dc085e7003432d42c1801a1aaa129c00d15390946006850a835b003467e419f801a2f920cec00d0af9065e0068510831f003434940e5801a039207ac00d111903ce0068b2a800f003400340f1801a1762077c00d033d034e2ee8539004a171c2a986ad0b5901766b0838a808f11142384041934610f2014cd890ced003602e85e501a60c4c02080d3027217442e180290aea105c1f682e30c82344c1c3813b001a111407a80f28083034c09c80290c820e741c3813b130100a6069804104b203cc121825101de0ea42e8819d049a00341c3813b00520c7420b8419130225f41ba82390a1e087431b8385003a199c1f38d8105b6260a020c0ef075200340698387027600a418e804106ea2602020c0f3001a06b420b84190c6a328402381bf0082260c17a82da81df0c4c069c0ef005206742e18417031e174406985e51302050c15d898b075226e2069c60b032e179415885c3082e17440698575077633641f640d38ba206741268387001a1114014831d0eea18fc309816b01e2001406880d301aa088c1a98c8f1451065e006844500520c743ba863f0c260ac407782e30bca03cc0cb825305820e7c255848085830ecc6898a2c84a70e1c006844501a60894674419785c6003422280ef005235b468980f5801a265c4be856b041103be1c385c30ba203b40cb825301de0b046d9857481df00a415d82e301da065c1298d13005a003418e80ef0bf617fc261863f064e034c11280f481df00b402d82f301dd0b06076819704a6344c0c7819d028600b4006841707da28b4069822501ea20443088a430d020e8c54585010fe5094e0c7819d028600a418e8641058229041d48a6c832f063c0ce80ed0286065c2e884150706190412983f10b961b04361860102f21e02360c0ed031e06740a183830c8203cc021802d05c6016c2fb81a901aa0a9c2f180290576094c1f885cb1bde0c741608a0b00be1b044d246c3831e06740a18029082e0fb419d83b28b9700a418e82c1147a0ea42e542538ba20674126818f01da050c0cb84150f9e1b040bb87810a6e15143fb82530f7d1b0622a818f032e) (ReplayFast.packedGroup 6 0x1c34210899718762f545808c7d00ea1c8446542e18876372c2a982e08dff02ac0f0808a82570264095874e8dcb143401446e38a7e00a2099c809050e227a05cc133017118f609b825285af0cbc57342418f6e1f841c241d780ce1bfa05cc0b905ad011e50087a70c8900a627c81d703f600a402381f704820fb42b08741129e18f4342808109d2215c321c35b01d118f60eb824107da15844a781fb0e821ecc0fb804700520d941a780750efe0f1c42b807d1076045c4d783b887f301f441d4241808e00a40eb899f0482253c232836506b62442120c0470e1a00a421041458dca1b8a023c02903ae07ec272872f03ee09042b0897707da0fe43ed8721137e0de403a835106b6262c4c4845f14ea187465086430cca011c0a243f983ae00a4397856107da25dc18e89a503ca18f2014c1d703f620940fb8029129e22342b083f903620fb44cf846509ea0d6c39187a9079708dc1dd4029904a00e403c81d703f600a41f685610f6606c44de86f9013601b403384fb09ea0de41b082d5079618bc45f81fb0e8234bc3ec49bd83ae00a41f6856103f61d040fb807906ca26f2014c1fb104a075c03c81f7133e215c1b286f90051215e23289c6904b075c4bb81d703f607dc397856107da0fe401447a988aa350c11c872287f300e4035856714c6360c21583f9194500a6014863c8d9f350c2d94033806630b20ebc4f903ad198e0cc882482ef1d54130873c8227062c0898176862b065c128823e83af1ea418a81d70e9622320ebc31510ae075c1b783690f52198c4ea817c8cc707dc0fd86630ed602044e389a10ab603a45cf817b0312091c0be874b131d198e4ec80e8862b215c27a84fb06de0da43d48315129e22340d8845d13b6198c17a86ce8cc70be439089e10472198a4f0c5ad0872329a4edcce504c220ca18ac85703ae13ec1b783690f520c544ed80e8862b1d3c6e180e9062a1c3a4edcb87194e16c24eccd4d1b86329a4ebccc51b860c52387cdc30e1e09d24eacde10b65215e0eb84f506de1ea4489899705ea1ee434281b108ba1c2c367c5450d9e16b23b5c2910ed5075e1b7836901ba1ea4074836f0f721a140fb845d03ae124c42b870a934309340c8824d031205ea464c23f01c61a7a3d4c1f700f207ec1b484f513421cfc6a08c910f52096c46449a180f200e40fd836f013a1be404d806d06d206c408b8891138e1c6c126402983c226845f48ad300522eea4e5c0c1192221f23b5c27b0ed5271e3a089bd9a8232443d188de9377040c0b8800d004d22fe0d8809f117e14c42d649ad834e26b24dcc2831271211e14c8285108d26c629f8d42935b094c6dd4471999a11c2297c52f0a8210f236ccbf70db22fa22ccc4930b3126a60fd836501391a1e0c6819b029507460e881f288cb158416c868708ca09324d3cc67146607ca4d2caaf16d62d1c59688cb888a269a425ca9b1096187404088ca8c7b31f45808c3b00522f52210cc59132e18f421089a5135226c40f482eb134e01d4390463d8c7a26944d482eb1361198e1248435048d18f662c89a5084226a44d68a9b0c3a18f44d884a50cc526c60f28b469353079455749a79b12198a4d2c1e516d526860f08bf6933b138469a471385be006c38949998aaa0b7a1e8c24907a2091a4cbc99703ca077c5fc4997966e07845b6498b96022abc0f18ad293132eec5ea81e316591db64a18c910ed9261e63e8a7916011c4e0fd82d905be0d9438942e185f20da41704983867e026a4a8c1cf12a11f66148827b0fb126062288c6692ff1bbc124452789461ffa290c34b0139107e293841f0a41108e2118004891f07c4247497d899a13b24b9c4a309dd25be071821e81cb03941dc49118e42244a0a2cc21028a2f1a21bc4371221255634881f292a310bc0f6481d899a132c40e4023804620a414988fe80470a2c011494b92962d240b58b14929705b40b38b92928b16a42d3870087eb053c1fa48cf8b9e1c6a071c0e3119d24b648284c08fa3168464145c58ba617142ba4387889a0e1c2d384bc8637162c18d834e8923323c28780e781ce038c3e8821a891b1234248408588f20212493c26114b1248e2088852923f176c36b491b8bb616ba380c29d0e0124565b481671749244e45982610f25244621684bc9213171c2e48466920b11342d48387097d216e37786a6905f255c149885c8457216c1498954839308ac0e442c183420b0227bc4f714ad1b7e144882e89ef0a2427b459383f61b7a186c5930619240609489e2886b012c21a4727854a1c9a0dec1a903790ad622582b491fb104447e40638356018a475cdc31bb1236e377824c8fc3096c3f048d5849e2c6231bc8d50c6e23aa46ac25d049e247a3eac26104ae1f523e4cd7d049e096c3e448cf81ce03ba1ebc12f07ad22fe3468496917722ec5558321156922ee197832315f122c63f787e30fea151c3d848ad915a224e12b8892911b27cc52c879c910b0b0c4e645598ab203c2426c84d111d220e4608884862b01cc18a4859811a024c01345898266162242bc5450b59215640a8293118d213e13e8998909b0a4c40148498aae367a420c5c90b6120e63cf840f0f251e3e3cf827f0f1d20ce3cf82930ee520c64578293101120be146828b102d14b626984d50a5a27ba295c0650a551c5626a87148987130c429840b128905860b083fe904b))))) (q (q (q (ReplayFast.packedGroup 6 0x9843e0463d978207ca31bc967052621a2317c2f105ee1ef22aac2f10aaa0df2316c81f10d2151c43141bd80c206f210cc29b0431184e1d885ad0735182e30980048bfb1a743f845d382e626ea2d6cbd30775165e211805a8b1f0f9c17c45858b6e13aa070c3bb07620384659455d936a0df22acc2d10735155605a8360895b207427540b5816a12b22a7c5c108cd15362df86a88a6b1534495854f12c914b65af8dd08a570b542ae412f80ee04ba269cabd12960bac5d6848d82ce2dc2058c33d01611066109841888e305f4661898e8843171c2e785d30ab1039e073821c86f3042c6694369870a09843dd431b82e61972183cc2515d20cc4553428385060a6449841458bfa016a019c99b18ba30a41748c46805300cc01483eb060e0522019c0330052042c0148cd7006503d621786d4806713e40a282e30066177407a802903f60c6c27a8d530b6616c468f8455013e119c1bc835b01f2123218dc0330bba03d41b285b30b62115418d801501f206ca0a2c4f9006600a40a283599aa6347a0a2c145006600a41298359189d051627c8029028a00ca1acc58d0b5a378466d8dce828b275468340a98086117c238403389f200ca03ec83504ae2142019c0a9006603d401481fb00fa10840a286df06b20bcc03f8cef102e200c13f820d100d051617184e90c860de203ec0a9006603d40fd81f700fa0da40a280810a690da603a80e880fb03d40fd870b0a6a0da403e87e486d3051403a8d1500ba2dc45a482eb156102a601980a903ee20c401483e9084203d40148ca906d203a403a870f151a220a210c8b50526202a054c0a90d890e2e1478810815300a407a81f707d21082019c0f5063a0d3c1b78365071602a40fb807500660bcc232808b1be213a2179c85504ae277a019c0f5005207ec27282f310aa095c4ef8cef08ca2b9404580ab15ee11e42b58033187d02a607a836f06ca0e2c0fd81f701510e2e1b7806886b30e2c3ab874308ba309a179c4e908ca272c1c540a985e614d40f2807d01160b0c1488865104202a41ac42f389d2051423281c10716079c48b8d4111a2095c46f40f589f203d2095c3ad0b6503d62698de10b6600a426981fb006e0264478806703ee26a403c80f502821b54086829b07161d3c4e540f589a600a40fd8037013213d427d81f719ba187c34380f519de347c11b85c704ea0bca07acde101ea317c32040f5806e02643a7812b01ea3292269c1fb013a01e4014814903ee36ec531806d06ca13d4296852b09a6272c30544d38aaa07ec04e8dbb00da0dbc531825309a6354c23388be8a5707ec014814914c636ec036809d09ea14b41b280790a561554305885504ae324444b455583f602741b2836f14c6264c3e986fe8a5707ec0148a631b7601b404e836f09ea14b41b280790eda14ac449452d99de158468f87a90e360ee40d885108a5707ec04e836f0d89134e0fd809d06ca0dbc4c987d2891b0d3c23ac0e90c6d0fc612b8804871714d430542e18cae334a129c8d504a60e1207ec0fd03e5094e12b88e883d704fc0cec25311e1056e1478720824715ac221859681e71cdc44f827f115d01a63628830805313e401480690aae177c396857502461ae40968deb01e606742878189026206442b08455196a350c346862f002a07ac0bd8b1d00ca0b6c67c8365004703a4011413787e214dc2e2406989f200a43718029024613d40fb80690bbe07ec09b82e10af234ac2ba85c50d92154c1f387c90e520e2c0ad8883028a02043b5438b8c5a01d416f858509d2022c118859f03ca223a170c1370052048c0fb80691bc20b840ca818d053605d40dbc1b711050b8609184550366004c01484f50bbe07ec0f583790f921ca4170856f01d212341ad852a85c3372c4cf8553133107ae1f382e0826f00a409181f700d2177c0fd836f06ca1f2409b8d2b0b8a1e94274808b03ca18f42be86590b3e1b8209bc02902460dbc3e4836509ea07dc03484551bc206cc0098015002e323c23a84550aaa02841ef82db069e01942c740698bbe07ec65180391a8610a4215842d1a56171436489ef0a5a159c3298d4d071607ac6e3809b00d201b409b840304a60e6c0b983b883d70dbc38987c90dfe07aa0cec4d3033913560bf83b889a7134c26a86f48dc714dc296c6c90b59048e01485df109200a46d0812288eb0a6c0c68195053e07ac0bc874e864f2dec5988209167d062e35f8574824713e401481fb0dc6034c19384750dca0de4394812303ee062c154ca150f3d062e3c3825511ae0aa43b341238052177c0fd852d0d9234ac06981f7052210ec31e82930dae045c091825500aa325443c41238f1e1e343cb8d4d1aaa048c03a818b0e051ca639482910f26095444a47878f620aa43a24729924209543f446d78ee60954402463d9b5e1cf223ac029064e07ec2ef8d2b01a6139418e836f06ca1e943a581f703621b5c23a863d011613a40f28833006636bc2be80550b3e2baa31ec6c508750c9e0fd852d0bbe1b246958327067e18f4329c9ad026e36ea31ec1170afe194a193c09d1b8e1be46a68327007208fc04d81730c791c8e3f1825512391c8614887868b3309b42cc41eb83f60dbc1b2843b03d636bc02a8b6110fa030a2aac5df1b9632c44cf8555035907ae39e88330f1e1e243ca8729014e13440e081ea8877281c3c844218842) (q (ReplayFast.packedGroup 6 0x1dca08fc0630ee6205c042827f0fba201a061c3631019018e031825b1005018e03188170272017c36b40a78306030a031c13904c21b5c12d88150e12200a02fc27f08ba201a028c05f00a220542e78d1f07e10146028877307d60eda02fc77300a30984031881300be01443a3406384c220540fd84d70e2a1d1c406880900aa2d8202fc1fb102604e42e484c50b9e13ac24c8261102a096c36b880305fa1d942e5881680a3131435b86b509d613b4220805f100213844068b611a1e195464880510652018453886030111017e22080a719922f9c06080c30086117c23c802b00be015423986651942178c031890d023e061209fc29d129d041e0d3835281c71704420406f827e041c07d81a103b6006c03782c101c5076e0ed81d9085e0dd218ac46d19c90c460e883ec850730445fa8c7b039231e2132c6cd18f908ae0118d7c841301646658a7083ab16fc29141b7908a359c05741a5963624520cbc4a712ae128c4a940af815e0a3c13d884282c7333c65c857a8267065c2cc80f0825737b413741278b0629d2092c45f037d043e0ef81e51439043645d83d681ff090c13240e59806312462282091799038e09f80070daa13cc0ea407380e60c5a057c80d04fa228a056c07101c609ac37540ab8156077c2744023819a008c08581a50d61024e3698093188e111c62240938882110c62440858dbe0212018c28905162022011c0cd0046066405680af0d2a33d2011c023006205240888dd481171c0c0274031804605246f080230292044401885b3036d02161c5884c8063008c0a4811103ea0694654810d080a00c41398591034a118c0498612806324ec2168d3e8047008c042811119ea049466d872b034a18941f583e1012600c202ec05d0506214c142883e806307ec0fa808b047e1144346823f077200c43e18dd8811711342a28558810b008c04281a51baa1892042c0231baa33d40928cdb07d6024c37484f70a6a331a02ec133115d00c638c823e804703fc0888cf50e560694011810d07d60fa4049813903f607d408785e100620ddc072839f06ee01a402e807506b61dfc17284e9011626340b38085094e11b4409405d81d20ffc417822b00ba11b42698c8318e22eb45b88ddf187d0396093811107c208fc46480e50a160ee2072c35d06220c540724031821e07d407f81110e56069401183e907c2024c05e831d06ce0f341a7807500d21dfc018827f0af9043e07c80ff834a0fac011810d0dd204ac0fa802307d207ec67a80ff06ee043c0d980150b7a331427b410f88aa16ca07fccf5024a07d40d28023021a024c2d9834f191e01d413784f68047024c1f083e907d6069466d8111021e03fc1d683fb0b66065423a8d4919de10ac216896f02c6057c18c802288eb0d9c1a7846500e619721fdc1fb0b66178466d819107f60ddc6a4842b08ea1204011447597960d6c23a43fb832a06441b3834f07f601cc0d68bcb004d16f603a81d9091e10c44ca83608a6b05fc64783b889631afc6b8445b83e626745e2432f8d8622aa042c085188a0cb4641408586620cbc61f403189d20b94018877f015613a4042808a870f032407742bd8b3e022a08dc5c70b7a0e1a049c11b0216052408d82bd011a0254049810b034a0fa422d84b0857b069408d810b0cfa050a08dc11b02970fa415e82bf029204440d9414382960eac0a1411b840a046c0a48111077d046e1a383670d5206940fd83e107d60eac67a8625023607d42d980690a6a18b451c8257099a132c468462d90aa0a4414788748a6b18dc29a862d12820a3c45b46e987161902366cbf718fe0724609468d89820bfc633868c8d530ea41d781488ab3294465c85588ca7211c4dc88748ba3311c6008beb039231121ebcae915c60ca4553439780420e5c1eb455188a22a4210cc2190ba10c6e04e80370635006600c8551062517be28883b28a9f16fc2a74341868223ec203890a8bcb194c1c2452b84c2179206ec0dd13ad07260f081c889bb0a2446041d189ba14aa059c0b303a10fee03983fa8b5b1b342ca4559886e327c2f086e889fb0fa4075c0eb08330aec37240eb8d5203ac3728451083206bc111833d03fa114418e82e314a616b41d88237085e105c37e87430916104c2f7859b056618ec33087570a4a13f42ac843c8eaf31fc58188cb17ad1aa607580e101d61b9415686a88c87198420f44139a2a162c18783888813104c43a840910d9145e147883a825f06440cc812e883328dc5284105842a1062075c6430dca0cf417a81af03fa03ac1d08237020a145c217874281d707f40d7845107ba08fc6b680eb1bb214542178d150d221d0c11081f3096a333c038885a8a2f12d425d8a370a9a119c04f85168e871d0c0fe46439baa190a157c2af0499133e00a84ce8207045408180268827104c20589688e87114433b8a5103e5190e3728451194605f46b683dd09320d8c19e85110c861b7c2a6872984921eca321c3850c86359c1b447218fe6228238dc66304951c3e2da81fc8e07122c52a8d3c8dff371c04e870504411bd617a85b48dcb1144633837d133a07f2371c0810e911aa66c686a88dc30e14130878a8d5337540be46578cae0e120dcc1b90c6910862df84208d1b331411042cf82620b3a343c6ef087a13641668466890f121c13a465d8d3a009a32bc2610f41194e13087768c87) (ReplayFast.packedGroup 6 0x2ec45db8ba116462e8c23b802b1b72194430481b481eb10345d840e786562ec2072c40f124502de0be805080932674024845a813b01b44c14007839a00dc003823702060264478899300ce039c0a0809d07be1cb4083409d820623c40368993006e07340738141074205841d5809d063a001c11b809914c609bc6f080f702620b8c07585b3044602dc2e886d3056618ec33080e5026a03d45fd41358a020d742cf87d081cb09940a240b7816e039409a814517fe15ac2044135826a167c139413581ea2fba05bc6d3026a067405b81c504ce2b5a0e2c0b713a6099c5df419d8a020ad209ac2b30c72191c0a28135181e2f7c6058c0703c2167c0e2413589fe0ad2098c06d1326058404e831d0132298c137807907da0ef4311837f0a4216cc4ce822300ba04c40ce81350ba207240a280f584ce02de05b80f5126d072613282670392082c6394265981a2b7460b8c1b09fe09da0cec05d044604d45de8bfb17e61b745f0413588da15ac38e80f50ff9039e6f0857901ce00a4081852101ce37841d88007020608dc2e188f100ce00dc04c8a6304de264c04e81cd0b6604d41bf81a7033a0be421a83cf0492041a09ac363026a017418c826504e715ac32988c6826b017418c85a1050504c6329887f1a821d52081c117000d03ee098824681eb02dc2d18c49161e2f744e98c88816f2c245ec8c8513a6310a037c7d90f1d001e6a4842b016e298c0b981cd00de3404003406f816e298c0358d49085601bc01b8de10ace05c4322842d039a10bc01385d30d3a24ec13986c90f6501be0b9806b039a00dc03786a2816f04d415c8171077e073401b802903fa02dc07d80f4816f37841df82b9005207f40b98171039a00dc081801d001a02dc20b869d13de1eca081c1351bc20efc6a4842d057200a40fe810302e2073401b802100ce105c36a85cf0b9227bc6a6898f0e5104d615c810b1a9237842bc803706ae026c03681cd06360ae421683bf07621ecc09a86130a2215fc2e3824886af0ae40488de1077e073401b810b0ba615e417c899f04810ae66c68de10b66021213bc02f057107366de81fb01ef00a4073c34906ae0efa01ac03501ee32743ba40e189ba0384447827b11e503862cd8291110503761f58d3280ef07340fe407380ee01cc06e40778a9a07ec1b88da308a234fc0d78377013e09dc03b86ed1a2a1f5c4ba40778a9a37641ee807703220f6417883ca81bb18840fd837105fe033401180dd030e064c4b780e708e234541bd8dd907ba18bc070437b84ee008c64540dd83f60dc417f80cd004601dc15f8d750a220bdc1dc84cf131e33140fa8d3080e70dc4244836b00e6374429680dd0732183a1bbc1fb091212e21bac83b081637321b6cd3f1bc50afe03b80cd03f60dc422884bf18ce0dac2448d45199e07ec17f8613077e1d2c24c81b680ef18842a680cd03f60f741b5836d06e211446e88c6706ea0afc09783970d2e0f6403b87be86eb0f741d882f9079e033c1c3435d889614921a9c3dd05f10cb621e869101650c160108015039a105a119c6150466190c31d427d951a1a4a0f5c663119e09320b2c16700a105461a384f90076109c1828dc709e215520a0c14102a103ee01180fb0c3d054601181ea828b2b840a283bf180a05445a08d8d183e0ddc1958c1882a330745708145077e30145e189d3065a30620a2c1451682054460f81e5183216cc2d1816d0e96205a0a2c0cd02ca09f40fe8b8d06ba2b84016813b1786010c0f4899d183a0d4c54d837b0c3a0b8c0a2435d95c22f0c37c8c1d06a70c741a489d3180905960b2831f869200a20b2c27d171a088c04e816515c22f0c014802d0276010c10282e30b2d09f608b8151183e33745f181e100a200e404c826f02a2307c0f08c1904fa0d4a0a8c23f06ba2d041ba8151180a0d341ab415195c20d745a0837500720544604831f06ef2f0c4e98c1c863f0c7c60c437586ba03345a0435d86ba2f8c0ef823f06ea045c028437582da30621aec4f9047e1144027835d091601e460c854d02da01444b18c8d11b600944a7435d8916114460e835d09f2022a1aecbc315c207a40fb884b0ef60d1c60243538932168c2d988a886332c0c61e82eb18fd0c5e2ae838085fb195c12e825b0f5d0b0604f8496851716342d8426988b616d20edcd4302f905ee4aa81fc82ab05ec0aa81028343162464641858b9e175c51b890501c5047e23289e481fb132c26688de81870a2c144805080c703340fe8dc7082d017e0be81a500a3018c3b9805100be201412b80850726205202fc051102e0a3402f880280a3014440980c3102a034c0c28803049e2012061c0511026097412b8803100a06c42ee80630ee604a406188db086215142d540c3896612dc46d40518342047c40a80630ee6097412b8803100a117409480510ada13bc28c8499049a283c2df855f0b5501464038257100a0974401859b09ca018c3b980230e8e0144236846908d615a440480c3063a03f440084cd17ce09a42dd40fd8252093407e8cef0b7e157c0d88239130216aa061c8070d6e1ad440581db1ace030a0edc4e70b01068640b81a1051a200a0d0c1a1100a076c2b0880e83b7205c08f881503b62024314846d0b3e13ba0edc063151a1dca0d0c11f04ae205208fc0630ee6047c402824f0726200a08fc557023e06162ab80631a8e))) (q (ReplayFast.packedGroup 6 0x5c627c80f882331e8c36d40d381a6095c12e8119106d034e069877d02e2095441b417181a61df412d81198e42117441440d390ba348c06980230702046441b40d390ba0144148828910be034c4144119951a093c4144103888e1674237866b0cd2198432384a9084a17ac28f40d5858616d205ac88711f2128c47a409d83f602d418f80d5013a00a206ac31f0af200a41348d42813b00ec17b809d0136019c08140cb910e096c3c840b5863e02d406580290d26114c21485730e25032e1788028818f0c7c6ce40b5863e07ec2ea83e707be0b7c21486930051023606a8c3480ef0ea46434047933a051a01bc78504ba1dda004c54100121774145803701f2363a01bc0090bba0a2c11d88911aa60932004cd53006e05f4004823b022a1c143eb807701bd00de01b8349006e07f404b80911aa60cfc04681ef008e05cc00481190bf9011e01b81fd067e02340f78d5301c6011c04b80910a1e02d40e786ad087a14dc2a280c706fe16d416a83ed0bdd031e2a782d105ea17ba05ac8911aa6143c07c824d043502360fe80e30a1e1c1411d86cb039a0b0201bcd530a1e02343828867002e00dc44880f9049a0872046cd530a1e08ec448808d10ce005c1268220811b038c6a9850f011a1bfa02cc9af09f2142429b82b302e605c401b80b5018e032c04a80590342368c2b140b5856600dc27c844d06960df46e380b5054d0ace06684f90696113463386cb0a1205ea150c2a1135d0a9e4d381fc854315146c6429f8216335a023c28b008d0a76298854309b1062e2ed818a85371b2448d428385e21a4a13bc44d0b5212d40cd843c84e70204028426f868e081206dc4f901b509a6286820481b7033406d4045952e011428e42658a8a0efa10cc701043109464a783f90e8107fe0e681fc83bb2b041328ab4839b137c0f9408d855e07f202cc0590119068602c81a0815b0164056413380b204ca08cc0590231071e02c88c88387016438f411b80b2046a0d6c0591259032e02c80ca801b0164006419b80b20e3a050c0590141065602c8250831f01640d640f180b203c2077c05901dd06363ce846d0f3505d63a7884f00a100ce15e803282a314c42a1843c820709e40a8836080eb040c03a40318062221c1478826828f0d9c35e41278ad6018202cc059007e115c09381b28287115c3494127824e016422b869300b206340cd8143053a36844a7829b0e961d3c2a28620827f14ac3e687ec824f016417b8146821f151415f405980b2070c6c880291b6e02f4011810f024e25e40ef89c112d9049e0e180591b2200a46db80bd00461ed4021810f126628640ef81ff136e07343da829b053a04fc50c410f9b221ed414d829d021e049c50c894f0b8a3784525813f93ba28c409d824304ce1f1a093c96b0f69043e3da829b053a25e44a785c51496071c4bd4059831a065414e8273005236dc05e8023021e01644a781270b8a01e46f0817502ca25c2093c059019a25b202cc023017a1ed422f81c3088a00bc02182eb00b217fc33784730aca04fa087c1c30f6a043c0ff818f132209a4017804305d6049a0c7c4450f6a0a6c14f818f12da360c0f08978821f079414d829f04de043c0ee864a84e72a4c0c68195053a00a46db8023019a26dc0f2894f0b8a37840ba816513b909be3da89d3132109a63da8243146905ae0b58b2102da2eba132c169160d096615380d50cf505ae0b5816716e5082e642859f190508260b5848c83f319d420f41d982d6059c5ba404d809a1a7a0e4c451091213e419e84be838b0ba40228208836b16845d7419d867608020c7c043005e0bac34084a5125105860ef86d0811b02340b8867f019505060a08321064a0c7461f820505ee31da0adc0cd000d05060a08c2f065631920a8c4f50701050618e820505ee318209ac0bb04d104c60e6818e80c7018c06681508167136c059407183f601c208cc0370ba5041e0ad8832820711344a240f583f601c40298cd10979022e23287bc80e31144027807103ea1c0c69e89810906022c011834719160eea038c1f50cee01c469e808b0b1a246a038c07106e22602038c0cf0916113c01183ed01ea022c69e81d900e2005467f8d9101de0f241dc8119046e331a07ac1a3091603346ae40e79b221aac28781f10e05022e073844d009e3644355848b128a07d404581d90472008410e40e7889a123c2c9864e8033176c00c891e80eb113425e406180c22e6403a8bb701ce03d207bc039019a027207acb8500c22e6403a8bb715862ed4021844908f60bac22f86350aee0a84650825914e901d6030807500c62c8a03acbb500ea01845cc8ac308f636245c2407588a201845cc8075063a0c8c25f84891741036e1a5838080c32b0c0308bb7007e2eac17b8d9880c32ed407a8b231756110401582f7040a0cec0308ba08113115c06d407580522b0c07b8b23005602245c584f9176e07dc03a8ba1176a1104030c1e500c103de0448b8b03f61b02044c4f9176e03d459181e3158600ac27c8bb7176a1104044406380720d2c22881f9005228cc03140f588ae036c5d5408980c22e8419d820505ee2eaa030cb8508be11dc030832901ee243430e86190c0e324c32380891b2603d425740f7976211dc07b8bab170a010c22f839d174636e432886490bfe199c02d825908e503de171820517560d1c19d8349073a) (q (ReplayFast.packedGroup 6 0x2ac42b5810280c7007c0038077057a018c1d4809a80c7139400381af003e01ec0d880770106081418e82bd00c615942ef85751a56154c1b282d900d20ba46bc8b29043a2d62031c2bd00d20af4031809b94b61bc4083406385d20af4102839d02ea18b43e1856b00c601845b38b7503b207fc2d1838c81070af45908ab50276041c5b683930752226c3164077800e08f404d83ab16da08f403b8b6e80f7088c0d7800709ca0b8c0e9807b156a2a8422086c70cca053404e8ab700ee020a04eccb507462a943028aac81072adc2b5817d0c5901ee17181b1035e020c04e844100f6035c2f88255088202a401680610ad6167c05b40d796662c442b5859f027602de31686b30ffd01ee17181af196a02dc03d8b11027605f45468106816f2c94589813b005a02a204ecb21166204ec016804300b602a42fb844319422dec0928cb50545020e11e8d3f064e110404180778ad6167c03b88c7039a095422e892e81072ccc0a2807b848617c203bc56b0b3e18b408487fe803f001c5598b77057a05d422e8077163e007c09d81070726095c3164077800e05d40d8823d1a7e026c0888dc90c5a0cac5b8401f857a2acc58f813b020e05241d48b790412167c41e400f80da06140fb8029001e007c5ed800700f6081415e807706ca0cec0ba8c8919063454634845d0b4205b4437883d10ca20841f982450f9501ee17b8c7c803f007c03bcde1000e07ec1d482bd0a7e0524128845d02e9007e00f81e500ee031c028816d175901de00382bc803f06c469f809b003e001c0f2816d057a014200fc20b03ca231c130879f04ae33bc44e400f805206140368077001e378400383a9057a2af413e81e500a1003e11181b100f6117c0418b0f08820274581819d073a2c2457d8afd003e003a04ecb0f000e34fc06b80608107088c03d845f000e07ec272856b013a074c1b7814b0e96020a04ec44308de19ac3308223040a0c7420f809d0b422c1a04ec44308de19a4323841c80f713945658acd088215ac03d8205063a0cec5648ac50b3a11dc0fc84a880f70dbc0a58331159101de0368185005201dc03d81b1000e027405b81170a0a018208bc23d07562f5a05bc0ed027608fc15e83a90292041a04ec0071a7e08e403080d717b901ee03b802b00da061401480070a3215ac221807b0276048c34484fb013a09a40e985791a561b241b2839d031e2f4204ec2bd0c5901ee2b580770a3201b40c2802900f6026c08b862c81370eac2bc407b8a3201b40c281f700522e0c0f2859f09f6231c13481d31a560d942be4077830a088c0d8802909ca117c03b856b088611bc332866b044e198403d809b1a7e06d420f409b8a3208fc04d83ab1829026e221846f0cd2191c114841c80f7117c221856b08de19ac330866d0c2204ec20f8293000901de0148185036200ac04e8043035201b4111800703ae0af413e839d075201dc63a806102d602dc12c807b013509f60a48343020d075e01481850362027400381d703ca0ea402f41d780c200a400380d7857a031e0f28164813b088c11e8d3f028a090c53a861b0c56035c1d283ab18dd026e09d81670846015a036c0f90309018e4308b54800f018c0fd8039063e026c0368867030a0274063800700f213d40148457050609f40eb8345119e224412643458e820ae6648813e825717340954227844e0ae205bc079016d01660fd8058867f0a3c4274021802a008214dc5370535043e17b810e80130a8400440ad832602b2195c56506e909f60d8827c815b061c0564329841a091a159c3290565020e03f875501061d32194c07f01061d420cbc197116505c619481710fd10ca63c98131051e034a0b8c2910f25052e1df814b06521a1422e81710e15052e0a582048653081417b83258a060efa010c02100d6105a191c9270ffe09743e2431b924e1f0412e87fa85ab096c3c242c1885210c44bf42bf8bb614f40784201868e09bc100810e816f03b40b480b6857b1d2c1df42b9829a3284121839100160492139c33d0e1d01fe03f827281bf263c18280de856b1eac12a88d2846b17ec11a84cb027d0ace06986e300a10a9e118822f00c10a6e2ed84388517273c43f42358d0a253c62685fa83ff08d45b14173823616a40ca827680b30dac1b884c102e601646b887e70aa20d1202cc10f06e2033422884bf09121c9402c41b78232253c4d585fa80b30dc426084510046016401180d3034a322c07a872082e70be4087c49905e20d1c26083bf007e05cc20c836b021e06445e584ab036d066e0cd82f8811f17ec686813e80cf023c035806703fd06d62cf81b484771fbc13089608443187c21f84168227064c089421d88be040a04cc0cd013100ee036834900762c5a0e9c36f04d1057e0ba808502be268c21e81d31a89086e45c82610f29073e03781cd852209ec13089388343093c3c64137826e062a098c059012f14dc14d4059834204c402c8097012207346a9809701221a9a0e6c7170d4d06161df802880b3068402c89a0826307340d081cf03fa061409880599aa601642a641318fae04c20e7c4f90b66354c0048248826309341578189033232340988890839b07340d081551aa61f5a0e6c1a1054215343eb81558346356c42c815502f906863d980f900c61d2a0b9c0f90a8a1d2c08b823f0d960eec1da851508ae03341a686f902f5) (ReplayFast.packedGroup 6 0x7ac1f6835b133e059433989ab0fb5022e25284ee80c700f407c805880c3001402cc04500b20184031808b051e13ac26681f51101022e022805900c2018c0fa85131041018e149829100a101860fd804500c10166022805903f6018603b829102fd016602c84a5094607d402281e1051e034c41083670ec2219202cc04500a20a4c022802302ea1174154405787be3762022c0cd0e950096305863e800b001427185db0a72153407840058b8e0092001c0570756011402b800506e20e741a4834706ce008c001811f07da155c22b803f036608b40be824900a2083419f4003808a015c002837107520e7422b803f06920d1c1b3831d004602f40d9894f03ea088c11683df00b21964030813b156e000c57e404580ae00141d483470b6607d403180cf0382115c01f81b300ae00141d4804506ce008c0fd808b0d920f7c047809b09461fbc13d8255126a1174492408f83f6023c3b0829111c9023e022800506920d9c1b884a3011e1cc466186c4811f128c011876111c21ec4162811d04f60f0c46c808f0a921d92045c063038207d402b8023000a0dc41f68561000a0d9c011813f0ec20462031c0050692015c1b883a9073a115c01f833b068e0d9c011806303ea173c4f781eb07da046409f812f110a0f6a031c0050692015c1b883a908ae00fc022833b068e0d9c01181fb03ea07ac03183bd07da062c045808f0a8e026c25187ef04aa249204dc29112bd023e01182911162095446b408b804607ec48c84a30e45018e002834706920cec22b803f03d607d40d98057008a0d9c1b8802303f6018c1ef8119027e1cbc2fd84d1094603e451c88ec80c7018c002834706920cec22b803f03d607d40d9805706e20ea40228367004607ec1f682b50316023c4e682c30115023e4ac84a312b5022e5e58065032219f42ca874e80c7033c064800508ae00fc0d9805706e20ea41a383670046018c04583ed05b6062c032815f038d022e0118457007e06cc002834706920cec0f581f5019e032402b836706e207ec1ef812f0e5e17ec04780ef08da12ac07c80fc80b30114011859f0551015e0fa8059000a0d241a38371004607ec192805702321cbc2fd84cd01f228e43a5862c80b30c9402c83be80c7001401f86ba80b300141b8836703ea008c022805912ee19cc03185d91285018e0f0876080b3008c002837106ce119404581f500b2018c265809b0516151c51c88bc813700141b8836708ca0d2437d81e50089018e002837106ce11940fa8059004601141a3821b094603e411d4059808a00141a4836706e2008c0fd809b00ee059437d81e30ec2257413087ea808b00141a4834706ce0dc405e8063026e01642328c5318fa2c045b68987005601146b3816480b30d9c02c413780c600141b3837100460fb41ce811f00b1018e002837102d615e41d7802306ce0d1c1a48169076e32c409885db0fce34e40cf818f0f92018c09b416b82d600141a383a9031505ae1d58169800a0d240be800506ce05a40fd81f500a212b4148887282d300141a4834702d5018e4e481dd033a05a449e40058352081417882f7007a02f4066800500c631f45808c8118a62db401584430389018e002820505ee06a42bc802303f606b43dc868500c6244c098851b0fe506b6002820505ee06a42bc803d03f616cc2534005840a0bdc01e81a9010e033401180050ad631ec0d68b6e800b081417b803d0352021c066802318ee00140d6c33104c205c20d4c265035203341d7820505ee00f401181070de2017c0f28342835303341d7817c833b320c1748c56832f05044e140a780aa029a0c3c10b026106162808227093505fe0fd8077051e21ca0b6c25d0fd903f607e84eb0946239c4b08b9d1271059601181fb128e09843ef408380461ecc0418248829b0a940de414b853a05cc1394145892a07b209ec0a9076504de09b877704aa208a09bc25b049e1de201bc5e5006e097c16a41258a660cb208bc4a109dd043e2c5830e821325f414540a7814e04f2081c94d0d21036e3388b26813b00f404e82e502ca13a2014c0290a6e1b2411689ef057e0e0206bc0ed00f205f205bc8a7050e231a054c17f13e215844754073844a090c0df863104c5001e27c8006807b0dc401e4059804607ec09f8d670bf500f601e81fb098201640d6856f0a8a008c054888c807b07ec260805900461bcc1b580cd046a043c1ee82ff00e21534039824b032204b40e48ccf0e360e6c01e83b88153008c0fd81f5015102ae13a8909090d02a63dc831b13560bf204ec07101b602aa041c0830a99026e01181fb0f5a098447140838a8a008c0fd831b03ea0bf426684eb0932354a02bc0230f6500b601181fb036e1a12002c457007e06cc0028b1f07562daa002cb6b15662cbc02181a9027600b41118209000a18342fc839d00ae2d9412c80a3018101de041879b00ee04c412d8255118a222c44c827f08ba2292041c08319ae01da041c1110216030c44540778186222c4228077143d01ee1f48ca880ef01ec0c3819100ee1e6c13082551186179c44c407b93d2226412a82570f360e4c46140778322369a036c451038501a63fd85270f39018e2538196805314dc09b401f860e2ac416b8b06801f0d6c1a74007805207dc0c2806d001e007c0d881af000e139403d8205063a01dc04180631542117c55783a9156e)))) (q (q (ReplayFast.packedGroup 6 0x13e401885cf0b8201b2018c01503e60404365401d89f200742e4801b034612ec04f82d10099007600a81a3096a006c25d842109f2059400e80ab034612d400d84bb00620e5403a843c80630104018804f00eb13e4026801a809f00540d184b5003612ec21084f902ca007421e8d3f03a9010627c8015034612d400d84bb0842059400e823f008201360e880be808312ec25a84f913fe08041dc4031802a068c25a801b0976108427c81650b5e00762d485a70626054200bcb1f13a62c4200ac01b034601d419e8015028e16d427c84e102e60d1c00b401b803601d427c8165003a006c0d184f9067a02fc00c8134803b143400d84f90bc210dc65c80190062158c107801c806313e4036401d89f210dc27c8451035e10bc0bd401b809e068c1b1804f0346072427c809b017a00c40a5834b146e153425a80b1035e09bc026843305be006c00e87d702ca105c1c488f700822f3c39781b30da101360d1804f09f2026c05e8031029609bc02686128137068c25d84b50136247a05ec04f0346013427c80bd07da059400484e1009205cc25d834706da170c0ae86e70e0d057666385c31a92336a05ec1a306c6013e0278015151a06a2027c1a3096a12ec00a804f09f202f407581a8817b151400a404f8a72247a026c04d017a013c055c4f9151a1bcc075404f809a068c05582bb09f232e421b844d1b4a013c52883fd073e0be431e8164821f13e40d2810f10e21c743c1410f893212b205ec0bd034502ae05580bd86c60052055c5450b1613e448d8a8d01d5017e36c834b02c2017a026c1a3015613e40b2833d021e333c20981350322064c0ae8049009a0052055c4f9086e19dc228817b097a064c244816280eb13e400a86770369006627c8676802f00c41e38dd50771005603a84f9017e13e40b2803105ea1c1c00b801509f200646f585e9043e0e242ad8437146e0aba00cc707002e37541df8451003202ac242869109be27fc6df40ab88a207cc0c980aa8033114401884f9091619dc0f8826d003208642d481a680eb074c03a81a300620fa41f384f908fa113425a897f0f6501d601883e709f2069c018c3bf1baa0eec1df81d7006206fc25a85a70b52066c297403183ae0a8403a84f9077e068c27b803119a202f44cf41d789f211f46588075089a13e4027827101c101d627c845103461c1c00b81d70a1e323c0b2869100ea122c25a82af0aae0c0a0ebcdd5077e0eea0e9c4f9017d072627c80bb02c9071e23684ee838b237443d82991031070e3598130834713e40d141c194e631da0dfc4f9089a319c06781b5933a059204dc4f90a52169c13b81b4801313e427080bb013602a2001c0030011026e001809a8297000c0a541bd80060aca0dbc003044106d600182728163000c05841b3800609420d6c003062d05ee001817a8353000c43541a7800613f2075c00301d5068e00186e482ef000c0bb419f8006264a0cec0031b75063e0018a628317000c20d417f80061be20b5c0030e7d05a6001874082cb000c0fe415f8006069a0aac0030ec504f6001875a826f000c3a8412f80061cf2094c0030ed1047e00187588237000c3a2411980061dba084c0030ebd03f6001875c81f7000c3a440f580061dc2078c0030e75039e001874c819f000c1be40cd84b60da2064c2f5017f000c1bf40bd8236039c13b409d95660794585405981020302014c003013a0cbc01480588013348400485b28153000c1c0409d92920a4403b409b89f202c204ac20f0d3d023e2558dce81071a7c11b80fa80e306c411b897e80c30184018805980c20164120812906f1018602c806112ee01c4098807d88ba1cda038c65b00b1018602c812906520de4627405984a61cbc02c8a8300f9016614788ac80af0dcc57882eb1035008e0d7869a802716142d240058776015c1dc40038006008c0988013000a08b40618037051e1b82001c07101060184002800303f6016412a825b011e243c47f88ef06e20d9c04a846511f2240c6b381e509d1023e148807080b301c4002802300b20a443e24071800a008c038878b051a1e7a038c0050106068c030825b111202540384083800a0212038ccc301c1018e042815701c101860028059004601843e2832304aa23bc2ab87d702aa0212030c291000a01640fd8077111e197c26681f510ed01661448023051a011612d879e807b0f9c446402d805e0ada009c00508a23524038803d0006008c0098561005a0eec1dc83ed01521cb2016c0130ac200142288d4900e200f4001802303f600b404b804507da04f2016c11b08fa2944050813d0e59004e00287070026114406780c9005a12440aa80f509ed01160028044805b00142288d49000613540028707002611446a480cd007a000c153822b00b20d9c0be802d05b6027202cc005017e011604b8082805b0334001817d07760ee41e3809c800b0164002807101f100160028061093207d40318045004601640fd802d0bf631ac422402d8a2604643398c6b062a13ba002c059000a023c011894f011e07d40668063005a0d9c0118003023204fc39788850efd023e066806300b201140018c6b0e12023c1b3846501361dfc627409b804607ec03b805112ee086c2658a3919bd023e02c870918d607d40318045004607ec047807712ee0c54084408f819a018c13c81f50046000c0d881af0ac2) (q (ReplayFast.packedGroup 6 0x1fd2000c31d011e006401784a5003e0b8c000840f080e00a417d80e50076013c19a403b8012006402687ff07ce0d6c5ab803b1aad00a605d84e10012006418e85b5019e0b0c166804d0052056469d857f0af61ffc29d846080531fe425887f680031294648808b1882030427581830146029400085b90992131c0148339066e111406c82fb01aa0f12017c019063a1a94016879f107212846a0878906720cdc17d812705c600bc1a885b505860b2c3cb80c10026197c0c180a3014a112c2dc84c9098e0f14062800101b100be016879f0942359c3ca402d8262007e00c831d00fe2714017805b09421274252879f00a21e6439984110f12027c3ce806305f60ccc158831d01360d6c04782e306a200245a9801f16e206e4016409f80120a6a02dc31d0032271403f831d011e002402d8b4d05ee2db202dc31d0032026c00482b101d20d6c5ab804f8182031407e84ee805f0c7400c807f011e0b8c203804f00a21a84252808b188213ac0608339088a00bc2db84c9098e060405180a50d5d013e00c807f080e350418e808f05c6053c0b7804f094212943cf8789012e1e7403182fb00b60cca031c4a5063a006403f808f013616d416182cb009a1e5a02dc49d029e101c19083f511fa3422027c01900fe101c18e89c500122dca00cc12f003203c402782990235013e0278053801203e2027c01901e204bc14a8010803304c408d8291025d0046008813700321b843c5807d00a604c44e8887701c2155c3eb872d042e013c0768115014e037c4fd8886809f004400c878b0dc227442ab824d0312014c098806302f100660088009053e014c04283590c810046008801904c20e1404b8291013d00660088019051e02c200cc011053e02aa008c0110032025c14780d68023004405a81e5018a02d400881e5018202940278139094a127c2bb801103ca02d46a5804f0272006400480c10002016c2fb8ca10d9e0efc06d8b4a816b02d414780fa816b006400d810b03b5013e00c8097070a11b4004856d0a3216ca00cc0110522021400c829f016a05543e281e51a5d00660088a6906c60044534829102aa0024481801900f2013a00cc29119220552008c01901a6021400883e91a65004614880d302aa0044042801909d6359c2dc890301ba171c1b188ff0682020439a84010182241c1c181830781037614880d302aa13bc6b3890309d616e46a588cd0f8a006400880dd120e04741e182c306c616d447f82fb01020cd406080c501fb000416340dd87ba0d8c16583d30681034e0048d53012e0e1412b828f01a6035e098803681a7347c14f88228033006404b8061012e071c1c24019810a0a440208155053e1f1469780d7014d004614880190022034c04b8041010a03743e28d2f014e095403c80ed11de19f435c40d380220e140e38060802313ac2658011052203f404b810901a60a7c3dc41098522004427584cb01fa025c1b1828f10560a7c02b40fd92060d8c47f40198522055404b8385038e04f400880fd09d6132c1b1810880230a440088155023e01e402e8018823f0a440088155012e0c7427584c509961334084811f01760cdc17d828f02d6033c69980fa802313ac27780811882352c2dc85b70996132426380c10302060c05180a500020cdc19c82a505d6111401480d907ee0c243938651192604ac2f982030022141a06cc5871ab20c22014c1ab03cd004622282eb054a04d409581e70356099c00881210612193466086610c6a00a420a80d882430fdc0908679005104d63288683061200a41fb412b8c4e072c0f3404798da345c3228046824f0c7404740d381a6030c147888882331f544764113824e2e9a072c0f70172002434c80b901ca044c0f940e5800632ea03ec1e90171010602088af0fc61c8c12d807d11f1010603083eb008201846998ca90292130c072893f016e0c2c68e8403074e17b2020c1191a66052442980ed171222ba007c00f011d001e00380408063001c01840c9800e0322034c00700d101de0038076821f001c18d4067800e019a05ac007016903ae003818c819f001c0d640cd800e05ea05fc007108902f600385fa8173001c0b240b7800e02fa058c007105902ae00387c08153001c3c1409f800e243a04dc007019d023e00380a880eb001c3fe406d8a8a08fa02fc67f048d005600a82aa80bb061c0e14057819a05b41b44053812e0212027c35505f63492026c54b0786060c0604041817e02a419d85b480630f8c05f40298896316a00ecdc90255006e00485b2800700240014019863a06f200ac10b05c1002600e84f908a212f400481a3002a00c400d83df07c20c343c082610811002627c8041017e068c1a380190012015c014401988a213e402080bf003a006421b835f02f500a6018801d09f212640148513038901060208015809e00c40d1801d09f219dc00a83470776114464f81af0036013405f80b9011e017c02e404f803a13e433b804d03460d2c1a38451097a0054018823700a60174368804f03be1b62027c01d09f219dc22884bd002a08dc029823d0346006c1868503006201446b281c1016d013600a850314b613e4026823d01d5013600d8015035e068c1a382f905a60d8c1a585610a06007427c8451193e294452d867700620eec1f2808f082e043a018c4f900620592020c3dd003500c600e8019003a) (ReplayFast.packedGroup 6 0x2742022c2231bd5010e1068010808308e4008403d8362004201cc1af002100ae2988010803b000400b401b802e253a005c00b0171004e28180108007000c17184a3081e045c32f808100b2004c26384c901460a142218473025619ba00cc019000200f200cc01b00120eb436487cf0aca000c0ad83ab0022032c02280190065006e00b888c80330bd40074017802e02e2006c1110021000605c800100160074000801b07d2057c05c802b001200bc6758019008216340d781b10a36085410981050d162544056800d08ce10f200cc019017200e40f28043192202ba00ec01d0a8a01061448010803b00041f4804080030fa405c80150001006e1f480b9002a006c000c00106c60f9c00e401b9bc20fa400d8041820e0f9c02040398172010c0578d67017d0076000801900120b2400e82fb00ae3494087401980720062023ca0d020500760d880010172005c00486f705920d8c0be8d3f006204040a2801d197603340f98a0d007e04fc6b380bc8003011c37b80410001011e05c83e7002d010e00b899d19761bd2020c139001209841478927008204c46a98ce513ce20ea020c13900fd00ee377846680730a3c09c80b9002e00ec1f38131007100ee05c801707ce0984034403984c2039a005c085002e2a3400b850d001500c610780710166020a015c1f109c217242e085cf002e002401885750c2e00ac0c8824d00f606cc027403183e2002422a869101c632b40ba4015807200540ce81b709be00c422a81251a8500c600a8039036e172404c818f0012185c015c27502e9005600b802b01ee1bd40158039002e00c417a809b0122005401d8039012a19fc54a403b802e01e401582f50112163c027403182b600446a182a68057056c00b802b077e00ec286814900120d2401889c4807700ac1df8457002e08443488021031500ae01c802b196a11546a1804100760b0402f8211065901066a1850d002d00ee00b82f90586056c0a480bd02d200ec0c7899d0caa04fa01dc0bd001200fc1a180011ace0132018c001007e0d0a015c15b0775005e0158017000615940208031008611b401d899f0072056c65a814907a202f2021c041002e00ac01880030aca002401c815b196a052401d899f0e1a0f4407b8141007e063c0ce819f133a0b740338684807f02f409884a3023100ee020801700562a3c018c0030aca01241d7803f196a0efc0a4806d0e96002a015c0170006002404381e50e22056c0898041054e00440158143063100ae0ad814903c215942cf856b17ee2bfc0c7813b0262018c0374017802e016a013c0530021005e0018017004a1bdc12e8011051e0a4412b805302ea117441e4025807201ac00a4017800615941f685610082005c2b280bd026211b44b98118802f000c2b283ed0ac2145a005c17508ba145a001c0030082002405c804700ea009c3a98031017207a4004875303e2002c015801716ee31145ed80c906b6065c01d8c8904620044021823705ce059c09d8024808732240178c1b01fe0e84639403b80122f6c0218de108aa15c405082e7032a124c117813b087a004422c823900e6306a00bc02b001207945978b4b008603241ad819700762de46f084550ae2028400b8195092608bc09d843d0022116411c8073167900ee22482310b3e00441198b1f046e2cf428082430a3e17d40dd402b80120272005c0b903d200243a9802b001607942208aa7154203241ad810d00962adc118859f007600441198aa5046e2a7a025cde100962a7a005c009156a03241ad810d00162c3c6f082e7009708bc01ac53f0021002e0048ae9088a2b2c118801100762b7c11b82e702ce185401a8635001626ca01dc23105220612015c0b903e207a40048753012e0bac064835106b6012c5a68bcd186200ac021845f1536053430d80d10c5601940498c490462004401d8237180606142808243050a081a01dc009012e00bc01d82e70a2a04ec39c83eb0002345c0374065801237841cf808d05cd012e17581e508822c9c5a2804308be2a6c23b861d0c36328464986610cca11bc25284a306020fbc0258b4f1bc215c42b78b15027601cc0998b3a809708c420f402780ea011c001809707560efc01f83a908ae05f41f589ef005e057c0ba80b9020a09ac10983050b5a07bc07780270096019203ac04700060104192804980121b440f2870c808f000c02389b10af1011e05c800300ea011c018c99d00620122023c0030112063c0bf80b702b6011c4d88005005f0a9c017407581ee02e42da80b6805b016c05c401f86f21a3c047400380060a240088053053e18b2001c041003e000c016805500d30a4407a402d85221ffa001c0030082007c0048ce300aa00b4094401f80ea01a4001c0090006030c00f407580d204c46724069839e02e405b862d00d200240ab8075052e00442d68311160101d603a87fe80d301a403fc291039a01d6493806388ba0462007c00f016d010603080970081016e4ce80b680830a44020404f857205a2026c363027d00ee61a8ae9188a2e5c0918c48805f08fc0084001800205c2016c281003f03e400840018002007c03a8131000201dc14780a8803f0004148807680030064000808100f2007c016879f051a00a63a58010800302e418e809b005e129418e8001011e0b2c2da82fb066a0ac41a94001805e007c00082910262))) (q (q (ReplayFast.packedGroup 4 0x4b41cf850f008a15c429d8d73019a019c099400380920682000c00f007a00e4003801500020104001805d0056145c160806500bd000e00a89af001500060078007002a0024000800300ba145c027803119ca044c04380c70e21000e007807d000e002400280010016004405e803f02d20464043800300ae1a12008c00700160054018817c800f00f4007800500ee05dc4a7804b000e0b0c32a821b059e1a1c031806c8003003c0028001129e0bd4003400f80e20012003c039009a014c01e804b00ce1a74036806300760192002c005002e018400d81770ac20fb4018800f05620044161800680230bbc176805501d5003e4cf83d100820eea002c013012e005c00882a9008e002401a80050756056c0078032800b005c01a86c9052601440178005011200a2002c0b7011e346c0024011812e004401c85570e5a00c435c802300861f5c0c4802102a605d2023c017012e10ec02780f2802302e40238010802b005405c40718a1a0042018c0b90062004200cc223003101be52d8010800f001c05c406d812a0042011c0230021008601080b880d7088c1914037844600da034c22309ed019e34880b880cb0cb405c4063816602e202dc22311190166480801080af0ab40084053885e02e2027c45d0021013610780108097084400840498446) (ReplayFast.packedGroup 2 0x94002800d19b6346400e82f2800b000402c8cef008605d2001c3eb000300040018005052e001a002c05b0001000e00080050af20f543198de100063784319817d0015000e1ea800100061ae433e86de800f01ac098828f006d00160028001003a016a002c01d000200640018557049a092415386010332)) (q (ReplayFast.packedGroup 1 0x347c23f8cc700d1000e00083e90006007400280090002002c00383591309002e00f8000800f1b7c002c00500de0002002c00107d2009c0018001005a) (ReplayFast.packedGroup 0 0x9000600140008ca91a6605246f0800719d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22885 : (runProg 6 (evenMask 217) (s22885,get4 s22885 0) p22885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h44 h48 h82 h84 h86 h88 h96 h104 h106 h110
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u176 := (R (R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48) u64 64)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64) u160 160)
  have u28 := (R (R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64) u160 160)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s22885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5073 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1241,(R Z6286 u83 83),Z1241,Z1241⟩,⟨(R Z2344 u110 110),(R Z7594 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3372⟩,⟨⟨Z263,(R Z5326 u86 86),Z263,Z263⟩,⟨(R u30 Z1505 30),(R (R Z6678 u44 44) u116 116),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2718 49),(R Z7848 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3848⟩,⟨⟨Z491,Z5564,Z491,Z491⟩,⟨Z1892,(R (R Z6876 u44 44) u68 68),Z1892,Z1892⟩,(R u49 Z2921 49),Z4412⟩,⟨⟨(R u15 Z732 15),(R Z5992 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R Z7065 u83 83) u116 116),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,(R u63 Z3137 63),Z4916⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5101,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1287 u81 81),Z6348,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2514 49),(R Z7736 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨Z300,(R Z5354 u86 86),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6715 u68 68) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2767,Z4049⟩,⟨⟨(R u15 Z525 15),Z5624,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1930,Z6899,Z1930,Z1930⟩,(R Z2988 u42 42),Z4556⟩,⟨⟨(R u79 Z785 79),Z6052,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2166 106),Z7151,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u30 Z3196 30),Z4952⟩⟩,⟨⟨⟨Z88,Z5129,Z88,Z88⟩,⟨Z1341,Z6548,Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R Z7764 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3642⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R Z5411 u86 86),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,⟨Z1761,(R Z6746 u68 68),Z1761,Z1761⟩,(R Z2803 u86 86),Z4144⟩,⟨⟨Z604,Z5763,Z604,Z604⟩,⟨Z1956,Z6970,Z1956,Z1956⟩,(R u106 Z3008 106),Z4738⟩,⟨⟨Z1023,(R Z6106 u83 83),Z1023,Z1023⟩,⟨(R (R (R Z2212 u44 44) u47 47) u171 171),(R Z7322 u83 83),(R (R (R Z2212 u44 44) u47 47) u171 171),(R (R (R Z2212 u44 44) u47 47) u171 171)⟩,(R u127 Z3250 127),Z4976⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5167,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z6616 u110 110),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u49 Z2610 49),(R (R Z7809 u44 44) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3771⟩,⟨⟨(R u65 Z441 65),Z5498,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R Z6817 u68 68),Z1817,Z1817⟩,(R u127 Z2852 127),(R Z4308 u86 86)⟩,⟨⟨(R u79 Z659 79),Z5837,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2029,Z7014,Z2029,Z2029⟩,(R u127 Z3063 127),Z4824⟩,⟨⟨(R u30 Z1085 30),Z6162,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u106 Z2272 106),(R Z7420 u116 116),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3316 u96 96) u112 112),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5078 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1259,Z6310,Z1259,Z1259⟩,⟨(R u48 Z2351 48),Z7611,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3380⟩,⟨⟨Z272,(R Z5331 u86 86),Z272,Z272⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z6686 u44 44),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u113 Z2732 113),(R Z7852 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3868⟩,⟨⟨Z497,Z5579,Z497,Z497⟩,⟨Z1897,(R (R Z6880 u68 68) u110 110),Z1897,Z1897⟩,(R u113 Z2940 113),Z4420⟩,⟨⟨(R u79 Z743 79),(R (R Z6010 u44 44) u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2102,Z7073,Z2102,Z2102⟩,(R u127 Z3152 127),(R Z4937 u86 86)⟩⟩,⟨⟨⟨Z35,Z5106,Z35,Z35⟩,⟨(R u30 Z1294 30),Z6428,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u113 Z2525 113),Z7740,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨(R u15 Z309 15),(R Z5362 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6722 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2774,Z4068⟩,⟨⟨(R u79 Z544 79),Z5646,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1934,(R Z6923 u83 83),Z1934,Z1934⟩,Z2992,Z4584⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6072,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2176 106),(R Z7165 u44 44),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3214,Z4958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5137,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6560 u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2547 49),Z7768,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5423,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1788,(R (R (R Z6775 u68 68) u83 83) u110 110),Z1788,Z1788⟩,(R u63 Z2811 63),Z4180⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z5787,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u104 Z1963 104),(R Z6997 u110 110),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3018,Z4754⟩,⟨⟨Z1048,Z6120,Z1048,Z1048⟩,⟨Z2219,(R (R Z7358 u83 83) u110 110),Z2219,Z2219⟩,(R u127 Z3254 127),Z4981⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5180,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1456 30),Z6628,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2652,(R Z7815 u116 116),Z2652,Z2652⟩,Z3795⟩,⟨⟨(R u65 Z450 65),Z5511,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1828,(R Z6846 u68 68),Z1828,Z1828⟩,(R (R (R Z2880 u40 40) u64 64) u184 184),Z4324⟩,⟨⟨Z689,Z5868,Z689,Z689⟩,⟨(R u104 Z2062 104),(R (R Z7027 u44 44) u110 110),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u28 Z3080 28),Z4847⟩,⟨⟨Z1129,(R Z6234 u83 83),Z1129,Z1129⟩,⟨(R u106 Z2283 106),(R Z7448 u44 44),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3320,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5083 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1265,Z6328,Z1265,Z1265⟩,⟨(R u48 Z2363 48),(R (R Z7623 u44 44) u110 110),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3418⟩,⟨⟨Z282,(R Z5340 u86 86),Z282,Z282⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z6700 u110 110),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u113 Z2743 113),Z3992⟩,⟨⟨(R u106 Z501 106),Z5586,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1912,(R Z6885 u83 83),Z1912,Z1912⟩,(R u113 Z2953 113),Z4436⟩,⟨⟨(R u79 Z747 79),(R Z6022 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2108 u42 42),Z7129,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3163 127),(R Z4942 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5114,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 (R u28 Z1301 28) 30),(R Z6438 u116 116),(R u30 (R u28 Z1301 28) 30),(R u30 (R u28 Z1301 28) 30)⟩,⟨(R u113 Z2530 113),Z7746,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3581⟩,⟨⟨(R u79 Z335 79),(R Z5385 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,(R (R Z6727 u68 68) u110 110),Z1712,Z1712⟩,Z2779,Z4116⟩,⟨⟨(R u79 Z555 79),Z5671,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1944,(R Z6930 u83 83),Z1944,Z1944⟩,Z2998,Z4628⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z6084 u44 44),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7169 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R Z3227 u94 94) u110 110),Z4965⟩⟩,⟨⟨⟨Z152,Z5155,Z152,Z152⟩,⟨(R u28 Z1397 28),Z6568,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7788 u44 44) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3670⟩,⟨⟨Z406,Z5435,Z406,Z406⟩,⟨Z1799,(R Z6784 u68 68),Z1799,Z1799⟩,(R u63 Z2826 63),(R Z4260 u86 86)⟩,⟨⟨(R u15 Z630 15),Z5810,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1977,(R Z7004 u44 44),Z1977,Z1977⟩,(R u127 Z3045 127),(R Z4785 u86 86)⟩,⟨⟨Z1065,Z6140,Z1065,Z1065⟩,⟨Z2235,(R Z7364 u83 83),Z2235,Z2235⟩,(R u127 Z3258 127),Z4988⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5190,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1495 u94 94),(R Z6662 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2670 u20 20),(R (R Z7837 u110 110) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3810⟩,⟨⟨(R Z481 u42 42),Z5530,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u104 Z1845 104),(R (R Z6851 u44 44) u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u104 Z2888 104),Z4360⟩,⟨⟨Z702,(R Z5958 u68 68),Z702,Z702⟩,⟨(R u104 Z2069 104),(R (R Z7031 u110 110) u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3109,Z4903⟩,⟨⟨(R u88 Z1159 88),(R Z6254 u83 83),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2300,(R Z7458 u116 116),Z2300,Z2300⟩,Z3326,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1282 u81 81),(R Z6338 u116 116),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7629 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3501⟩,⟨⟨(R Z294 u86 86),(R Z5349 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u30 Z1520 30),(R Z6708 u116 116),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2753,Z4012⟩,⟨⟨Z506,Z5614,Z506,Z506⟩,⟨Z1922,Z6893,Z1922,Z1922⟩,Z2965,Z4476⟩,⟨⟨(R u79 Z751 79),Z6030,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2116 106),Z7136,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3175,(R Z4947 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5124,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1323 82),Z6448,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 Z2535 113),(R (R Z7760 u44 44) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3635⟩,⟨⟨(R u79 Z344 79),(R Z5395 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1737 u42 42),(R Z6738 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2793,(R Z4128 u86 86)⟩,⟨⟨Z565,Z5707,Z565,Z565⟩,⟨(R (R Z1950 u40 40) u166 166),(R Z6943 u116 116),(R (R Z1950 u40 40) u166 166),(R (R Z1950 u40 40) u166 166)⟩,Z3004,Z4732⟩,⟨⟨Z937,(R Z6092 u116 116),Z937,Z937⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7297 u83 83),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 Z3241 63),Z4970⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5160,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u28 Z1404 28),Z6596,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2594,(R Z7793 u110 110),Z2594,Z2594⟩,Z3704⟩,⟨⟨(R Z429 u137 137),Z5453,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z1812,(R Z6812 u68 68),Z1812,Z1812⟩,(R u127 Z2846 127),(R Z4276 u86 86)⟩,⟨⟨(R u79 Z648 79),Z5825,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z2002 u40 40) u47 47) u167 167),Z7008,(R (R (R Z2002 u40 40) u47 47) u167 167),(R (R (R Z2002 u40 40) u47 47) u167 167)⟩,(R u127 Z3056 127),Z4799⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6152 u44 44),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2240,(R (R Z7394 u83 83) u110 110),Z2240,Z2240⟩,(R u127 Z3263 127),Z5001⟩⟩,⟨⟨⟨Z247,(R Z5314 u86 86),Z247,Z247⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6670,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u49 Z2707 49),(R (R Z7844 u44 44) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3842⟩,⟨⟨(R Z485 u42 42),Z5550,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6861 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u104 (R u88 Z2901 88) 104),Z4388⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5970 u68 68),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z7035 u116 116),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R (R Z3121 u92 92) u116 116),Z4908⟩,⟨⟨(R u88 Z1218 88),(R Z6272 u83 83),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2319 u47 47) u173 173),(R Z7481 u44 44),(R (R Z2319 u47 47) u173 173),(R (R Z2319 u47 47) u173 173)⟩,Z3352,Z5050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5074 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1254,(R Z6288 u83 83),Z1254,Z1254⟩,⟨(R Z2345 u110 110),Z7595,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3373⟩,⟨⟨Z267,(R Z5327 u86 86),Z267,Z267⟩,⟨(R u30 Z1508 30),(R (R Z6680 u44 44) u116 116),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2719 49),(R (R Z7849 u110 110) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3849⟩,⟨⟨(R u106 Z492 106),Z5565,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1893,(R (R Z6877 u44 44) u68 68),Z1893,Z1893⟩,(R u49 Z2929 49),Z4413⟩,⟨⟨(R u15 Z735 15),(R Z5996 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,(R Z7066 u83 83),Z2083,Z2083⟩,(R u63 Z3138 63),Z4918⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5102,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,Z6410,Z1288,Z1288⟩,⟨(R u49 Z2515 49),(R Z7737 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3519⟩,⟨⟨(R u15 Z302 15),(R Z5355 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6716 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2768,Z4052⟩,⟨⟨(R u15 Z531 15),Z5630,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,(R Z2989 u42 42),Z4560⟩,⟨⟨(R u79 Z786 79),Z6062,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2170 106),Z7162,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u30 Z3197 30),Z4953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5130,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1343 28),(R Z6552 u44 44),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2543 49),(R Z7765 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3649⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R Z5415 u86 86),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,⟨Z1765,(R Z6747 u68 68),Z1765,Z1765⟩,(R Z2805 u86 86),Z4152⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z5766,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1957,Z6992,Z1957,Z1957⟩,Z3009,Z4749⟩,⟨⟨Z1025,(R Z6108 u83 83),Z1025,Z1025⟩,⟨(R (R (R Z2214 u44 44) u47 47) u171 171),(R Z7331 u83 83),(R (R (R Z2214 u44 44) u47 47) u171 171),(R (R (R Z2214 u44 44) u47 47) u171 171)⟩,(R u127 Z3251 127),Z4977⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5169,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z6620 u116 116),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u113 Z2632 113),(R Z7810 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3773⟩,⟨⟨(R u65 Z446 65),Z5506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,(R Z6840 u68 68),Z1818,Z1818⟩,Z2855,(R Z4312 u86 86)⟩,⟨⟨(R u79 Z660 79),Z5856,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2057 104),Z7015,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3068,Z4825⟩,⟨⟨Z1086,Z6164,Z1086,Z1086⟩,⟨Z2276,Z7422,Z2276,Z2276⟩,Z3317,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5079 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,Z6312,Z1260,Z1260⟩,⟨(R u48 Z2352 48),(R Z7619 u110 110),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3412⟩,⟨⟨Z273,(R Z5337 u86 86),Z273,Z273⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z6688 u44 44),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u113 Z2733 113),Z3976⟩,⟨⟨(R u106 Z498 106),Z5580,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1899,(R (R Z6881 u68 68) u116 116),Z1899,Z1899⟩,(R u113 Z2943 113),Z4423⟩,⟨⟨(R u79 Z744 79),(R (R Z6012 u44 44) u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2104 u42 42),Z7081,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3153 127),(R Z4938 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5107,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1295 30),(R Z6430 u44 44),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u113 Z2526 113),(R Z7743 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3555⟩,⟨⟨(R u15 Z320 15),(R Z5379 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6723 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2776,Z4076⟩,⟨⟨(R u79 Z545 79),Z5650,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1941,(R Z6924 u83 83),Z1941,Z1941⟩,(R u106 Z2994 106),Z4588⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6078,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2177 106),(R Z7166 u44 44),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3224 u110 110),Z4960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1390 u92 92),Z6562,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2549 49),(R Z7771 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3665⟩,⟨⟨(R u88 Z393 88),Z5429,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1796,(R (R Z6777 u68 68) u83 83),Z1796,Z1796⟩,(R u63 Z2814 63),Z4184⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z5791,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u104 Z1966 104),(R Z6998 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u63 Z3024 63),Z4756⟩,⟨⟨Z1049,Z6130,Z1049,Z1049⟩,⟨Z2223,(R (R Z7359 u83 83) u116 116),Z2223,Z2223⟩,(R u127 Z3255 127),Z4982⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5182,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1490,(R Z6654 u44 44),Z1490,Z1490⟩,⟨Z2658,Z7817,Z2658,Z2658⟩,Z3797⟩,⟨⟨(R u65 Z452 65),Z5512,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1834,(R Z6847 u68 68),Z1834,Z1834⟩,(R (R (R (R Z2883 u24 24) u40 40) u64 64) u184 184),Z4336⟩,⟨⟨(R u30 Z690 30),Z5872,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u104 Z2063 104),(R (R Z7028 u44 44) u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u28 Z3086 28),Z4848⟩,⟨⟨(R (R (R Z1153 u24 24) u31 31) u151 151),(R Z6236 u83 83),(R (R (R Z1153 u24 24) u31 31) u151 151),(R (R (R Z1153 u24 24) u31 31) u151 151)⟩,⟨(R u106 Z2284 106),(R Z7450 u116 116),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3323,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5085 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1267,(R Z6330 u44 44),Z1267,Z1267⟩,⟨(R u48 Z2364 48),(R (R Z7624 u44 44) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3420⟩,⟨⟨Z284,(R Z5342 u86 86),Z284,Z284⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z6702 u116 116),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R u113 Z2744 113),Z3996⟩,⟨⟨Z502,Z5595,Z502,Z502⟩,⟨Z1918,Z6888,Z1918,Z1918⟩,(R u113 Z2956 113),Z4440⟩,⟨⟨(R u79 Z748 79),(R Z6024 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2110 106),(R Z7133 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3164 127),(R Z4943 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5115,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1304 28),(R Z6440 u116 116),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u113 Z2531 113),Z7747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R u79 Z340 79),(R Z5388 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1733 u42 42),(R (R Z6728 u68 68) u116 116),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2781,Z4120⟩,⟨⟨(R u79 Z556 79),Z5679,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1946 u40 40) u166 166),(R Z6931 u83 83),(R (R Z1946 u40 40) u166 166),(R (R Z1946 u40 40) u166 166)⟩,(R u106 Z3001 106),Z4640⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z6086 u110 110),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7170 u116 116),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R (R Z3228 u94 94) u110 110),Z4966⟩⟩,⟨⟨⟨Z154,Z5156,Z154,Z154⟩,⟨(R u28 Z1398 28),Z6572,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u113 Z2575 113),(R Z7789 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3697⟩,⟨⟨(R u1 Z414 1),Z5437,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1800,(R (R Z6788 u44 44) u68 68),Z1800,Z1800⟩,(R u127 Z2834 127),(R Z4263 u86 86)⟩,⟨⟨(R u79 Z645 79),Z5814,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1989,(R Z7005 u110 110),Z1989,Z1989⟩,(R u127 Z3049 127),(R Z4786 u86 86)⟩,⟨⟨Z1069,Z6146,Z1069,Z1069⟩,⟨Z2236,(R (R Z7365 u44 44) u83 83),Z2236,Z2236⟩,(R u127 Z3259 127),Z4989⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5191,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1496 u94 94),(R Z6664 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2671 u20 20),(R Z7840 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3813⟩,⟨⟨(R Z482 u42 42),Z5531,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1846,(R (R Z6852 u68 68) u110 110),Z1846,Z1846⟩,(R u88 Z2889 88),Z4372⟩,⟨⟨Z708,(R Z5960 u68 68),Z708,Z708⟩,⟨(R u104 Z2072 104),(R Z7032 u110 110),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z3118 u116 116),(R Z4905 u86 86)⟩,⟨⟨(R Z1181 u83 83),(R Z6256 u83 83),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2303,(R Z7476 u116 116),Z2303,Z2303⟩,Z3327,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5093,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1283 u81 81),(R Z6340 u116 116),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u49 Z2509 49),(R Z7630 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3503⟩,⟨⟨(R Z296 u86 86),(R Z5350 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6710,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2756,Z4020⟩,⟨⟨Z512,Z5615,Z512,Z512⟩,⟨Z1923,(R Z6896 u44 44),Z1923,Z1923⟩,Z2978,Z4484⟩,⟨⟨(R u79 Z752 79),Z6032,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2135,(R Z7142 u116 116),Z2135,Z2135⟩,Z3177,(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5125,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1324,Z6538,Z1324,Z1324⟩,⟨(R u113 Z2537 113),(R Z7761 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩,⟨⟨(R u79 Z346 79),(R Z5396 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u106 Z1749 106),(R Z6739 u68 68),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2796,Z4132⟩,⟨⟨(R u28 Z579 28),Z5756,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u104 Z1951 104),Z6961,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u106 Z3005 106),Z4733⟩,⟨⟨(R Z938 u20 20),Z6096,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z7302 u44 44) u83 83),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),Z4971⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5162,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6608,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u49 Z2596 49),(R Z7794 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3706⟩,⟨⟨(R u65 Z434 65),Z5471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1813,(R (R Z6813 u44 44) u68 68),Z1813,Z1813⟩,(R u127 Z2847 127),(R Z4284 u86 86)⟩,⟨⟨(R u79 Z656 79),Z5827,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2004 104),(R Z7011 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3057 127),Z4816⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6156 u110 110),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2241,(R (R Z7395 u83 83) u116 116),Z2241,Z2241⟩,(R u127 Z3291 127),Z5012⟩⟩,⟨⟨⟨Z250,(R Z5317 u86 86),Z250,Z250⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6672,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u49 Z2712 49),(R (R Z7845 u44 44) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3843⟩,⟨⟨Z486,Z5554,Z486,Z486⟩,⟨Z1871,(R Z6862 u68 68),Z1871,Z1871⟩,(R u104 (R u88 Z2905 88) 104),Z4392⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5978 u68 68),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u104 Z2079 104),Z7036,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R (R Z3122 u92 92) u116 116),Z4911⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z6276 u44 44) u83 83),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2341,(R Z7487 u116 116),Z2341,Z2341⟩,Z3355,Z5054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5075 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1256,(R Z6290 u83 83),Z1256,Z1256⟩,⟨Z2347,Z7596,Z2347,Z2347⟩,Z3376⟩,⟨⟨Z270,(R Z5328 u86 86),Z270,Z270⟩,⟨(R u30 Z1509 30),(R Z6682 u44 44),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2727 113),(R (R Z7850 u110 110) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3854⟩,⟨⟨(R u106 Z495 106),Z5575,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1894,(R (R (R Z6878 u68 68) u110 110) u116 116),Z1894,Z1894⟩,(R u49 Z2932 49),Z4415⟩,⟨⟨(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),(R Z6000 u68 68),(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z2095,(R Z7067 u83 83),Z2095,Z2095⟩,(R u63 Z3139 63),Z4919⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5103,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1291 28),Z6412,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u49 Z2518 49),(R Z7738 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3524⟩,⟨⟨(R u15 Z305 15),(R Z5360 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6718 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2769,(R Z4057 u86 86)⟩,⟨⟨(R u79 Z539 79),Z5631,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1932,(R Z6919 u83 83),Z1932,Z1932⟩,(R Z2990 u42 42),Z4572⟩,⟨⟨(R u79 Z789 79),Z6064,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z2171 106),(R (R Z7163 u44 44) u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3198 u64 64) u190 190),Z4954⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5135,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1350 28),(R Z6556 u110 110),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u49 Z2544 49),(R Z7766 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3651⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R Z5416 u86 86),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,⟨Z1770,(R (R Z6771 u68 68) u83 83),Z1770,Z1770⟩,Z2806,Z4160⟩,⟨⟨(R Z613 u68 68),Z5782,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1960,Z6993,Z1960,Z1960⟩,(R u106 Z3010 106),Z4750⟩,⟨⟨Z1044,Z6110,Z1044,Z1044⟩,⟨(R (R Z2215 u47 47) u171 171),(R Z7354 u83 83),(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,(R u127 Z3252 127),Z4978⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5171,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,Z6622,Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R (R Z7812 u110 110) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3793⟩,⟨⟨(R u65 Z447 65),Z5507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1821,(R (R Z6843 u44 44) u68 68),Z1821,Z1821⟩,Z2859,Z4316⟩,⟨⟨Z671,Z5860,Z671,Z671⟩,⟨(R u104 Z2059 104),(R Z7024 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3071,Z4836⟩,⟨⟨(R u30 Z1096 30),Z6166,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2278,Z7444,Z2278,Z2278⟩,Z3318,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5080 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1262,Z6316,Z1262,Z1262⟩,⟨Z2358,(R Z7620 u116 116),Z2358,Z2358⟩,Z3413⟩,⟨⟨Z275,(R Z5338 u86 86),Z275,Z275⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z6692 u110 110) u116 116),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u113 Z2738 113),Z3980⟩,⟨⟨Z499,Z5584,Z499,Z499⟩,⟨Z1905,(R (R Z6882 u68 68) u116 116),Z1905,Z1905⟩,(R u113 Z2946 113),Z4424⟩,⟨⟨(R u79 Z745 79),(R (R Z6016 u68 68) u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2105 u42 42),Z7106,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3154 127),(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5112,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1298,(R Z6432 u44 44),Z1298,Z1298⟩,⟨(R u113 Z2527 113),(R Z7744 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3559⟩,⟨⟨(R u79 Z328 79),(R Z5380 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6725 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2777,Z4084⟩,⟨⟨(R u79 Z550 79),Z5651,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1942,(R (R Z6927 u44 44) u83 83),Z1942,Z1942⟩,Z2995,Z4617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6080,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2178 106),(R (R Z7167 u110 110) u116 116),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3225 u94 94),Z4963⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z5152,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1392 u83 83) u92 92),Z6564,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2572 113),(R Z7782 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3666⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5430,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1797,(R (R Z6778 u68 68) u83 83),Z1797,Z1797⟩,(R u63 Z2815 63),Z4188⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z5802,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1969,Z6999,Z1969,Z1969⟩,(R u63 Z3025 63),Z4766⟩,⟨⟨Z1063,Z6132,Z1063,Z1063⟩,⟨Z2224,(R Z7360 u83 83),Z2224,Z2224⟩,(R u127 Z3256 127),Z4983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5185,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1491,(R Z6656 u44 44),Z1491,Z1491⟩,⟨Z2664,(R (R Z7834 u44 44) u116 116),Z2664,Z2664⟩,Z3799⟩,⟨⟨Z459,Z5519,Z459,Z459⟩,⟨(R (R (R Z1839 u40 40) u44 44) u164 164),(R Z6848 u68 68),(R (R (R Z1839 u40 40) u44 44) u164 164),(R (R (R Z1839 u40 40) u44 44) u164 164)⟩,(R (R (R (R Z2884 u24 24) u40 40) u64 64) u184 184),Z4340⟩,⟨⟨(R u30 Z691 30),(R Z5954 u68 68),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u104 Z2066 104),(R Z7029 u44 44),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R (R (R Z3092 u44 44) u64 64) u188 188),Z4866⟩,⟨⟨(R (R (R Z1154 u24 24) u31 31) u151 151),(R Z6242 u83 83),(R (R (R Z1154 u24 24) u31 31) u151 151),(R (R (R Z1154 u24 24) u31 31) u151 151)⟩,⟨(R Z2293 u112 112),Z7451,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3324,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5086 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1268,(R Z6332 u44 44),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7625 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨Z288,(R Z5343 u86 86),Z288,Z288⟩,⟨(R u30 Z1517 30),(R Z6704 u116 116),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u113 Z2745 113),Z4000⟩,⟨⟨(R u106 Z503 106),Z5596,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1919,Z6891,Z1919,Z1919⟩,(R u113 Z2958 113),Z4460⟩,⟨⟨(R u79 Z749 79),(R Z6026 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2112 106),(R Z7134 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3165 127),(R Z4944 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5117,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1307 30),Z6442,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u113 Z2532 113),Z7757,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3632⟩,⟨⟨(R u79 Z341 79),(R Z5389 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1735,(R Z6729 u68 68),Z1735,Z1735⟩,Z2787,(R Z4125 u86 86)⟩,⟨⟨(R u79 Z557 79),Z5686,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1947 u40 40) u166 166),Z6936,(R (R Z1947 u40 40) u166 166),(R (R Z1947 u40 40) u166 166)⟩,Z3002,Z4701⟩,⟨⟨Z934,(R Z6088 u110 110),Z934,Z934⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7171 u116 116),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R Z3229 u94 94) u110 110),Z4967⟩⟩,⟨⟨⟨Z159,Z5157,Z159,Z159⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z6584 u44 44),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7791 u110 110) u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3701⟩,⟨⟨(R u1 Z415 1),Z5441,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1808,(R (R Z6790 u68 68) u116 116),Z1808,Z1808⟩,(R u127 Z2837 127),(R Z4264 u86 86)⟩,⟨⟨(R u79 Z646 79),Z5815,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1999 u40 40) u47 47) u167 167),(R Z7006 u116 116),(R (R (R Z1999 u40 40) u47 47) u167 167),(R (R (R Z1999 u40 40) u47 47) u167 167)⟩,(R u127 Z3050 127),(R Z4797 u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6148,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2237,(R (R Z7390 u44 44) u83 83),Z2237,Z2237⟩,(R u127 Z3260 127),Z4990⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1497 u94 94),Z6666,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2700,Z7842,Z2700,Z2700⟩,Z3814⟩,⟨⟨(R Z483 u42 42),Z5548,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u104 Z1849 104),(R Z6854 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u104 (R u88 Z2895 88) 104),Z4376⟩,⟨⟨(R Z718 u94 94),(R (R Z5966 u68 68) u83 83),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z2075 104),(R Z7033 u110 110),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R (R Z3119 u92 92) u116 116),Z4906⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6260 u83 83),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2317 u47 47) u173 173),(R (R Z7479 u44 44) u110 110),(R (R Z2317 u47 47) u173 173),(R (R Z2317 u47 47) u173 173)⟩,Z3328,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1285 u81 81),Z6342,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u49 Z2510 49),(R Z7631 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3505⟩,⟨⟨(R Z297 u86 86),(R Z5351 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6712,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2765,Z4028⟩,⟨⟨(R u15 Z519 15),Z5616,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1924,(R Z6897 u110 110),Z1924,Z1924⟩,(R Z2986 u42 42),Z4492⟩,⟨⟨(R u79 Z753 79),(R Z6038 u83 83),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2164 106),Z7143,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3194,(R Z4950 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5126,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1334 82),Z6540,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7762 u44 44),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3639⟩,⟨⟨Z353,(R Z5406 u86 86),Z353,Z353⟩,⟨(R u106 Z1752 106),(R (R Z6744 u68 68) u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2801 u86 86),Z4136⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z5759,(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R u104 Z1953 104),(R Z6968 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3006,(R Z4735 u86 86)⟩,⟨⟨(R Z940 u20 20),Z6098,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,(R (R Z7304 u83 83) u116 116),Z2189,Z2189⟩,(R u127 Z3248 127),Z4973⟩⟩,⟨⟨⟨Z194,Z5163,Z194,Z194⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z6610 u44 44),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u49 Z2597 49),(R Z7795 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3756⟩,⟨⟨(R u65 Z437 65),Z5472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1814,(R (R Z6815 u68 68) u116 116),Z1814,Z1814⟩,(R u127 Z2849 127),(R Z4292 u86 86)⟩,⟨⟨(R u79 Z657 79),Z5835,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2006 104),(R Z7012 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3061 127),Z4817⟩,⟨⟨(R Z1075 u81 81),(R Z6158 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2270 106),(R Z7397 u83 83),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u127 Z3292 127),Z5013⟩⟩,⟨⟨⟨Z261,(R Z5319 u86 86),Z261,Z261⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z6674 u44 44) u110 110),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u49 Z2713 49),(R (R Z7846 u44 44) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3845⟩,⟨⟨Z488,Z5557,Z488,Z488⟩,⟨Z1873,(R Z6873 u68 68),Z1873,Z1873⟩,Z2912,Z4400⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z5980 u68 68),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z7058 u83 83),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R (R Z3123 u92 92) u116 116),Z4912⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z6280 u83 83) u110 110),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2342 u110 110),(R Z7592 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3357,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5076 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1257,(R Z6292 u83 83),Z1257,Z1257⟩,⟨(R u48 Z2350 48),Z7606,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3378⟩,⟨⟨Z271,(R Z5330 u86 86),Z271,Z271⟩,⟨(R u30 Z1510 30),(R Z6684 u44 44),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2731 113),(R Z7851 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3866⟩,⟨⟨Z496,Z5576,Z496,Z496⟩,⟨Z1896,(R (R Z6879 u68 68) u110 110),Z1896,Z1896⟩,(R Z2935 u185 185),Z4416⟩,⟨⟨(R u79 Z742 79),(R Z6008 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2096,Z7072,Z2096,Z2096⟩,(R u127 Z3151 127),Z4920⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5105,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u28 Z1292 28),Z6420,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u49 Z2524 49),Z7739,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩,⟨⟨(R u15 Z308 15),(R Z5361 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6721 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2773,(R Z4060 u86 86)⟩,⟨⟨(R u79 Z543 79),Z5640,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1933,(R Z6922 u83 83),Z1933,Z1933⟩,(R Z2991 u42 42),Z4580⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z6068,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u106 Z2172 106),(R (R Z7164 u44 44) u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3208,Z4956⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5136,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6558 u116 116),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2546 49),(R Z7767 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661⟩,⟨⟨(R u88 Z382 88),(R Z5417 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1783,(R (R (R Z6774 u44 44) u68 68) u83 83),Z1783,Z1783⟩,(R u63 Z2808 63),Z4169⟩,⟨⟨(R Z614 u92 92),Z5786,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u104 Z1962 104),(R Z6996 u44 44),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3013,(R Z4752 u86 86)⟩,⟨⟨Z1046,Z6112,Z1046,Z1046⟩,⟨Z2217,(R (R Z7357 u44 44) u83 83),Z2217,Z2217⟩,(R u127 Z3253 127),Z4979⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1452 30),Z6624,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7813 u110 110),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3794⟩,⟨⟨(R u65 Z449 65),Z5508,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1822,(R (R Z6844 u68 68) u110 110),Z1822,Z1822⟩,Z2860,Z4320⟩,⟨⟨(R u30 Z688 30),Z5861,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u104 Z2060 104),Z7026,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z3073,Z4837⟩,⟨⟨(R (R (R Z1099 u18 18) u24 24) u150 150),Z6168,(R (R (R Z1099 u18 18) u24 24) u150 150),(R (R (R Z1099 u18 18) u24 24) u150 150)⟩,⟨(R u106 Z2282 106),Z7445,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3319,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5082 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1264,Z6326,Z1264,Z1264⟩,⟨(R u48 Z2362 48),Z7621,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3417⟩,⟨⟨Z277,(R Z5339 u86 86),Z277,Z277⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z6696 u110 110),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,(R u113 Z2739 113),(R Z3988 u86 86)⟩,⟨⟨(R u106 Z500 106),Z5585,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1906,(R Z6883 u68 68),Z1906,Z1906⟩,(R u113 Z2947 113),Z4432⟩,⟨⟨(R u79 Z746 79),(R (R Z6020 u68 68) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2107 u42 42),Z7128,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3162 127),(R Z4940 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5113,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R Z6436 u110 110),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u113 Z2528 113),(R Z7745 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3560⟩,⟨⟨(R u79 Z331 79),(R Z5381 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6726 u44 44) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2778,Z4112⟩,⟨⟨(R u79 Z551 79),Z5652,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1943,(R (R Z6929 u83 83) u116 116),Z1943,Z1943⟩,(R u106 Z2997 106),Z4620⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z6082 u44 44),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u106 Z2182 106),(R Z7168 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3226 u94 94) u110 110),Z4964⟩⟩,⟨⟨⟨Z150,Z5154,Z150,Z150⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6566,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u113 Z2573 113),(R (R Z7787 u44 44) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3668⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5431,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1798,(R Z6783 u68 68),Z1798,Z1798⟩,(R u63 Z2820 63),(R Z4256 u86 86)⟩,⟨⟨(R u15 Z622 15),Z5809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1975 u110 110),Z7000,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u63 Z3037 63),Z4767⟩,⟨⟨Z1064,Z6136,Z1064,Z1064⟩,⟨Z2230,(R Z7361 u83 83),Z2230,Z2230⟩,(R u127 Z3257 127),Z4986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1494 u94 94),(R Z6660 u110 110),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2669 u20 20),(R Z7836 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3800⟩,⟨⟨Z471,Z5520,Z471,Z471⟩,⟨(R (R (R Z1840 u40 40) u44 44) u164 164),(R Z6850 u68 68),(R (R (R Z1840 u40 40) u44 44) u164 164),(R (R (R Z1840 u40 40) u44 44) u164 164)⟩,(R (R (R (R Z2885 u24 24) u40 40) u64 64) u184 184),Z4352⟩,⟨⟨(R (R Z693 u16 16) u142 142),(R Z5956 u68 68),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨(R u104 Z2068 104),(R Z7030 u44 44),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3100,Z4867⟩,⟨⟨(R u88 Z1158 88),(R Z6244 u83 83),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2295,Z7452,Z2295,Z2295⟩,Z3325,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5087 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1274,(R Z6336 u110 110),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7627 u110 110) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500⟩,⟨⟨Z291,(R Z5344 u86 86),Z291,Z291⟩,⟨(R u30 Z1518 30),(R Z6706 u116 116),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2750,Z4004⟩,⟨⟨(R u106 Z504 106),Z5597,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1920,Z6892,Z1920,Z1920⟩,Z2961,Z4468⟩,⟨⟨(R u79 Z750 79),(R Z6028 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2113 106),Z7135,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3166 127),(R Z4946 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1322 82),Z6444,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u113 Z2534 113),(R (R Z7759 u44 44) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3633⟩,⟨⟨(R u79 Z343 79),(R Z5394 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1736 u42 42),(R Z6730 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2790,(R Z4127 u86 86)⟩,⟨⟨Z562,Z5701,Z562,Z562⟩,⟨(R (R Z1948 u40 40) u166 166),(R Z6941 u44 44),(R (R Z1948 u40 40) u166 166),(R (R Z1948 u40 40) u166 166)⟩,(R u106 Z3003 106),Z4728⟩,⟨⟨Z936,(R Z6090 u116 116),Z936,Z936⟩,⟨(R u106 Z2186 106),Z7172,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u63 Z3238 63),Z4969⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5159,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z6592 u116 116),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7792 u110 110),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3703⟩,⟨⟨(R u1 Z426 1),Z5442,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1809,(R Z6792 u68 68),Z1809,Z1809⟩,(R u127 Z2840 127),(R Z4268 u86 86)⟩,⟨⟨(R u79 Z647 79),Z5816,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z2001 u40 40) u47 47) u167 167),Z7007,(R (R (R Z2001 u40 40) u47 47) u167 167),(R (R (R Z2001 u40 40) u47 47) u167 167)⟩,(R u127 Z3051 127),(R Z4798 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6150 u44 44),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2238,(R (R Z7391 u44 44) u83 83),Z2238,Z2238⟩,(R u127 Z3261 127),Z5000⟩⟩,⟨⟨⟨Z244,(R Z5313 u86 86),Z244,Z244⟩,⟨Z1499,Z6668,Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3823⟩,⟨⟨(R Z484 u42 42),Z5549,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u104 Z1855 104),(R Z6855 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u88 Z2900 88),Z4384⟩,⟨⟨(R Z719 u110 110),(R (R Z5968 u68 68) u83 83),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z7034 u116 116),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,(R Z3120 u92 92),Z4907⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z6264 u83 83),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2318 u47 47) u173 173),(R (R Z7480 u44 44) u116 116),(R (R Z2318 u47 47) u173 173),(R (R Z2318 u47 47) u173 173)⟩,Z3351,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1286 u81 81),Z6344,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u49 Z2511 49),Z7632,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3506⟩,⟨⟨(R Z299 u86 86),(R Z5353 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6713 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2766,Z4032⟩,⟨⟨(R u15 Z524 15),Z5623,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1929,(R Z6898 u116 116),Z1929,Z1929⟩,Z2987,Z4504⟩,⟨⟨(R u79 Z757 79),(R Z6040 u83 83),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2165 106),(R Z7147 u44 44),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u30 Z3195 30),(R Z4951 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5128,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6546,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2541,(R (R Z7763 u110 110) u116 116),Z2541,Z2541⟩,Z3641⟩,⟨⟨Z354,(R Z5407 u86 86),Z354,Z354⟩,⟨(R u106 Z1753 106),(R (R Z6745 u68 68) u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2802 u86 86),Z4140⟩,⟨⟨Z595,Z5760,Z595,Z595⟩,⟨(R u104 Z1954 104),Z6969,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u106 Z3007 106),Z4737⟩,⟨⟨(R Z941 u20 20),Z6100,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2203,(R Z7306 u83 83),Z2203,Z2203⟩,(R u127 Z3249 127),Z4974⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5164,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1410 28),(R Z6612 u44 44),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2598 49),(R (R Z7808 u44 44) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3765⟩,⟨⟨(R u65 Z440 65),Z5486,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1815,(R Z6816 u68 68),Z1815,Z1815⟩,(R u127 Z2850 127),(R Z4304 u86 86)⟩,⟨⟨(R u79 Z658 79),Z5836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2010 104),(R Z7013 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3062 127),Z4818⟩,⟨⟨(R u30 Z1084 30),(R Z6160 u116 116),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u106 Z2271 106),Z7417,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u127 Z3295 127),Z5018⟩⟩,⟨⟨⟨Z262,(R Z5325 u86 86),Z262,Z262⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z6676 u44 44) u110 110),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u49 Z2717 49),(R (R Z7847 u44 44) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3847⟩,⟨⟨(R u106 Z489 106),Z5558,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1875,(R (R (R Z6875 u44 44) u68 68) u116 116),Z1875,Z1875⟩,(R u49 Z2920 49),Z4404⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z5990 u68 68),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z7063 u44 44) u83 83),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u63 Z3127 63),Z4913⟩,⟨⟨Z1235,(R (R Z6282 u83 83) u116 116),Z1235,Z1235⟩,⟨(R Z2343 u110 110),(R Z7593 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3359,Z5056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22885 ok22885)
