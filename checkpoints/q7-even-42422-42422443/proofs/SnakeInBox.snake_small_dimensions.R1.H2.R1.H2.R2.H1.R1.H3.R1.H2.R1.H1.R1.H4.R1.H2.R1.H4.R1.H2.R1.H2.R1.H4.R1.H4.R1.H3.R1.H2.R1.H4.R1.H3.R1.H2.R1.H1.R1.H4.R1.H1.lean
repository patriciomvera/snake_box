import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s34240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 127550328864804) (lf 57349)) (node (lf 57727112241189) (lf 1008892084880736284) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174932169) (lf 9127583780) (lf 16174932169) (lf 16174932169)) (node (lf 16443662547) (lf 127556167467096) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 3539315) (lf 9002893911361545863218) (lf 5033271307)) (node (lf 11363716797751741415444) (lf 1117002666804314152) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 67626072694859) (lf 122610311200780) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 91268592631846) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810733704834072708) (lf 138546787147816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67623924949035) (lf 119858847760436) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 14966161444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 828743699054886924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 14631329882) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 8265069196502723313736) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 1044940129259290680) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 828743701202665492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138823) (lf 3342675) (lf 7748434242956652068902) (lf 1138823)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 111063493312586) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114419) (lf 1099005860212703327) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 3375485) (lf 882806687940509752) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 1117015860944044072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1004403881905946644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 891810591881609266) (lf 16980599019) (lf 16980599019))) (node (node (lf 5973155861) (lf 1080962877555081268) (lf 5973155861) (lf 5973155861)) (node (lf 2072769) (lf 9298023804341949300790) (lf 2072769) (lf 2072769)) (node (lf 7315726437) (lf 105014501244966) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 1098969576328445964) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 123159127523406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 1044942878508122180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 1044916484659019796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 9002893904764476096550) (lf 4630814725)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 9127690335) (lf 16443285653) (lf 16443285653)) (node (lf 7986896983) (lf 134149546344460) (lf 7986896983) (lf 7986896983))) (node (node (lf 149535729000460) (lf 819744752043212816) (lf 9003056044246666379320) (lf 149535729000460)) (node (lf 35737953558581) (lf 9298023799943902789678) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1044916484390510612) (lf 14832853149) (lf 14832853149)) (node (lf 16980599029) (lf 891820487486259268) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 963872585778118714) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 7896107289032050409536) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 122609103093802) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 1099005860212703244) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 136355548954736) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823)) (node (lf 3408183) (lf 107756703268900) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 1098979471933243434) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 12214255656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 122607492284428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621122665) (lf 101164197019684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 13087506460) (lf 1044956066809086040) (lf 12013723795)) (node (lf 4362543145) (lf 7084369478396991160372) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517664) (lf 122608700391460) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909407) (lf 1098989368880562250) (lf 909407) (lf 909407))) (node (node (lf 14832378013) (lf 1008911876090257472) (lf 14832378013) (lf 14832378013)) (node (lf 1630403) (lf 8855401031261475225664) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 122607492595762) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 747678909252026388) (lf 3277077) (lf 3277077))) (node (node (lf 56627600613383) (lf 119856431841296) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398212802) (lf 9150666047623862812768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952553) (lf 122609103372362) (lf 17248952553) (lf 17248952553)) (node (lf 3473729) (lf 990893079265738788) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 1098999263142838308) (lf 90119)) (node (lf 1333122667058085924) (lf 95667980976156) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16175079625) (lf 14966390826) (lf 16175079625) (lf 16175079625)) (node (lf 16846315731) (lf 14966161496) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 3277173) (lf 9002956961756329164850) (lf 13624369291)) (node (lf 12148170901) (lf 14630469672) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825607806998102042) (lf 134153237331980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315284664) (lf 1098969577671262246) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659591) (lf 1008913530592428078) (lf 5838659591) (lf 5838659591)) (node (lf 12550824091) (lf 138550545711156) (lf 12550824091) (lf 12550824091)) (node (lf 1876163) (lf 122606686912550) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 97859890610188) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 16107724912) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 9150548940839411433544) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465800) (lf 891820484734795844) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178789) (lf 882786896731209748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3211609) (lf 801732000385220646) (lf 1204363)) (node (lf 16040452263) (lf 8043681221830785957916) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 115457848500306) (lf 16309248211) (lf 16309248211)) (node (lf 16980582645) (lf 9127100428) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 3473789) (lf 9002893914660080746552) (lf 5301985295)) (node (lf 135802102669491) (lf 1135043453861691432) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 891794096455729172) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1044932979212484658) (lf 16846250203) (lf 16846250203))) (node (node (lf 1261056277933637652) (lf 864791194952532022) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980025501) (lf 123157516910646) (lf 16980025501) (lf 16980025501)) (node (lf 7852630117) (lf 105014501408806) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 882806686598234124) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 794657) (lf 1135024766928781398) (lf 794657) (lf 794657)) (node (lf 48933166964805) (lf 119861129461846) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868452) (lf 107759388057668) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326251) (lf 801731996492808228) (lf 3326251) (lf 3326251)))) (node (node (node (lf 107762072748165) (lf 3375457) (lf 1098969576328855590) (lf 107762072748165)) (node (lf 63225878454323) (lf 864786790262095912) (lf 63225878454323) (lf 63225878454323)) (node (lf 134154513055892) (lf 134149546344543) (lf 134154513055892) (lf 134154513055892)) (node (lf 113038991888536552793096246) (lf 801722106659618836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1319057) (lf 13087408144) (lf 1044942872669519940) (lf 1319057)) (node (lf 35737953558569) (lf 113261375242286) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 107761267212356) (lf 16980549853) (lf 16980549853))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865320480) (lf 9298059838636526469184) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7986798631) (lf 120952655151146) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 828743699055018004) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 9664004112) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 8265105228598277226574) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 122608834936902) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 134148203560996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 1044950569250865194) (lf 13356032135)) (node (lf 31339638579221) (lf 12482723880) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 107758515421196) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 115457848393764) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 1008892084880957468) (lf 1044956067077619804) (lf 14161436819)) (node (lf 94300641436780481776877608) (lf 7379562419573154644020) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 17248821469) (lf 122609103093796) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 120955406614616) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 1135012670153392192) (lf 270359) (lf 270359)) (node (lf 1459221259681833026) (lf 9298167925027583557696) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66528037642281) (lf 1044957721042681906) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408153) (lf 990873288056324116) (lf 3408153) (lf 3408153))) (node (node (lf 88859811120685952419553314) (lf 138548129792016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 122605479125012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 115455096979538) (lf 1990771) (lf 1990771)) (node (lf 3178821) (lf 891820483057057828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 801731996492840998) (lf 155659)) (node (lf 58827831894059) (lf 7084369465202851627036) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955221397648) (lf 105015709597752) (lf 131955221397648) (lf 131955221397648)) (node (lf 2007157) (lf 1044956066809110620) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 3277175) (lf 1098976173398622258) (lf 9887580933094851559428)) (node (lf 16443187381) (lf 16912449576) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 122605478903828) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 108860778528810) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 9298122882434240004148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 1004403883113906214) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 127550328438796) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 16913031292) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8855446071655795523656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3359067) (lf 828753596807315494) (lf 1597587)) (node (lf 1974447) (lf 9298059818845317169180) (lf 1974447) (lf 1974447)) (node (lf 16443482323) (lf 9127583832) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 107761266884620) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 3383707) (lf 909828287046959160) (lf 11745222791)) (node (lf 135801968418983) (lf 8264952088618760306734) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 945837291984273428) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 891813890416492600) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 105565599039546) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1099000915765919782) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1044936275599491084) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 1080987068958376032) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281687620) (lf 138552827412566) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 945847186716147748) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 828760191729549354) (lf 2617434119)) (node (lf 92487031319405306755432466) (lf 1008901980485435432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254355) (lf 122605478772748) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130743) (lf 909808497716707348) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 1008913528579162128) (lf 9003056050843736145988) (lf 5570207763)) (node (lf 66524279136297) (lf 136351119769646) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 6375686180) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 990900778800218182) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 900825483422752832) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581217) (lf 123158187999296) (lf 1581217) (lf 1581217)) (node (lf 15638257863) (lf 134155384815658) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 81371108507668) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927599102173218) (lf 100065222246416) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12175328519692063694914) (lf 9150666037728258162766) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440955) (lf 990889780730806308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3342701) (lf 828760193877082162) (lf 900799099506311300)) (node (lf 64324987412501) (lf 1008911876090232872) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901719) (lf 111057050353676) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 9127690276) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3556941843) (lf 105557613084712) (lf 3556941843) (lf 3556941843)) (node (lf 105565532897460) (lf 9150449850652492824628) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 6376063012) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 1044956068956667996) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1008916278633300040) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 113263120072776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108807751488355205487820840) (lf 882806688410271800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522841) (lf 7231925398996240449556) (lf 3522841) (lf 3522841))) (node (node (lf 100617059360903) (lf 9298275985030361579536) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893198023) (lf 127558314950719) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 1044950569250971730) (lf 7986896979) (lf 7986896979)) (node (lf 3293509) (lf 990899676335603748) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1044926379994726438) (lf 1138821)) (node (lf 10994736881380117200906) (lf 105563585773596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 122608700948548) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094371930116) (lf 3506553) (lf 1098976173398786098) (lf 1206980094371930116)) (node (lf 1499191) (lf 1135024762163740712) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 81370236141588) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 9127690282) (lf 8255332443) (lf 8255332443))) (node (node (lf 3825393685) (lf 963877534721294388) (lf 3825393685) (lf 3825393685)) (node (lf 2072763) (lf 102266795671606) (lf 2072763) (lf 2072763)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 882796790993436684) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 1080977171206242382) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 9298239987019668127816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 107758515585092) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 1044916484390453268) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 7748515307749944885286) (lf 2483134469)) (node (lf 1581201) (lf 123155772080156) (lf 1581201) (lf 1581201)) (node (lf 16443400341) (lf 127556167729256) (lf 16443400341) (lf 16443400341)) (node (lf 8121147507) (lf 9127526412) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187857) (lf 3539327) (lf 101162318233656) (lf 1187857)) (node (lf 9076653869361651925142) (lf 102266258800686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 122605479329812) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 990893082218823736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 119859250413626) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 107764957872170) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 1044950569250865164) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 1135030262339436640) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 138553095848026) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347)) (node (lf 3375413) (lf 91266713174052) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 909828284765110314) (lf 9597689991)) (node (lf 133603213631667) (lf 12080021544) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 105014500835340) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1098959682066612244) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 1044946171472969802) (lf 10134659219)) (node (lf 66524816023605) (lf 8265105211006091182126) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 105015708942372) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 945866981549686858) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 13087801408) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 8265069192104676802624) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 6789149498030877360148) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 8265042144118633463824) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200706664) (lf 1004423676739420234) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3350935) (lf 891813885987192868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3457393) (lf 9002839868166017318962) (lf 1138699)) (node (lf 64324987297813) (lf 13422362664) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 12818513932) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 828753600028540966) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147925139) (lf 1597480) (lf 12147925139) (lf 12147925139)) (node (lf 136352328261814) (lf 8265042163909842763828) (lf 136352328261814) (lf 136352328261814)) (node (lf 942183) (lf 127556167467044) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 134149546344556) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 13826023502) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 131954818023496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1004418177973239864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583015338118) (lf 900805692213231644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165199) (lf 105013293678612) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347)) (node (lf 3260743) (lf 108858899480612) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7248478244) (lf 90117)) (node (lf 57728185999399) (lf 1116978477548240924) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181585) (lf 14966390820) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 127558314950744) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 3178869) (lf 9002902918560800620594) (lf 2885804043)) (node (lf 12416622771) (lf 1135017065582231592) (lf 12416622771) (lf 12416622771)) (node (lf 50033349713947) (lf 127550328922124) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185273) (lf 990883186614173734) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 123157382692916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 134148203995172) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 882786895388639244) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 15033720928) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 9150512912042392404040) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 122607895412792) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 8560117993903508357140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204359) (lf 3359063) (lf 801731999043043366) (lf 1204359)) (node (lf 11142328850567594852366) (lf 109961632350236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 111059801989194) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 134148204101727) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 3391869) (lf 8117450199120411656248) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1135030259721961512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 882810540257738772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 945853787410153522) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038684136980500) (lf 1080971125033140276) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 16980123805) (lf 8265042165009354391606) (lf 16980123805) (lf 16980123805)) (node (lf 7852597349) (lf 122606687289382) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 101158828195852) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830173) (lf 1117010366271782998) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 131955220676686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 1044942872669577284) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244331) (lf 9003056024455457079316) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 8560181054193896308774) (lf 10000343173)) (node (lf 32439284441139) (lf 9150548916650155622428) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259268) (lf 14966390892) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986896951) (lf 81372987555860) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187983) (lf 864780748316999696) (lf 1098979471933669432) (lf 1187983)) (node (lf 31339772813353) (lf 109962840309806) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1044957719029415956) (lf 16980386013) (lf 16980386013)) (node (lf 16980599005) (lf 909834885995774020) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669792) (lf 8265042170506912530496) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274567) (lf 122609640030250) (lf 7047274567) (lf 7047274567)) (node (lf 3408135) (lf 747678904554389524) (lf 3408135) (lf 3408135))) (node (node (lf 352291) (lf 7084252365015470014480) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 138554572243056) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 111055640805412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 891820483057057834) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 1116992771199516712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 105015708942348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621122649) (lf 107761266884644) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 127550597431384) (lf 14161207443)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 108858027065380) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909375) (lf 115457848442962) (lf 909375) (lf 909375))) (node (node (lf 14832345237) (lf 1080969474624847936) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 9150548936441364922432) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 990889780932476978) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293461) (lf 9002758786880050085908) (lf 3293461) (lf 3293461))) (node (node (lf 30239724199943) (lf 123154966773776) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 9298240000213807661152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952553) (lf 1098989367538212938) (lf 17248952553) (lf 17248952553)) (node (lf 3506497) (lf 1044936275599491108) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 127550597431332) (lf 155655)) (node (lf 1333122668064743462) (lf 6715425576528734748700) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15101141137) (lf 105015306944562) (lf 15101141137) (lf 15101141137)) (node (lf 16846315699) (lf 134153237332056) (lf 16846315699) (lf 16846315699))) (node (node (lf 111061010333835) (lf 3309941) (lf 990889780731117618) (lf 111061010333835)) (node (lf 16443154611) (lf 15033172008) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439179) (lf 134148203995148) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 97865662087210) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 819754099167117364) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 8265069185507607035956) (lf 16845856947) (lf 16845856947)) (node (lf 1876131) (lf 860285396503117862) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 101158828146700) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 16644333688) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 9298122893429356281928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621449416) (lf 1004411581708681284) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195173) (lf 8560172037099036901396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3227993) (lf 9002812839971183280166) (lf 1335435)) (node (lf 1071961176664227982) (lf 8265042150715703230492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 122609640472658) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 91268592222220) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892722831) (lf 3506557) (lf 891813887195267128) (lf 13892722831)) (node (lf 101717107859607) (lf 6715425586424339398702) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1004411578487455764) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 97865662562354) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261056277933719574) (lf 900819991971561526) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 2072733) (lf 131953610063926) (lf 2072733) (lf 2072733)) (node (lf 7315693637) (lf 122606687453222) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 891813885987192844) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 1008926174237950042) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 123159664394326) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 122608700719172) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 828753594659684388) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3408225) (lf 9003001991155533185062) (lf 1105927)) (node (lf 32439284424723) (lf 11677319208) (lf 32439284424723) (lf 32439284424723)) (node (lf 134155184144532) (lf 134155384979572) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130803) (lf 828743704423890964) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 927848735286345744) (lf 1098986069003272260) (lf 1204243)) (node (lf 4362543159) (lf 117659421818926) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 105014500835364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 1098986070345678916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 113262583201856) (lf 1581241) (lf 1581241)) (node (lf 6912794663) (lf 122610311200810) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 882786895388770324) (lf 3244301) (lf 3244301))) (node (node (lf 29139809902597) (lf 95667175669776) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044945627757707400) (lf 9150548944137946316878) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277113) (lf 828760191729549348) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 127550328864810) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 900825483422728232) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 122608700391436) (lf 6510288983) (lf 6510288983)) (node (lf 66527500640313) (lf 9127526436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 1099005860212736104) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 105565196386356) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 115455096930340) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 127552476479576) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 13422362659) (lf 270351) (lf 270351)) (node (lf 1459205866317692932) (lf 9150666030031676768320) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129453998121) (lf 122607492759602) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424537) (lf 1044916484390076436) (lf 3424537) (lf 3424537))) (node (node (lf 88859811084653856798556166) (lf 9150548910053085855760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 107764958093380) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 122609640079442) (lf 7986913395) (lf 7986913395)) (node (lf 3195205) (lf 909834881834975268) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 828753594659717158) (lf 548883)) (node (lf 10994520702000933650442) (lf 100066027552796) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131956429406352) (lf 122607895642168) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867123) (lf 1044957723861254236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206973497100812292) (lf 3375481) (lf 8560280139982768406578) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 1008919572671741992) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 111059801817130) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 13087703092) (lf 14429642887) (lf 14429642887)) (node (lf 1581243) (lf 8855419039062914973748) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 134148203511820) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 963883580894396494) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 9150593976835685220424) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 8560199058696801173524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 12953444497) (lf 113260167282716) (lf 12953444497) (lf 12953444497)) (node (lf 14832787605) (lf 14966390872) (lf 14832787605) (lf 14832787605)) (node (lf 16443547829) (lf 108860778528780) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 3408255) (lf 945857082723811384) (lf 13892706439)) (node (lf 135801968320663) (lf 9297969756748374245422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846489067610) (lf 1004418175557320724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084845) (lf 909828288926007352) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8855301948771138011194) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 101159298072618) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 101162317971468) (lf 3227907) (lf 3227907))) (node (node (lf 12953329821) (lf 1117015860944044067) (lf 12953329821) (lf 12953329821)) (node (lf 1477237858288345158) (lf 123159932829786) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 91265370996772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 1044932977064558634) (lf 4764917767)) (node (lf 92487031319406406267060242) (lf 819754091852234792) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587159) (lf 12818087948) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880279) (lf 81372987981844) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 1116982327450206224) (lf 1098986069003436100) (lf 3422740499)) (node (lf 8120639543) (lf 138550143057966) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 14965620772) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 1044943974328762438) (lf 1056863) (lf 1056863))) (node (node (lf 10478164982626875818004) (lf 12885426211) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2105537) (lf 131954281152576) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 1004403883919212594) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 1098959680723779604) (lf 3375377) (lf 3375377))) (node (node (lf 10773348921001831055364) (lf 105562780467216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 9150566962934502342742) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792662171752) (lf 111057050468426) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473723) (lf 97863783039012) (lf 3473723) (lf 3473723)))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 8117396152626348228658) (lf 109960357789828)) (node (lf 31339638464533) (lf 1080969471201902632) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 115461539381260) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 134149546344484) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3557007381) (lf 327715) (lf 3557007381) (lf 3557007381)) (node (lf 1116998273120780468) (lf 109963242962996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942181) (lf 14965997604) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1098999264485212252) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 1080973872671359048) (lf 778267) (lf 778267)) (node (lf 15369576645) (lf 117661166649416) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 1004410481391730744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 801722103438393364) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 810733698323644444) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 12818907148) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 1044957723190165586) (lf 7986896947) (lf 7986896947)) (node (lf 3342661) (lf 1044942872669356068) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1098969576328478758) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512453668972421186) (lf 108864470057030) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 127550597431391) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1171471) (lf 3539321) (lf 7305793459875714990136) (lf 1171471)) (node (lf 31339772796967) (lf 1008926169741606952) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 122605478952980) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 134149546344490) (lf 8255332411) (lf 8255332411))) (node (node (lf 5972877333) (lf 981883680853491747) (lf 5972877333) (lf 5972877333)) (node (lf 16980074653) (lf 105565330604086) (lf 16980074653) (lf 16980074653)) (node (lf 1990819) (lf 945860936248999974) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 990883183660941324) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 981902377450422358) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 9298276015816687157320) (lf 118211393151111) (lf 118211393151111)) (node (lf 137454927306954) (lf 122608700555332) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375401) (lf 81371108933652) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 8117450189224807006246) (lf 4630618117)) (node (lf 1974465) (lf 131951865233436) (lf 1974465) (lf 1974465)) (node (lf 16443482309) (lf 127552476479583) (lf 16443482309) (lf 16443482309)) (node (lf 8121147495) (lf 120955406614540) (lf 8121147495) (lf 8121147495))) (node (node (lf 149534722342924) (lf 100066497421366) (lf 1098979471933505592) (lf 149534722342924)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 990873288258060308) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619436) (lf 1044936277747367992) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 123157785346106) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 107758515421226) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293443) (lf 127550328864780) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453062800) (lf 1135030264486920288) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 110514274869385) (lf 131956428636256) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 108858027212870) (lf 16175194343) (lf 16175194343)) (node (lf 3391797) (lf 1098969576328445988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 101160975794218) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 1008905279020367912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 91265840758796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 91268592222244) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 8560280157574954451026) (lf 10403094675)) (node (lf 3825639465) (lf 9150548926545760272430) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 122607894986788) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 111059801931850) (lf 1007711) (lf 1007711))) (node (node (lf 14832345243) (lf 963875884313002048) (lf 14832345243) (lf 14832345243)) (node (lf 614467) (lf 8855365002464456196160) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1004413779524010034) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 7231871355800711905300) (lf 3490065) (lf 3490065))) (node (node (lf 30239724216359) (lf 9150485859658302554128) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 9150666042126304673878) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 1044946171204460618) (lf 16175194345) (lf 16175194345)) (node (lf 3375425) (lf 909828284765110308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 882803389405626418) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 963880277192015912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691900407449987498056) (lf 6376062988) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456441) (lf 882796795557085222) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 123158389325864) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261812) (lf 9298059832039456702516) (lf 136352328261812) (lf 136352328261812)) (node (lf 942187) (lf 127550328922148) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 81366276538380) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 14362632278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 101160975851576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 7231952420594004721684) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981061849222) (lf 10469310492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 81372988039188) (lf 131405532717199) (lf 131405532717199)) (node (lf 111830139851395719213236274) (lf 120959097602136) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3293511) (lf 1044946171204288548) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 134148203937828) (lf 155653)) (node (lf 57728185999397) (lf 1134992876326158364) (lf 57728185999397) (lf 57728185999397)) (node (lf 16175079631) (lf 105014501638182) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 12818677848) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 3195253) (lf 8560199075189475590194) (lf 5033517067)) (node (lf 101716973740181) (lf 13825065000) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 127558314950668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 1044926382142717990) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 450583) (lf 13087653934) (lf 450583) (lf 450583)) (node (lf 11585104751532957909018) (lf 131953475846196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 134155384815652) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1098959680723648524) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 15033983072) (lf 1826977) (lf 1826977)) (node (lf 56630151012359) (lf 8043744296414825070664) (lf 56630151012359) (lf 56630151012359)) (node (lf 1080992019110461640) (lf 1098979471933562936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490079) (lf 828743702544842772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3424599) (lf 8117369124431514189862) (lf 1335431)) (node (lf 11142328850567594819598) (lf 7600959364060951412764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 122609103601738) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 134155384815724) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154239495) (lf 3416479) (lf 8560172056890246201400) (lf 3154239495)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 882786897200971796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 97865662398514) (lf 16846315739) (lf 16846315739))) (node (node (lf 1261056276323024916) (lf 1135006073083625524) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1482909) (lf 117659958689846) (lf 1482909) (lf 1482909)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 828760191729549324) (lf 17248952545) (lf 17248952545))) (node (node (lf 270353) (lf 1117010368419266646) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 1044957722250641476) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260715) (lf 1098959680724369428) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3342685) (lf 9002956955159259398182) (lf 13221568645)) (node (lf 63225610018867) (lf 9150593952646429409308) (lf 63225610018867) (lf 63225610018867)) (node (lf 120960373522580) (lf 134149546344511) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986798679) (lf 747678911131074580) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 900809545336029200) (lf 891820484265033796) (lf 10805715081)) (node (lf 3825655861) (lf 7600959373956556062766) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 81371108990996) (lf 15101304989) (lf 15101304989)) (node (lf 17249050869) (lf 107761267048516) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320504) (lf 8855337980866691924032) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274535) (lf 12818513962) (lf 7047274535) (lf 7047274535)) (node (lf 3457287) (lf 81366679322644) (lf 3457287) (lf 3457287))) (node (node (lf 417827) (lf 85771570872336) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 138555109113976) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 1044957722384859206) (lf 16040911055) (lf 16040911055)) (node (lf 3473719) (lf 5905924132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 909834881834975274) (lf 11208417415)) (node (lf 1482805) (lf 1135007169977434152) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 122607894986764) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 108860778528804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 963859940924637212) (lf 1099005860212703320) (lf 12013756563)) (node (lf 8120705081) (lf 9150404814656219037748) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 122608834625572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 990907375869984850) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084564) (lf 1080969471201927232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 1004423675128807474) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 801722100888190996) (lf 3326229) (lf 3326229))) (node (node (lf 56628003266567) (lf 131951059927056) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 9298276037806919712880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974505) (lf 1099000918181838922) (lf 1974505) (lf 1974505)) (node (lf 3522881) (lf 101162317971492) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3359055) (lf 1099005860212703268) (lf 286727)) (node (lf 1333122668064743460) (lf 7379508363183486566428) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 131956429406408) (lf 122607492988978) (lf 131956429406408) (lf 131956429406408)) (node (lf 16309182643) (lf 134148203995224) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 3342709) (lf 1044932977064869938) (lf 15944059559947)) (node (lf 134702322573461) (lf 16107044904) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139091) (lf 134155384815628) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 101164197019690) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 864790095440904244) (lf 12282159251) (lf 12282159251)) (node (lf 16845856923) (lf 8043744285419708792884) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 107756703219724) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 16644595832) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 882786898073387028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3277145) (lf 7231952430489609371686) (lf 1597579)) (node (lf 1581231) (lf 8855337961075482624028) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 9127526463) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 97865662087180) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222795) (lf 3539325) (lf 8560181064089500958776) (lf 11745222795)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 909808494965243924) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1098976174741028914) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261056277933719572) (lf 12215148598) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 1135012671697354908) (lf 136351656640566) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315693605) (lf 1098983323579875366) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 101160975794188) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745223) (lf 131955757547606) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211051) (lf 1098986074036666436) (lf 7584211051) (lf 7584211051)) (node (lf 3408175) (lf 882796790993436708) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 1044926380263669798) (lf 2617368583)) (node (lf 63225878470707) (lf 927837185984806952) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 105013292728332) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 882786899952435220) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 963859940119330832) (lf 8560280149878373056580) (lf 1812111379)) (node (lf 66524816023607) (lf 123156980039726) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 122606686879780) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 909835985507401798) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526433) (lf 117660629778496) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 127558314950698) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 81369766330388) (lf 3260685) (lf 3260685))) (node (node (lf 55528894308389) (lf 98965710602256) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385)) (node (lf 3359035) (lf 882803388063301668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3260781) (lf 7231952437086679138354) (lf 79174032212100)) (node (lf 29140480991253) (lf 12885426216) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 108858027065356) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 120955406614564) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 7896071253637961613364) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 122609640030244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 9127690328) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 13423108168) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 9298239982621621616704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 1099000916571226162) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473689) (lf 1098959680723828756) (lf 3473689) (lf 3473689))) (node (node (lf 88859811120682653817520134) (lf 9150593946049359642640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 12818571352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 990907373118521426) (lf 7852679251) (lf 7852679251)) (node (lf 3227973) (lf 945863679390810148) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 882796790993469478) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 102265050841116) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131956429357200) (lf 107764958429252) (lf 131956429357200) (lf 131956429357200)) (node (lf 68727329415221) (lf 120953527591004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1206980094371930122) (lf 3424633) (lf 9003001997752602951730) (lf 1206980094371930122)) (node (lf 16443154581) (lf 1008923970718318632) (lf 16443154581) (lf 16443154581)) (node (lf 138003542139035) (lf 747678908379611156) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 9127526442) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 927840490224205876) (lf 14429905047) (lf 14429905047)) (node (lf 1532085) (lf 9298167918430513791028) (lf 1532085) (lf 1532085)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 801731996492808204) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 1008919577168183374) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 9298167929425630068808) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3440987) (lf 828753598149492774) (lf 1089541)) (node (lf 16174817455) (lf 117658213859356) (lf 16174817455) (lf 16174817455)) (node (lf 16443400389) (lf 120955406639196) (lf 16443400389) (lf 16443400389)) (node (lf 9298276040563618513076) (lf 111059801817100) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892968591) (lf 3473791) (lf 990893079266000952) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927516) (lf 105013293285396) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558125) (lf 945857085945036856) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644179) (lf 1080963977066709046) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 9150449853951027707962) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 105015708942378) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 1098979471933243404) (lf 3252619) (lf 3252619))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 1477237858288345156) (lf 131956025983066) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7449927727) (lf 1004413780866187334) (lf 7449927727) (lf 7449927727)) (node (lf 3277107) (lf 990883183660941348) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 1098976173398310954) (lf 4765048839)) (node (lf 102816619602099) (lf 864790088797028392) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 6375637004) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 1044916486538067988) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 1044946171204403274) (lf 5570256915)) (node (lf 35737953542185) (lf 8265069182209072152622) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 122607492284452) (lf 778319) (lf 778319)) (node (lf 1056831) (lf 108860778840134) (lf 1056831) (lf 1056831))) (node (node (lf 10478164982626875817996) (lf 12886237248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 136352327729216) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 747678904822841364) (lf 3408145) (lf 3408145))) (node (node (lf 88255274414891845003001860) (lf 109960827043856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175328513094792527882) (lf 8855446079352376918102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723052) (lf 122609103208522) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506491) (lf 1098976173398310948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960827576454) (lf 3375473) (lf 8560118010396182773810) (lf 109960827576454)) (node (lf 64325255864357) (lf 1116998268757737512) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 115455096930316) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955257345633878072) (lf 91268592255014) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182836931262867980292) (lf 1335336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 7896107282434980642868) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 827459) (lf 120952655151140) (lf 827459) (lf 827459)) (node (lf 2056415) (lf 127552476512360) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 1117002669690388552) (lf 188431) (lf 188431)) (node (lf 13490495621) (lf 119860189937736) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 1004411580903374904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440925) (lf 8560090972305744085012) (lf 3440925) (lf 3440925))) (node (node (lf 819750800901554310) (lf 819740897712603164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893197967) (lf 9127583756) (lf 13893197967) (lf 13893197967)) (node (lf 8255332435) (lf 115455969452114) (lf 8255332435) (lf 8255332435)) (node (lf 3162439) (lf 107759387836452) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 6789203551122010554406) (lf 1335429)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 108860778733638) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 127558314983528) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973579) (lf 3187075) (lf 7453367412465659838520) (lf 1140973579)) (node (lf 30239992635415) (lf 1135026961187029032) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 828760197098307634) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825475605) (lf 1008905283517022260) (lf 3825475605) (lf 3825475605)) (node (lf 1581237) (lf 8855301946572114755638) (lf 1581237) (lf 1581237)) (node (lf 8929278100447367282850) (lf 945847187588923430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 1044926379994693644) (lf 17249050849) (lf 17249050849))) (node (node (lf 270365) (lf 981902379597906006) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 117661569302606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 990899676537126980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424553) (lf 1098959680724205588) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 8560172046994641551398) (lf 2483200005)) (node (lf 1974417) (lf 136349911810076) (lf 1974417) (lf 1974417)) (node (lf 14832672917) (lf 127558315212904) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 127552476479500) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 136350381572163) (lf 9003002001051137835064) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1004423673115541524) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619420) (lf 101164197445688) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 9150666026733141884986) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 122608700391466) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1044956066809085964) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1117024659922944112) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 136354475212896) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 122608834773062) (lf 16175194319) (lf 16175194319)) (node (lf 3424565) (lf 97859890659364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 1044936275599491114) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 1135006070465789992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 122606686879756) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 9127149604) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 900809546141335580) (lf 1044950569519480914) (lf 12013707411)) (node (lf 66524279119913) (lf 9150593962542034059310) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 1044946173352017994) (lf 974959) (lf 974959))) (node (node (lf 10805813397) (lf 981890282822516800) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 9298086860234290741312) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1004418177570586674) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 7748380189865518874644) (lf 3522833) (lf 3522833))) (node (node (lf 25841275035655) (lf 113259361976336) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410416439435) (lf 9298239994716249522262) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 1044957722653294666) (lf 16175194345) (lf 16175194345)) (node (lf 3408193) (lf 945857082320945188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812045835) (lf 3506545) (lf 8560172053591711318066) (lf 1812045835)) (node (lf 11363716797751741530148) (lf 981894675969933352) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 14965997580) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 891803994811842598) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147990677) (lf 131952334995496) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 113261777895476) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 127558314950692) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 747678904554258444) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 14362894422) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 138551887888456) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 105015709204536) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 7305739396888977145876) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 963856087935942684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 122605479723028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 120952655151192) (lf 16577896691) (lf 16577896691)) (node (lf 3342663) (lf 115455969345572) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 1044956066809085988) (lf 548869)) (node (lf 1333096278779019300) (lf 7084333436405832597532) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15101190289) (lf 122606687682598) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 7248535640) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 3228021) (lf 9002920932959310135346) (lf 13624270987)) (node (lf 134702591025331) (lf 14362001448) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 7248535564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 91268592795686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 712727) (lf 927848737299611694) (lf 712727) (lf 712727)) (node (lf 11585104751532957843482) (lf 136351522422836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 105014500868134) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 91262015537164) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 16107462768) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 8265105225299742343240) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117020816129425608) (lf 1099000916973879352) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3178841) (lf 8560090982201348735014) (lf 1597575)) (node (lf 11745419407) (lf 7896107269240841109532) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 115461539823698) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 81372987424780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 3441021) (lf 882806689282687032) (lf 5301723143)) (node (lf 101717107957911) (lf 1135039055815114792) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1004410478975811604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 990889783683940402) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028833030750228) (lf 837769597188259894) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 2072757) (lf 119858981978166) (lf 2072757) (lf 2072757)) (node (lf 7047258149) (lf 1044940128051331110) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 1098976173398310924) (lf 17248821441) (lf 17248821441))) (node (node (lf 532513) (lf 1135024764781297750) (lf 532513) (lf 532513)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 107764958199876) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 91262283989028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1044926379995103270) (lf 13221666949)) (node (lf 32439150206995) (lf 9150666010240467468316) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184259220) (lf 134153237495924) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986667575) (lf 81372987605012) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 10939924496) (lf 8560199085085080240196) (lf 1187977)) (node (lf 66524279136309) (lf 8265042160611307880494) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218653) (lf 122605479493652) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 1044942874817134660) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 9150485886046581620800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927719) (lf 14965997610) (lf 7449927719) (lf 7449927719)) (node (lf 3490055) (lf 801722100888141844) (lf 3490055) (lf 3490055))) (node (node (lf 1368227) (lf 9150287701274697891856) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 8043744299713359953998) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 108858899685446) (lf 16040911023) (lf 16040911023)) (node (lf 3506487) (lf 127550328487972) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 1044942872669356074) (lf 13355901063)) (node (lf 31339638579237) (lf 864793387331960872) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 107764957872140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 111059801817124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 134148204101720) (lf 14161240211)) (node (lf 8120639529) (lf 9297978767246163886132) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450662432) (lf 111057050353700) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 1044950571398529106) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1116998271643877440) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1044940128856637490) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 828743699055067156) (lf 3375385) (lf 3375385))) (node (node (lf 56628540137479) (lf 136349106503696) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173196812426) (lf 14966390847) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105585) (lf 115461539430482) (lf 2105585) (lf 2105585)) (node (lf 3547567) (lf 1098979471933243428) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3440975) (lf 134148204101668) (lf 548871)) (node (lf 32438747488267) (lf 98966515908636) (lf 32438747488267) (lf 32438747488267)) (node (lf 123159128375440) (lf 101164197077048) (lf 123159128375440) (lf 123159128375440)) (node (lf 9224480056519836713138) (lf 134155384815704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559941) (lf 3252619) (lf 97863783350322) (lf 15944059559941)) (node (lf 12416622741) (lf 16643981352) (lf 12416622741) (lf 12416622741)) (node (lf 121510733439131) (lf 81370236092436) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 107761266884650) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 900818892459933748) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 8265105214304626065460) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 860288695038050342) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 5905874956) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 16912769148) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 9298140907827865796680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1004413780731969604) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 9002893894868871446548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3293529) (lf 7305739406784581795878) (lf 1335443)) (node (lf 1433745) (lf 9150485866255372320796) (lf 1433745) (lf 1433745)) (node (lf 14832787653) (lf 12818907224) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 101164197019660) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 3359103) (lf 909828285704781880) (lf 13892706443)) (node (lf 100617327796375) (lf 7600869301964008489006) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004413777510744084) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 882806691161735224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1098969576328912934) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 990893079265738764) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 136353804124246) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211047) (lf 1098986069003329604) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 891803990382395428) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 1098969576329019430) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 963865983540641832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 81370235961356) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 891794099207192596) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 1008895936393117712) (lf 1044942872938086468) (lf 3422724115)) (node (lf 3825655849) (lf 131953073193006) (lf 3825655849) (lf 3825655849)) (node (lf 794719) (lf 12818137124) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 108860778676294) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 900825489529700416) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559289) (lf 119859653066816) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 14966161450) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 1044916484390027284) (lf 3293453) (lf 3293453))) (node (node (lf 10773132748219717271556) (lf 8043591143241168617488) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 58829979639883) (lf 9150593980134220103758) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391803) (lf 97862440861732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3309933) (lf 7453313365971596410930) (lf 900799099506311300)) (node (lf 64324987412517) (lf 963875879145439272) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 122608834625548) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 127552476479524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946329107) (lf 1134996726765027356) (lf 1946329107) (lf 1946329107)) (node (lf 136902151184565) (lf 8265006135112823734324) (lf 136902151184565) (lf 136902151184565)) (node (lf 843877) (lf 12818513956) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 134149546344536) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 13423370312) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 9298276011418640646208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 882810542673657912) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490073) (lf 6789203541226405904404) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952352403462) (lf 9150666003643397701648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322920488879339913230) (lf 122610311200831) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219)) (node (lf 3260741) (lf 107758045659172) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 990883183660974118) (lf 1106053)) (node (lf 10994736874783047434250) (lf 7379562406379015110684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 107761267105860) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 122610311331932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094170578948) (lf 3449251) (lf 9003056040948131495986) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 1117010363385823272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 1004393986301149204) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 127552476479530) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 963869287243235380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1532061) (lf 7084387493895012302902) (lf 1532061) (lf 1532061)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 828753594659684364) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 1008919579315667022) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 9150666034429723279432) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 107764958036036) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 990873288056700948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 9002839861568947552294) (lf 1409392645)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 14161584277) (lf 122610311561308) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 115457848393740) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 1044936275599753272) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 7084387489496965791790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 81370236518420) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889492573) (lf 101164197281848) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3959644171) (lf 1116992774085738550) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 122607894986794) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1044942872669356044) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 1117015865977405536) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 136354072559706) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 1044926379994693668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9666409167489918418951) (lf 3162467) (lf 882806686598234154) (lf 9666409167489918418951)) (node (lf 102816619585683) (lf 900818886352863272) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 14965571596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 81372988145684) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 85766403588124) (lf 8560280153176907939914) (lf 5570453523)) (node (lf 4362543157) (lf 9150512897748741242926) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 101159298072612) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1098987169857306694) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 12885450816) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 6567788569145960087572) (lf 3440913) (lf 3440913))) (node (node (lf 10773348927598900822020) (lf 7896107262643771342864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519691862294538) (lf 9150593984532266614870) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723048) (lf 990902975072010314) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522875) (lf 882806686598234148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960827576452) (lf 3441009) (lf 828760195219259442) (lf 109960827576452)) (node (lf 64325255864341) (lf 1135012667535654952) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 122609640030220) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 801732002264268838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 548904) (lf 10537312403) (lf 10537312403)) (node (lf 136351858475188) (lf 8043681235024925491252) (lf 136351858475188) (lf 136351858475188)) (node (lf 876647) (lf 122610311200804) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 1099005861554978920) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 15369543813) (lf 123158724870216) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 1004413779926663224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 801722104780570644) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981531652258) (lf 864776894657396764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714439) (lf 81372987777044) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 122609640243282) (lf 8255332403) (lf 8255332403)) (node (lf 3211591) (lf 1098986069003108388) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 7231925408891845099558) (lf 1597573)) (node (lf 25841409253391) (lf 9150449837458353291292) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 122608835166278) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028083) (lf 1099005865245966440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973575) (lf 3219847) (lf 7748515317645549535288) (lf 1140973575)) (node (lf 65424633258023) (lf 1080987063388209192) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 828743701672427540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 882803392626851890) (lf 16980599027) (lf 16980599027))) (node (node (lf 5972959253) (lf 1008913530995081268) (lf 5972959253) (lf 5972959253)) (node (lf 1581213) (lf 9150449851752004452406) (lf 1581213) (lf 1581213)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 91266713174028) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 119860592590926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 1004423676336767044) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506473) (lf 8560280123490093989908) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 882796793678037030) (lf 4630683653)) (node (lf 131954281660560) (lf 138548935098396) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482261) (lf 12818907244) (lf 16443482261) (lf 16443482261)) (node (lf 8121147447) (lf 9127690252) (lf 8121147447) (lf 8121147447))) (node (node (lf 149535729000462) (lf 810737552788455440) (lf 1044936275868319800) (lf 149535729000462)) (node (lf 1515577) (lf 8855301942174068244526) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1044940126843371540) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227553884) (lf 1098979473275912248) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 12483584058) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 109964048269376) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 122608834625578) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 127550597431308) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 138553498501216) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287)) (node (lf 3359031) (lf 101158828195876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 101162317971498) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 864791188308672552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 97862910623756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393817) (lf 97865662087204) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161191059) (lf 10940022812) (lf 9003056058540317540434) (lf 14161191059)) (node (lf 8120639541) (lf 6863008549512073887796) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 107758515421220) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 111059802095690) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 1008911880586788928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 8265105220901695832128) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 105015306551346) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 8560036929110215540756) (lf 3178773) (lf 3178773))) (node (node (lf 56628003282983) (lf 117657408552976) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509461643) (lf 9150593986731289870426) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 111057922941002) (lf 1974511) (lf 1974511)) (node (lf 3440961) (lf 101160975794212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 882803390747803698) (lf 2885787659)) (node (lf 11363716797751741530132) (lf 1008916274136809512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398278219) (lf 120952655151116) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 945847190340386854) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147925125) (lf 131954482479144) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 117659824472116) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 12818677796) (lf 942115) (lf 942115)) (node (lf 1827007) (lf 801722100888010764) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 14631067738) (lf 1319063) (lf 1319063)) (node (lf 56630151028807) (lf 7896134315027861192776) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 122607895248952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 7453313349478921994260) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174565) (lf 981870486713860124) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101190345) (lf 12818907172) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 122610311200856) (lf 16846332147) (lf 16846332147)) (node (lf 3424585) (lf 120952453791780) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p34240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172a0fcc1c703f144060e39100a2e716641f283e100561a9428e517182e202f28b7c133090d45b62d985d6a2d716cc0ed8224a2d31a9421484a2a2c7133c0d790ed09ca45763f1885190a621428a9c335059243b28a8c33503b616cc11281750545450634e8139060944ce19d86ab0b721c02859c4d7098a13b27c0c4d906761ab43804803808e0de23d0c60d01d2097a3cac271019e03d239ec2e1059e2c6a39ac52703a91cb62a58055071d1a3e1e48070818b031485b85370a6a42e485091511e5903160628eb68d171a3c374868a89ff1c6c365445990d61e320e9c14b0201074635c85a6818b200c85d850b0a12141c2818d7d018a0084014807903a213e427d84ff0bda17bc85990710e6a42847ef90b920b63cb401c91530f121cb43ca87a10432074c17e903104c6080414c81ed00aa42ac1dd83a308b6116415d47398fea1fa239ac3671006158429d41d1a17207447ef436986ae0da20e8c0c51006158429d87350ac2200c29d90bb0a3e42bc796803903a240c40e987a10e5a1e248a9916704de41c20e9c0c520b6164c0df80790042142c2818217043a07e20e8c0c51e5a00e482d85930ac2200c29d81bf0042147c28485030a8a080487987890e5a215c280835921560eec8a040c5900642ec28f850b0a1214140e98fdf037e458c39e90a1008a42e401980c51f0200f48999169206215148ae87890f1e1cb439c885703a20d6c2c88500a2d3200c85d81d30a1614247ef91630e7a42840228033226603147c0803d217206fc28f85050a0607e482d821d0b26075c3c4878f0e5a1ce43d08217010a07460e890aea26717b42f790b301d241c285ac6b90c39074689983e6818b200c85d81d31fbe458c28585090e7a4284022803301ba41c42f7851f2172031485a81bf03a103167ef81d30a16140c6be8d7f040240c40fc82270189459e0df803903ad42d63c787391112187435c843d216945962c885a2a2c7142c284827904de3e04838804301ba00ca39ecfdf00820d5c0df88032176458c0218f81227e1fc439e87912271458e7ef804103a6200c85d851f0a16142401991610fe21cf43c88041037e075c89c826f1f020374838516186ae0dc28acc5930b45074e0e98fdf00723cb20e9d15903a63f7a1b6c36d0b4e457e3f6886b911e21aa0e9c05d2062070428f81d2a2bb070428f8fdf03a708040e951599fbe008c025805f215642e43c4872d10ae1e843ca805d206207042a18359100642ec28f850b0a0e08040f6829920b6164c28085ef20e2098c17e821900fe3cb2401d15910063f7c29c90a100820d5c0df90b90a3e142c28190f3040240c475b805d03f2416c10e859306de1fa43968f2d0f4201fc10b5145a28a1e82062c50b0a12010c019911f018a01b2401cfdf0a72428402083572172147c2848503074e0eac8558eb700be0e841f583f1215e456482d8591010a0f5487988030ad61cb48adc8670b4545663c8873d0fe23f7c29c90a100820d5c28f8370a267207444491330c3a1ae485a51578e72222430e51538a6e42dc0df851f0a16142428385031afa35fc89c90f303ae3e041008265008e037475b903104c2097c02e82af03f20c2401980ad0332057408051519fbe00e485d81bf0a3e142c283835706ce14ec8a991512272075c8388f8104ca037413082fd20b601fc2c9915584321e8439687e906e1454e1ab851f0f221cf43f88370a2a3071428f85351fbe42ec13781d6a29f196c08a82b8a29b031c038514b80763cb28a4d0f30ad6168a8a3c803228b22743f451438b9a10428a0c3f107411cd67ef80790e6a3e0485c859106b614e485d851f087a10dc85a90b30d7211fc890911107ad1cd679690b90b2201e439a513f8a5e00fc1b8513d8c161ab4130513b81a203d289cc53104f2075a89bc65b022a118a89ac1a302f6138c3be88b1109144ce23e848b21660d742f680d1084144c605185a70b461c1c3aac6bd017e228c45287548ec303d43c788730ec144be0bd8833114a1dfa39ac52d007206fc1ad912f217609e40eb87890f1a1cb439a880310ae1d2c43583d507ae025c04985a70b460fac25780b90b9a42d4217841107860edc85990b7215617b42a18500a25f0d6c21a843b216642d423f815107ae025c896c803113a1d22895c6770cfa1c02894c1510131449e083863d224b04ac2d4c6730ede214c44c40778d46128a03ac077002e01d22d2c553055601940fd44f18b5213c42d25123a23e0402890c5910b4d447e06d80d9033143f626e85c907f91e660e4828d21f91d063a087988ff7211c3fd48758dca175c45788b110e9447644e88028feb1cb43fa4fc38b2616447e1511b913a1e8288cc34b05f541962c9859120c9445e39c881c800f001c00088638a860e32398c73110c51ed639c87b48fef1cc43fb5115900a223c40d51138b4e4446401889d10cd1e5e44f8796a21f14dc1af83c306f144362f2858490131cf4404510b913a1e523d1c88f0f454426427875990f61d62883c10f022600ca882c111021a00ca881c0a1017d440603481fa86930cc41a450ff85be0b5c1628b1ea1fb0374301825ea1f72ef42358baea1f304f40a083e6a1ef1bbc376815902be066287ac3ab075e3b3a879c1bf03a543c60e3850f04b207f21b5c35706d543be8778e430072389a877c037007a38a2876c1af068d) (ReplayFast.packedGroup 6 0x1d060e08740903b09d440e48b185a24542457c471224d229601b9128914714a485a41d18a52074244fc33122c5227626b91e2912f0cdc8dd4891a3ae298a447c331232d0dc61ab8370911316548c4487b89a245ba431c35910c5214e01e91388e6b06fc39a484786c645ca3cac03f0f29073e0df81ce84470cdc11142158386085210cc1c30431086e0e1821a842f070c10b43d986b60f6241cc1ab2205139626784e487130d641c4438f86b20e3a151c335054507b60e081ec83d307040f441eb838207aa0f7c1c103dd089619b822487ab0d6c1ea430386660c0a0eac1bf03a9084e0e1821283af06fc0eb4253838a094a128c1c504a10d1e1988346868b0cc41a2434386620d0a3f3c03f06d5107e1ae841e87170d641c5438d86b20e321c8c3590721106e1ae841a883b0d7420e448789a2121a1f6c4d507d91df63f3877c8fcb1f9c3f247d78fce1f5a3e4c7e70f911ec63f387b08ee31f9c3b8475d8fce1d720bdc85302f5015e42980568ef3214c3bc481390a6204a3ecc85310711d6e429875a8edf214c3b740158fb200523c9c7d90f251d463ec87508f6f1f643db473b908e1cea421c847108520be423882e8e9f211c3a7481f908e207a39fc87b0e7d21e643d8878902321ec40847bd912e1ef2412c89710491ffe44b87fe90e722944514833914a20ca3e7c8a50f9d1eee45287ba90b722c442d474591621d12418c8b11061208e4588822901b22c440647cd91621f323dfc8b10f7d19264398648910321cc444484190e62102416c87310591f2e43987ca907f223c41f4805911e20123a5c88f0e9520a644f88288f0f22743c3472b913a1caa40bc89d102d1b9645a86e490c322e4372485f91661b9242ec8b70dc9216e45786e48c93224432445fb910217ea280c85d0a01216642d850090af2164280478790ae14023c2c8610a011e0e42f850082f71e140bd47818f0605ea3bec78702f51d1e3c0817a8e8b1df40bd40578e8e015a3a1c74300ad1cfe3a28056802b1cfc00a473b8e76005239bc73700291cce39980148e5f1cbc00a472b8e5600523b9c1a3099e139442588a50ee604c40a988a30d2e1af442488b10f9a09c4182c33306090c1e199830689131344244448589a2121222bc4d308ad0fbe26a83ee87a70d6c1e943d786b60f5a1e8c35b07a110861ae842089c7133c27144e1899e13828f2c1af23c901de26c8076a387071c8e151818aba4602902c1ad2329480e38b90eca34b16548d2517f86c645fa8c1c60d230544fe1ab913ea40314b48b350b3836a42ca89ec1c92279450619991408e5b0d64396480386be200a8b4c4d922d108ae19f822a87fb13741fe437986be0de224fc4d9093d0fa61b183e887c70d8c1f143e186c60f8215bc33d056d0aee19e82ba857b0cf415e431186760c420fdc1c703f507de0e381f683fb071c0fe425b8392096a12fc1c904bd10b61b2842c83eb071c0fa43a386c20e8a233c4db08cd119626d846488c7136c23142b5867a0ad215cc33d0571098e0e4826284bb072412e4261839209821d2c36107490e861b083a0873b0d841ce439f86c20e7a1f2c36307c90f9e1b183e688bf136c22f446189b61182276c4d709d9129e26c84a68947136425144a189b21282252c4d9094943e61b190f8a3cf0d848f3513789b644da3d0c1c90f41453e19e914e8b4b071c2d251ff8086471408051fd824e47ee426876b912e1daa3bfc77f02f547e601f836ea3ef14d42c191f58a1e18d23d9c24f0f662274441861a8f3b225c3ce47c3912e1f0a8f9c03f23e3186c1b791ef8fe2222a3cdc7ab0f3547b63b1888aa3d7156c2a98686a3d3017403483caa3cf01a42ae83a4816302c4056803286df0d5c1b751e5899e1c5c27151e3898613b28f0c1a123bf04c40a951dd834621540a9877b8fce1dea273c4cf09cd476e2dd85b90a3947664268895912e22528ebc2e705ca0b4c52f51d58aa6160a8e9c05d23a3010c03651cfa30e1fa28e6c6e90de21b2a8e5c4db0cae0e5c23251c987960fc41d24b1f8b2601fc280821710c21ea63ec87a894c72c7c17082cb14c52c7e53a82cf163d471e00f802700d94716011806ca38701740fd51c18ab6155c380424f838a093a8dfc2e112b146f60e3855303ed46ee05082248e8315242f9829f0a0207b43a08860a3732bc48d951b78a4a15d28dac5c70b8614728d9c1c300fe08628d8c479170d46be238846b08de2e4a578d11b0e912b9687f8af115c20b945724af185960b4c57851ad8de21b9c34651ab976a2f0c2558bbaa3531c1c35e51a780760dc28d2c1c3010a08621b8c52b06e14556295859306ae070c03f803b22a91fc642387f08ec7211c3b151a38bc61774380481d8a6206fc40e881710e622743c7888303aa4686173861aa33f1fcc3b2c7d90ec94676286850f0d5d466e28285070d5d44062ae9100a3331bdc37986f103e60af40c7822aa32f1c2c1a35195899e1c4c27251938a5a164c0e1807f22ce085c8c8d11b0f11463e8bb87190e0146361b084dd09b60e928c5c67b0d061c028c4c085042d461e44e87b2a30b4614298852d21a546167fa85291fed460e074842c85430cd415050ed866243b28c0c2a5220145fe0a0813d07c5454e198871322a645ac8bec7db0f5722c43d5517b909645e64528772a2a318fc8a851778d421a7c28e51758b2e)) (q (ReplayFast.packedGroup 6 0xf40eb878f11024dda9b7c5ef26de342a9bbc33d06724ddc58d4d1b81a2033c68d93751a154dde10882650c364ddc1698d0ea6ef0844132833d0672186c32e82f8a6eb0cec19e937381d218341315371808a0de29b7c33b067a17a42f6826301d2346a683cc5919260844694936f19960a5469685310512342c132920126e21e3435c886b0b46341c90087910e9e1e2488d8039232646cc03f936505fe16cc049819f112e054c3bc87aea6e34dbc665821104ca49229b7c5931a0d4db69b08092a6d70cfc19c93508f631ec443051a18bde033c167824f230e220c8d053698c0609729b3d29b012d4d9603f8096a6c7164c8d953618e961e329aec665160d4d2e37786fd0d194d260209314a68b15441d153438bf2035c20f4adf95be0752108c33d06724d2c1088d0b26862b8452982e126892b7e30d8aab91021e3a108cccb067a0ce49a4833d26960cfc555833b15be332c6028c591a52341c01c92010422083c3c8878d0e9e21ac19d83390b4e025c358814b06593016602935d1a4e332c2998d1326bf0114887535d8a4e332a9a5c33d06720bc49a5535b8bde186a9acc5310bde4d5e30d888d26ab1e4c0eb5353867e0ce406393518bca08fa9a5d34b0672343c9a7c2cf059629529a6c33d06720bc29a5cccb2686342c19e83392693099c9a253478c520cb29a2c2f11a1d4d0e19d833d04ba4b743018c931a5a09e46655341867a0cfc02e81f4a67f0ccc34b885aa67b1efc3ed52618356498299dc04126730da499bd26f21e54a563059294a66b1a5c35f53338dd211928ddd1bb10b94a5e0549296a663445c28051b7875e46da997c1a9024e1dac42684e6a65b051c35684a2a6571c643148688a6531c843445327898a4c96390922aa64749041a3532182621a5c182531f8cb20af298ec7090956139298dc717263306b4273410b8c8e042c15153178f861f4298ac53306dd4c4e2558bb6a62316c42ea530f85a60414986c63f054546c68d890bf0cd243aa8d8c6650cd6430a5ebd1af23622f5a983c475260d2aa62b38aa8a44315a4910530b822a119a939c1a924e54c260d4812aa60f11ac23b8b88a60b11dc87d40e381ce038c0cc5303878a011403953018846117a97fca9114d249fc4fd52fd820a041c59252fb8e1e06a423b9272a5f312bc1eb52f7834e1c2c16b8346a5570cec09f8198a1e343c495552d382164b4a183c30725eb1f3c3ee523f835e48fa2c4c5890a06162a8b8c19f0eb61de48b852f3835a133c05f87530eb21d14427811b09cd4bc62118462a5df03cc0ce8152a507068c94152ed82561dbc3e352eb8dba0a82967d2cf02a54ba65de84b114794b9e408884ea5cb076412082bc827704ec07b8164a5c7041c0bd52e18486450296fc24306094b6608592d8a5bb037412d52db822a119296cc4d30666191c12182a10f92218256bc0a301422b5a904c70924114b5e1b2836309414b560ba80bea5a7191c15052d1804604023a3c7470255486690c80be8eef02fc3bb8152a59f1de43ea47ad8f9e1eb23a3c76b0e8d1dce2588772a59b108c89b52cb83b2082a964c093258f1d443f952c58e761e9a961c7310fd54b068b1806ca40f481c27152bf8ed61f7c1a344538fb204cc34a817b08a6121295ec82510994aee9209202a573069405f52b78ef21f8a95ad26f06dd4ace34e887aa56304ec09e8032a55f041409552ad8bce42ca400c75d10014aae157825ea5530664157822aa54f076415d52a58e4e13b2951c56b241d4a8693880bea53f139c8fd812ca53b169c94dc75110e14a663298700a52f16dc1f652958c0e1c02949c5b704454a462ba928f8e621e2a87cd0f907f94a363f1885109cd4a2e01d8096a513017c037528783722272942c72b0f12075a44ec71d11390556098815487671ffc1d9528389621c242725281909e1d64881527f82621a5c18346498c92140293ec70b24f70d2435f927990e61f7293bc5ab07dd49d60d791c8a4e7139c8fd812aa4e31dac3ab526f8f261fca936c7ab0ea549ae1a39269a45204aa933c0a907dd49760d0925ca4cb1ab425352638846129a91ec5b1247949861a492410179497e91a85d48ef71dec456525d8962472292dc05d03f1482690484e4a2e345c40aa52598aa607e292bc107025549563858348a4a7050425252518b620fb2927c55d0745493609984af0d2a121a925c52d24934804923c4590b4d17660a386ad0949174e2ec86d10ba549160d092438e2a0d22920c75b0fc548fe38b8348a3931c5c8e4523d81460fb291dc759017d48e643c85d6a1db1c5c87652378d46129291ac7e510fd48ce0db84eca46345e43b4522f836e2272916d21d09cd48ae0da84eca4531dbc3f1522786fa0eca876c2e121d948962628164a44715ac910c5b10bad487e272921d90a221f290dd135017d48664068752a42f031c03a52158ad645b2909c5b7044948462a991c2a41f02fc89a85d68eef1d643bb520da22e1fba905c6950909482635f920790e6212a8f1d20523af442405f51c986921f8c8ddc85109c9465e3f88782a3131ea43c25173820e049a8b7c85b1091458e02c805b0331454639d8782a27305ec42e51358eba21fa894c02100d9449e29791f0a16b028c05f4b1f8962138a531c7d710a922e6074860d04c122de1b191c8916b070c58f48b3899e44d21b6c35706d9) (ReplayFast.packedGroup 6 0x4ace959826f04e2390a959ce4904f2397a622c2650a2a14342f6835d04c2097c17e833b188a390c7388e5d01a209dc0e1807f26c639843d382a5103e1cec72d841f00aa1134770c3a31cc931162cc85970a1a16340df82790a6209d45fe8e571c8e392c9b182a50f46391442c854527d239522f1c37506ee011402380350036006400b8e591ce6312c62393e11dc23be4622878924024f1c132826d04e63bdc7568ebf0b16178c28685970b324fa22f1cc4718960f941f385bd227a462c2c3850f0a9e09842f18f80988b01140238e5901a239cc77c93e11dc2006c00c911b102e3114132826d1d5a4acc1f3847d084217a49ee52b38a2a4f72622c8172236011401a80471cb203447398ef927c206fc6228c4906ba1d840a7814d02a23bbc08d8e9b00fe4d8c8c9872b014a05ec3be87d510764f8c9598420a7c301149f08ef8a7d3462c2c353e789f610829f1c5f50bf20c129f0c045008e3964739837506ee00d400d80170a5a4f849f393e324014f9e3c4878d223a4f964358d26a7c702049f080f3012d162e2c2858b0a1e1534130830b23154f862c8852d010206fc6228c4906ba1d243a8874f223a21c43c893cf07ae168c2d393c708fe12042e687070b6246a477b8585114214f442d85f10f054f7613082fd27b94f7e2a883a0a7bb4d8c74d47618ec248029edc39f1cc94f661d08e64a7af0e8c72753c78a4e075c879826d04e608047568ebf1d120a949e3850f03f54f56332856ea51f4a3c8794d278b224f3c9e88d270b454f4e1f593cea7a3020404953cf810216441ea53cd8506098417e93631c8d4f2e17e93631cb94f2615281faa78f0994139825f054a3afa985c65b26154f16282850307e20e849e1c02107c9444e040859122260f529e0c0391c614ed69da81d68f2f1e5c3c54a4588f229129dfc71709c94ef6299804103ad4eee13693558a6601049aa53b98a6217bc0ea93b7849e4ed68c38788a76749543a287daa763035c2fc8420a75f1f9444d53ad910221b26cbc2510f6e1e12629c66f11361f941a340838e220d1a026c1c10106013400a4c4d98a6090462685330a6230546d68287051a35bc65181211b2d4eae3c98852a753143c2838586a27f45848af85a299130dbc906841e98e7180c145825c989b4e546268c73024231e2639cc67272a44fc626821100824dd40e08c7318c64eac64482792752214a9d5c33b067a180c143825ca75317b406887890f221e3c40b87631102107c89d861b0c3a067438288aea72b0cec19e828925b944fe108833b067a08046338041227e1e649ca92dd0bd2099414287350f1e22046448c630cce186a89fcc4d18ce0104108820127521cd43c887f1227e010410882010e6a1e443f8833b067a3224301836f04c62fcc1d3914d8036008c8a653a986760cf4132827904ba180c644539f90d64e7a9d3c59303a14e9623f83d6a74705449b2445988b2168a9d0c86b18094e7e1eb8097095e4482602d1210b2230129cec33f067208fa9cdc7a70e9e4d928a9c0a922a5091619e833905f108461088ccb04894e660208bfea72f01fc69c4c218fea30826d0c59523124692694d14506dd091669482451b42149c2928cdc9b4336842998cf8848b34a41228210a72b0cec19e80dd04c54d3e3168686a6834d3c52952b58cba2b9417a8d6ea2931a3431a4d138a2a18d260dc041256a0752122c33b067a0cfc1228c1b1a26008c131850f03ed344e19e833f03e9306e19e833f03ea01746054c1586760cf46d693691aa90916122934118712c6603f8092848b4e541229341182909161229341187d091612280411a264d0458c8c1b0fea0eac610c7e906dd2c66689833d067e07d40fb9341009600842868c1b18420f941d583eb10c509160208357272e07142c88b19048a1e0c3c288590fe21e4c435914906dd4e5e689833d067e14f42a181fd00ba306a58cc0411a26075c3c887f106de0eac9a08c1a848b0cec19e8249048a2c629cad34117fd34a61088d29067e0cf428181f6a7274a3c2b953918b261e1a9c6d38d260b4c145d5538f8b2a0f529c6c44d08e243ea9c5c50d07c934a610886ef067a1bf419c8d2906f24d041e18d2d0d1a22446085389889e4e1e06885ed083d348629182711a414e161c7841f2707445c3fc52918a4e4a4439a536f88d62f7a97cc9eb08d627b2696c6ef067a1bf419c8d2ca2871354054817a8e5f1fdc3974d2d85f20bc431686849a530cf419f801703e9349e1f580b9228534862f7937a9a270cf419f855d00d207f2665c33d067e46f2649c5810d09301604092f9012d08469c18d13180a324c1088d2718b314dc1e188028423332c2938c590f1e22049c18d13180a324c1088265088234b4690936f26f531666658c59042209949008d28a707332c0208533042209949aad16126aa1fca9c0d2b702a54de61d4836ea6ef17942064d1b8a4e01041d792b503ad343e2a183889a1702142ca83d69a0f020404b4c059a364ddc3c491870f1e22041088265199600f43c8876301ea301468393791a59341e68381a1042209949b7861d0c361c2c17283471a1e1f7c14187c31a164c3c1275377999600f4108826526ee075a9bfc53926fb01141e28378a6f7199430d4d079996341c9bbc52d1a51341e9bb8d2d1a0e4de610882911a1e04846905377a6de332c10882651a0e))) (q (q (ReplayFast.packedGroup 6 0xd341a7819907f61c021bfc045008e390c06885ed06ea00d400b835d01020dfc410881b222e201473885290b224f3c1c281c31cb90e161f58015070a14021bfc045008e390c24392b304ca03442f6801b06ba107c1bf8bf7089e396c287853d1cca0704130855105fa39bc72e85231b41121e02280471c8603442f683750032005c7388487103e2024210841f08fa11341f38e671cd64f3c22783eb27b5121e0228e710a52011c72180d10bda0dd401a8019002e0d7444588a30c3639b473584871cde18ec7338645083e2fdc22785511cc919162c880811036445c40293cf08f20fac4b587370f060e1629e838527b118ee1f384b908ee11e45bb44878a464dea1bfc045008e390c068841f17ee113c2ae8e6481ab07842f180d506fe121c13c85310bda0dd40228035003248043c487910f1e205c44084210c3611f42c583e704f248043c4911d037e1d0c76d4487806a03542f1853106fe09e40df85ed008a0d7442987890f221e3c40b87631102108420f913b0c3a186c2688107029e05340a887050d2a162c31e86bf114e22ac41287d908ae121c040873b009e30b40bd458b903e11c420f438780aa07aa1bfc0d50bc614c42f68375008a011c01a801706fe4acc0eb87890f1e205c440841f0c361134729844f0cca393c9a28e5486ff178c29885ed008a011c01a837f1c9609d40eb878f110218ec30d437f8032011c02281e101aa178c29885ed06ea0ddc01a801d0036005c1af837f21e61e2488d8817083e1134729844f1c9e0e8c28786e486ff2ff45fc837f0a3a182c9e483871c890dfe29885ed06ba143c1bf83e71ca20a0c29e850f037e098417e8da11c8d0dfe2f6847d084220843d486e481ab178c29881bf03c217b41ba8377008a011c01a801b0032005c1ae801101ae034406a8e4906fe1d243c4886703ae43cc13282751c96162c1f283e7227a395c322850f0a7a4f343d188590b26391a322cbfd17f2191472a820127923912322c5850b0e16f48c5458b8a62075c13a8e4b04ca43cc728858b1cad181e2a993c88b172ff45fc859127a207442d18097033e17340a9858b22f239541a587dd0ad6491459f437f8032011c02281e101a2035c72480110bc614c40df85ed06ea006c00b835d082e446c88e88170c8a09d47258e57279a143c3038ecd07ce39442c893cf07ae1e1c1f584190742393c22f837f16e53b362f68375008a011c00b847d083611341d18e4f089e394a322c5ed0a6200d4023804501a2075c3c788810c36191431d8e4a8c8b006c023804501a2035c724911b0c8a1b969e68e568c8b011402385ed0a6200d40eb878f1102186c1ba83770a1e19743728e528c7719a472941e18bc617b41ba8377008a011c01a801b0b1a143428a81e101ae03447248e430a6218ec3c4878f2236220472986450c361974372c6650b0e3952322c26504c20bf48d98e468c7714c45fe8bf90a2a14340eb826504ea098412f8e4b06160a9472290f3070f080472a85870b0a17748c541e18bc618ec28a858d0bda0dd40228047006a006c00b835d0c8a390c72881bf0a6202041c3878903ae0994959827504c2097c72582fd054a391c72291b321e636843d381e10e750e1e286858d06ba205c3c3872b083e11341c393d68c8b178c28685ed06ea0ddc022864504e21b945fb8817110639ac6908e6f1d9a14a47384ecd8a1a186c32e85868dcb178c298864504e207142c685ed006a0d7442987890f221e3c8c388170f0e1d8c440824f083e44ec30e861b05a63b3c0a787050a8622ba322c0450c8a1b9476693ab1d9a14c413c80450c8a1b9431d858d0bda00d41ae8821111a1e1420f861b1d9e0e1c42987890e56020476f4ecf86ea005c286844d074601142388ece9d9b01143228e70988b02049d24bf786ea011400b841f1dc239aa372c1bf1ce1191602286450dca06fc72e46e58a5216342f6835d17ee1b943c34bf78c8a01143c488531cb91b9632280350c7614342f68375008a005c1ae911d102e107c22683a30dca1cac1c38e651d9a1d0e29488530f221e343a793e48dcb02047494645806a14a42c685ed06ba070c322810982121e1a322c07f038600d429485150b1a17b41ba80450036005c3c488530c8a397a084c07f0386446c8d98109042d18ee28a858d0bda0dd40228047006a006c00b86e50c76390c7388e5d01a214a40e1807f0c8b4f1c8d982fd04c20a0c7308045008e390c0908e6a82130d7440b872b0842107c08480a503ca0e1c8a087cf0e8518ee3728241002e006c01a8047008a0ddc1ba8c450b1a17b41ae81bf0a6219140eb80d101aa1e243c78bfb17ee395c723911b0f0e22048c991b30c3a186c2da86970e0a18ec42f8e918f9e0c12372c045008e4f7432280d701a23922322c531002e006c01a8047008a0ddc1ba8c450bda075c3c788810c36187438281bf0b1a0d743c48787102e1434210841f09a2113434a83a327c21914748844f1d29191632281bf00fe464c39583370b6a042405281e5070e1cfc37253e19d323b5403f83870e554f7600b801b006a011c022837706ea3114286858d0bda0d747218e711cba397c0688529038601fc9e38217043a39ac770841f1042445c3db80150a02093c0f2829903fa396a770c44d089e3b829e3c50d0b1a0d743d387a3103e1cec42c841f089a0e1c7704c45988a) (ReplayFast.packedGroup 6 0x366c3328da51a2e330c23f8d5b1b2a0e9c1d68d4f1b16143c1ce4cc39986366a6adc54503821994291835b08fe36546a78d5b0bd2215c3988575040233826d2cdb11b361994291835b09b6136426e91e71b16150c661847f1b2a0d948c18d4f1aae356c2f481c50f0e220c30d826f19c1330e26b84db09b22f4e9b78bd28e6b120440483fb0a4a00ec8b087f30f26371466186651b4a33cc100873504de4f646b04da589b6137469191e71bc2348c7018c32998736946614dc989b6137469191e71b7937161fd8dc50a8a150c6a64dc587f6383c1d7803b0a4a45843f487f51986110c6a7850f1b8a0dec6e48d311bc22fe2701c0431be701740394de197ee0f2a6e4c4710e59371626d84dd1b9a0e741df8c4a9b4b149427c85450a86353401d84db09ba45843f788810c321ae46b4cd2b23ce37226a6c4db09ba34c48f38dcc998700ec292835709b613646618de522c21fa488e8d4d08860d948c18d6d038a1e1c2c88e249ab7135c26d84dd079e2f2e5e7846b1795353e26d84d91145353626d84d909f617a462288a31bf1330e01d852522c21fbc4408cc30885350606e82609987149426d84d906ca460c06f842d0bd2186430d86b91a0209bc6b5480989020fec26d84d91c32148c4048cc31b3e35046f78365230635946ff85ef075e19948f8826f19ed35062408cc3082e110a67ec0b90b9a104a661c3fb1c321bb437d84371bde1a146ff8665180a113c6e093d7186d301626d8bae9013202400080050076367c61b843727ae37bc6ff8dc10bda113c1d693849013136c26e85450a8634948f38dc0890306140c68481197a32bc0b28809198d21ee2939166901302041fd85210b2220246598435194e00ec8b087e90fe61fb488e8751273d20262c8835b08fe31144058807223a1ea488b87e910ce4ec48d38c9d194e14e464d860307f6148437686fb26c6448417e86b10516097431a832d05da1a32240c3fb088210e4602887b0b26120464282fd236645543d38d951b1e367c4048c448903164c290807f038610e4220848119fa37446c78d5b0bf200ec8b087e90fe6205c6614cfd99fa365423f8c45100e445c9d88d5699fb00ec8b087e90fe61fb488e8751274112062408d9e998710e46e8835d1baa136c26e80d7083e0054227804b1b6a0e7c1df8c24990b180c06e828d04c1301669e8d411a96149401d91610fd21fcc3f6911d0ea221ac6028d4e890337646f7808106ae469c3f4911d0b220f5c24093cf0fda21ac3f987510076148430893d1012e30f60cf913090f7135c26d84d91bc2385c7048df708fe2ea42358bb287f721ec9f28da5190a00ec1fd8cfd0a6630f40a58d4d198610e46f991610fd20a5440b93b11ad203749f181009a9b30f49f28da519fa14cc642803b01e64ef43c88e030fe24eac1b74c3da7ca369467e8533190a00ec70e8cc3187a35348b04c3d90f64f946d28c8500760fec26b84d9086237cc70180d127560dbc61e87e9102e1074235844f171a0efc6e24d4d9c3a384c66187f30ea24fac6a64e1d90f64f946d28c8500760fec21c843f1be6384c70193ab06d61fa43f987ef102e1d444208097096a0044235841c9bbb48349d8487ba7ca3694642803b07f64f741b587f30f264fb4709843f198621ec07993bd19f921ee9f28da5190a00ec9ee887b06d61fcc3a88d0690f7377443d93cd1be52fc63f98751012d21ee6428d4d00fe070c9f28da500760d5c1fd8bf1099a4fb4709843f1986380c08f811b01a238741b887e90fe61cac3a8807f0076455404b809302721a7443d809f225d4fb66428d4d00fe4f749f28da500760dac3f987511c3a14ac2c98097095e0db29f5cc8527ca369401d93a2a7bb4f949ee8da4a7d34d949638370a7cb0fec9bf8c3c871b01542a5838ca7c7010c61e530588ee2f2a41dc4d709b64c123cad1d90ce50fee3ca84d709b60fec70147958dda135c26d86fb1c061a1487d43fb88e211dc5d5404d8bde1d94297835704e21e54067861d0c36067409983fb04a2093c2578485020a20d441d87c30fae1df4987804d24fd47f608381a908d61c248fe84e2915f0b9c45753e180be46329eed3ab1c054f5e26d84dd27ad455e8ab87eea7574eac1d48dc4a7b72c0c50784ad16014f669d28442a7af017c1dd839ea79b136c26c84dd07c60f8401493cb8a2a10b29e3c60304c14eae26d84dd074e0e7c02f8c3ca4f349e435d53a589b613643d153378c520bea949c041266e45828f6d1ed0c3945263019148a4f702a4949524f89b613645d484ab176148e60d1921d9d9e139289fc8290fd544f638a85b103563b8672783469d9f48742eb4ecd8e961cca728c7150689393e91c87e09c93223c637d2790d7930b600b850306f12fe632e84d709b611dc5eb4bf780ba25ae02188a7818e01b2451c0df0859216615282f0903f11c458747a386ca460a3a1c23905f51cde14c824e8dcb0d2c17a46bf98de479c62e464580be0e7a263c71d098e48aa31dc70b0d2a49ea2f1c5910a0314ac89f448784e245021fdc5f70d2e09421c2c069249d0dfe8ec866e869b1c7c34641e1a58615ca06ac04501aa39ac06a8045008e390c2f181e1090e09dc73092b304ca03445ff8c030bda006c00c8417088e0dfc73383e507ce11f424984c1092212fc21088210f520d349e58e70869b096c19682a9054e)) (q (ReplayFast.packedGroup 6 0x87468c86bf1a7e01fc0eb87892236461c10b84fb0e6d13be2b0853d0a8a150c6e893e109de37da602d3e11a9d13be2a285431ba213bc29e8d19180a09b41398cc31a863712686c2a504be008c9e44cc389b6137468644ef8a8615142778dc88e6f0a641528d59019e093a277cd1b1bca150c2a2853d09de330c0768737089237449eb8d4f9a32350e02e93c8998715142a18bd38ac237da277c5430a8a346c6a6866509de13e426d84d90ac20d948c1873718a2301421b8bd28e6f150c2a28d1b1a9a199427784f90c36220c8c3853d1ba2350c66193d71a3235648e180cf0e6d350e33284ef09f20ebc8f94d1b8a86151427784f90a7a136c26c8d1b1b720d948c18439086a18046a78cc3085a00fc1d780cb00460dbc8c687e91a32307c6ac91871c11346e6f285430a8a13bc27c853d0ac2346c6028d4301a200f46e893d71a32470c14c82a51ab24ed41274e098e6e470a68dccc31a363012701c0ed1bed37962a285430ac237946fbcc090d7d2f4e661804117a537962a285431b8a37860908dc89a1b35648f38d0c9b73136c26e8d1f23ce36e26e8c4db09ba307c8f38c069b8b136c26e8d7523ce344235fc4db09ba1afa6d2c201180d301626d84dd180935ae26d84dd0c8935a626b84db103f11dc40f4d43888231466048c5099fb0eb41d58d9a99d3070c2909390998f4afc0934c09814e324460480a707f6334c6638cf719d2338421b8ced19e633f42208d0499fb148433285ed274e4eb46214ce999e63094682803b0b2601fc29083af06da0dbc8aa87e90fe60bf440b8751190a025c66a84af276210e46764cc799a6164c03f8521087a338401d8cf3075e1dde1b686b10eed310e35c8618984b0d5c9d3915f234d30260538d0083a717b430d40a7814e0fec60481d3198e310c61293cd1bed310e26d84dd0a8a150c6b44c259886149c0df84d909ba30942c683e0988701fc01c852709b213743a4878921e621ec1008265188634ac02191d3017202440a583e3193700a40804c2586ba446c3c391b30bf217b417e8d6b190a38920e9c0a707f6074c6a780390a4e135c26c84dd07c60f84010850d1936173411e8231081e07e41d38c970402309264dc4d709ba104c0638bfc83a730242c980a700720fec29384d709b213741f183e1003200a42828c9b21e64804100826503a633f467485a30b9a15ac209836f017234f63f98751163133f6220843d26fa30dc9d38c4a9937164c26b84dd0f221e343a7886b163233f42d141d390de1d3c0e993649813029c64d83fb0072149c0df84d909ba4f341f183e11a8600842c6850d06ba463469f854318121e243c887870fe217b48b08d51088234f2604c0390a4e43cc1008c0917ee342261ec05d114d30969c990f297e303740804adfa5860dba3bbc4d709b2132c0a5848197e245820f5c19f0eed029e24080a708660fec56f8dc5087a30940f585911b4a0fec2908433037e30f41ad87890f221fc48b08d951b62330c2f68786987b06fc0f5859101020d6c6d283fb0a4212a48799201040233a48b085e30fd21fcc3f6856b0ac644743c3875110d60db49e783d727a2025c34a861518793716240843f014d35de9eb8ce499d330645fb8d1695bf36940f58ce9087e10cc6e883fb0a422b7c37686fb051e0d2c34282fa95bf37942f683fb1aee0814333827515bd369601c803b087a33826adc52721e507ae1fd86ed09ae136c37d843f1c4a1a140f58e08995f031c2074c2589b613746708d0519da33a466983570a4a00ec2f69161038616543f48787180b15142a18be9999a479c6724bd3875e47c2330c1af0e2e0d1c8ae91e487ab4b1c1b740a78902029c65c83d5194e0fec1d5837b0cc219743328cc9086232cc227883a8cc3329c01d83fb0a4a0dbc3f587311a9e135c26e856f0b9a103420980c707950f561fd86ed0df610ec6648cb90d0a19942178c05089e32ca0f5c66521f5029e65580a7194e4f5c5fe40a7995e19846638481195e2f4c26e84db1956479c64b81c107f6353c01d852522c21fc41ad87830d32029c26d84dd074e0e7c02f8bfc814f137426d8cab23ce325c0e08d4f007614948b087f106b61e0c3f4911d01020f542f184dd09b632ac8f38c971a9e2fa426685cf0ba2029c1008c90814f1fac39887e9221615d431c885d10260fbc05380a903d52f4e1fd86ed09ae136c37d84d919723094653843b19921a143328bd2984b0fec65c80810a4a00ec1d7836f0fd244741eb86618b22331a240c185031a12043308cbd02ca30926a7c4db09ba15142a18c9723ce32aa612ccc907f61bb426b86fb19721a143328d5b101328f42568bbc8e6b28bc2568b928cc312044048735184a198421b86ed0df61a146a784d709b643ea6adc4d9176d353e26c8deb08fe2eda330c80909021cd4612843707f6136c26c8d4f1ab619943308deb08fe36940d48ba909ce06a415f884d0ed645ca6d2c4d709b22eca6adc4d709b2383c6fc847f1766136c26c84691751353e6a786670cca35fa6a7ce0f0cd6361a612c3fb1bca353c61286651ba9353e37686fb0d0930961fd8dd5086e37446a78d5b075a30949eb8db49ab7135c26d8b9308d62e226a7c4db076e36d420cc44f175d0e0e20c83830e55330e26d84dd0a8a150c68b91e71b151cd6404848107f61bb426d86fb09ba1a1439a8d8f1b62) (q (ReplayFast.packedGroup 6 0x4acc739533d8e22069c99e53a3868e4ebc33952db8de61bac96d437f8c2e0dfc27350f59dd643d476253a1861209825cbc47508ee2e5a337c7050c2e19ba9cfc63f020a44e29c9c05d00b60af29c8c70f035211dc273538584e23ea29bfc2ab03f54c267358e630752399292bc47124ad49560d79308901f006492a43b38766203a99ed30f267a0d1a9bdc7f5071d4ce60d39338a6df0df422b52c7812a4b1c1b4533988ee4c22998c0dd04bd4c2638b928da51a480a96dc4c30d95439e33390e6a57f131420952a581c610b23cac47301331e5427340958132000c04a43c18782017c9ef529f879201d292ac02100dd47e6070825e916b150c45a51f380be0e82128c5ef019e09420f0c1e106dd47c60678c04a3cb224c33751c98046098a3b0c0390ec136861ad8da0a34309dc8d051bb83524a7a1b6c52b06d9379623a8de49b6b06ac6da4c438a52310a8dbc03b26f146be13793b8a1e3019487851a7834a4aba8c8c03921e5463601d9160870714941c1518385264d328a1c337228545f60d691c8a2d70cdc8b5517380824f028b3c1a124a944c61ab91a69113070c4444853837e214a897c07f2243164c10b50fb89160f9a70ec65b25b5384e2a6854f0e01382631f82a09c07139497383ee9bef05042514deb84e609dc7394de5859e4c2247ec56d0ace23f26f0c067073d37560c3817f02c937262aa83a09b73018c0cc4db5868645f444b4d4f85d607da6a3c211040207fc6c04d43a52a098269fc4dd01560662698c1a7024d34ae4d1846b1369348e121827e9a3f170428e489f8e2e227a68dc0a30b620fba68cc1b925493426044849307cd330e37586f30d95322638c868498fb18b43454c5d8346054a602c5ef049d1b9613c827119a90e0e1d591f8801b029c1ac8185031a136426e8561001a10d43728c7d1bd6302401b80ed087605946ff81510e6a30146ea83e31a8e01e40e18097146e28cc1c18748980b11fc51b46e5801a1b945f3c53908764df461b46e5814e003426b84db030a063425486e5089e11040b28735175617d626d84d90be91cd626d8a348dcb003421a853926fa30aa006c561001a302463e87350ac20034628843918121b9429280a719fa318463b8c570bf2035c227804119112e2622793428e6b15840068c51014e33f460486e50e6a1e641528c7d0a4a13bc62b8c65008208143358adf236d20ee143825e8d3309b467945f5895a2ea22f8c6010859003639a85f109b613640068601085a006c61e400d8dca029c67e8525007e0dbc3f58731001a17d4277856f0ae619741738bd31afd17d62e685f50be100362f886e5014e33f4292803f06de1fac39884ef001a11c42b785cd0beb135c26e8b88801b17d437280a709ae136c5d58cfd0a4a00fc1b787eb0e62047c3f487f509de0e241c7804f001a11dc2b785b10e261394424884b101a21cc1f6835909b613645d4861109b60f3c3c38699107618a48d48bb095db135c26e84128beb03b425484448be31b940538cfd0a4a00fc1b787f30eca03b41bd8561079617c425484451866136430084db085a032c1b2918309ae04846098c0d180609b407a8c0505222bd22f8c5f1086230da2f8c0a706f615841e586e519fa149401f836f0fd61cc43f488170fea135c26d8c331856113c0688b87035213bc266847708d615bc6158be70712107c2d887130be217d48dd46e59832136c26c86e51b2a1804216801b187a1cd2372cc5d01da366c05384d709b6105c2278ce10dca048408f8d7305222c3c22284a923920d2c5764c5d8ac230246354c458c0618d25fcd19f01e92f4e14891188e6b1cd4691477788fe4f9c62247358ac21ddc5e98d170e6a302462e4bd397a6149405383ad06de1fac3988777014e0eb427784d709ba2fe42b785cd0819301623591af01e618b457c4bd3808233325c4c0c708251dde05383ad06b213bc2b08d09038631746048b891a5614842c98777087610bc6988d1f01a2113c2f69331083d1dde6848d2b0b26317403f8c09006e1ddc68b4b898ac231746048d251a12029c1d68b891a2e149401f836f0fe631743a893a297130f146034735814e0eb407686ed09ae136c0c2818d0df613642b08b891a4a31740b28151144e28ac514846909561cd451886290d092e2605383ad0dda136c37d856108761a145e98b89085e113c68f4be9837e214c8c8888897a734c43328d228dcb1bb437d856104ca09e4139826d17a634c46c38d6d054a1a143724bd384da09cc132937f1a2e35cc6ab82a50c06097c00d805d054a01b40fa823305e11fee3fd87908d7f136c26e8be8814f374426c84dd014e143428786bf0e6e346402e8ce5037e149c44683a7078a362c0208bd306de1fa43f9911b0f2630141028dc50522075c1368cc3054a07d412f821d005234fc1f488891b69301639b8ce5111a0f146c58041074e149c99c488d818e135c26e840e8e6f0efc6b546bf814e144426d84dd0ac2353429187370d7e479c9eb8d6b1b92345c1d386651c06353439b84db09b23144224803f230647c41388cc28e6f136c26c85ed0bde36e48c18cc28d7f15846fb8d4d19ca09e42918dc926f622343c981bf10a62f4a053d3e119ca1afc39b8cc3180a37142b08de1014d1cde9f08d1900ba064c37d82410e6e0ae40fd4737a7c234648e1925b19ca2f4c01e826d0a4e) (ReplayFast.packedGroup 6 0x51f415054f18dce1bc43445469a8d2453aa47c70d291d4ee608a8e1d226e4dfc9dc54ef85f6453aa76c629191153ae2bd857722ed53a640987ae801b00341fd525f8e2a497c1a243c7878e01146f952398e2648e2a73c7130e122db28dbc52b236d43c607090f0a96314cca584b698e1e2da24e1c1a51385514e3869452a7ff0b4c9ff44258ca61092933c5b724cd507e352941ea7db196c9f6537f8aba4dfa229c4d108a5365e0e28d968b1703442c552a9867e4aa2767cecf27f9539685b8fdf040240c26e4c3f71b91411e823820504063eca823d00103fe411aa5ad4b505ce0b845aa51fba2be0da269ecd3d06dd34ae0d491fa901320245db499f9a5611dc238899e8a9b153429b8584a9c7082ca70c79d0fbd537e00e802500e5537655084711529536e1c98e1ca9b304ac9148342a9af0174a5654d5830e128aa69c83f0fd9526e044849902911cbe02a872ea19b43441009040a0773d2c7ad82011f153fc681d8ff104024332a4cd499293553462ab81f6a99f11ac5b054cd88d62d3290fc2cf163946262ca918911111756389921f0ba922ce05488b2a99729ac1728a80a80f11dca035235a46a518a82cc5910b264162a64ca6b113e29faa63c2870579531671e82031c55530e53682cb14c13a1e7388ebd03fe3a1aa60ceeb1d0208047354e95a3263a52a5fca6d113e2a2a74bce97232638f2a5ecef51ce2080474354bba46a490aa45c1af034627da91ad23529154e3e042938e9d073a0c73682011de1454602a9150a97338ac1008e3ca96f11ac54354b5951e0b94536526fa77a49bc9a454b38a4e43aaa55ce851cde396c1018e609d0b52ac10281ff1d0952aea558ebaa96314ac292900aa95f149c2968533219d52b62ab81f8a957080473c54a984024a42a53c5ef0c39529674b82011ce9528e2f6861ca94315ac727521d8e264872a4fc2e1167d527623b8b7aa9372a0423b8a7ea93311d423c8aa0a92f15b42b58bc0a24f00fc89354958a664d8294ec59300fe4a7404954938a56461250dc1a714353b3e3898ece9c9f1c547279244a5cf4b9c94b5491834e0b94a314a1b8352286aa47d3fd0ace3b3aa46c5670bad4cee299933aa9171c542ea5489835e1c5c273915d247d521e91a924298a71c4431f82cb18a5521623b8a2aa9071a5409984af0909298e9418a6324fd520697884ca86ff1c3c1bf4e918b2e0fcc1f048619d2238223ebc3330c7e0b1c12188610f921f5ca3fce0928fb05bc182547b897e1b2aa3cc47921e951de23c8128a8eb22e4985547380aa07b258fc70508ee2c7a663c471198d51c631e91389d233a443e0546f82fe13b2929c4bd24a52da63888b6895ab028c0508ad4a87b50f45ab49c3834e06744e1546d835e139a04cc70f0c7a11a404c44bb89761b2a9f7c05527dd51ae3848e02a8d322e489b54218df2508468f4adb88d62b6a56cc47708e22b6206fc0df0885519e45c8c8508894cd637986f926692da63828b68a82f00e4a0b5207a15642dc1d590a0a12712c49034f9f9f3e401c1369092a8cb0df45a654638e2a0d1aa30d3c711721122a2fc0a50e55517623b847912e1516e4ba84751369516628985170b954f362568b4e97ab4f3423b847117a9515e7a882711fa55156301825ea8a71c3c3888b64a8a309bc7bb544f884e118aa26cafb15f212ac57b4f999f324002a25c4cb085e129aa24ce1d17ad511e2aa839ca60f140ca234bd7a60e2f5a33ad41d0ce9286e0ce8a1a998f041c66354418c065102a23c5050b9551162578bb2a887165c1f253fb8c7a0df49fd8456a883506c224495d839225749da893ca86b0b94a1a543f826605ea580c4ab160150f62578b4ea83f1304a0f543b8dd61be464954398a9a1612a1bc50f0a2a172aa1ac10708f21c4493553dd833a0d1c3ef87e30ed61de49ee543385ae2c1aa18d33f0fb550be15c82b7022207e2a15d42b057950b60c38076a857061c18854298726117aa13c1c703920ada8ecd1d90ce150960ce84e3109a212c3b5917927bb4f7409354238a9a160a967d32102624b3aa10c3930849347e2e28d1ea3f747ec092541f885237da663c1a701e6331aa0ec36506c2117aa0dc1c906ca183428e4fcf84e23f3aa0cc0670579505e29690f28ceb441c23246718cea1b3c3384425884a117aa0ac425226d504e5bb847917794cd6253818708cd37960828de48ef71a5409986bd0ef6054a903d20726694ce61729338a8231f0c150540f820e0492766cecd012d48c69188122a81b00a401180b6a817045415e54098dd61be434251dda3ba1392a03c46b152d4eae09693aaa80b05f42514b97972e2e4423c8be0a80706c469f466189621982a00c4c308954ffe0828e08a7fb1c4c27353e7a7ce1d9a9fdc17507dd4fe60209160a7ef18fc1698672a7eb0dcc9f9c6330a754fc6359885aa7df152c1c853ed822a0aea037c02300dd4fae23a9318870f152c1c353e78f7e0a8a846cf5704de3d8a7cccf9904da42329d0c0e527414f960d0888ea7c720cc3ee536180722c649b090f2a56703cc091412da56639641368eac825304b40b48128a7bb05bc0a953d984f24d523b9c7090ee54b0e9618368a79b2f842358bdaa79301940fd526b834e49aa9e0c2711e894ee645c82bc8f2b1c3c3ca53b5828e0c429bfc06903f1469e032937e8b5318fc2d491a6a757))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec46b852d0072073c3c6886b0f221d3c4808093033e45640bd870710b901464fa8a65001f00e40e78789223644bc10f85930a5a1e34435918722161e4c0e0936122b2067c38380d303da003c028853f0f09034e27c8549049e2174069817a80270ce419e832f04222fac0e08cdd0bf6099419283271a72319c6d393970072164c90091930f121e44110911b230e086408e8dad0212004c6b7828f1946033c602829f03c6076c39d88d711e224040a783430d6a50c2009c59324021e2488d82190f1a21ac3c787cb0f221d3c8c39193043e0884296803903fe004a084c11d1b5a337463385fb04ca369c90087890a5a34e42c980390422070419d833d1aaa4dcc2b98d9106ba17b408440138b260bfc18085ef0536093c009800b01a61d04174819d012206ac508411d9a72369c2c98c67272e33742fd826524021e2488d82190f1a21ac3c787cb230e08448c9821f044214b401c832703822fac197833d06720a2c14a82911aaa328c6b782ff0602033c0ff829b049e13f42f9872b00a20474174c17b0fc621741748b2124861682174c70b0e0a0ba22fdc5fb19ba19bc136826f04ce328c6d691831add19be2fd8cdd04220cf49a68d6f03fe0a6c52945fb99ba0cec19e83391aaa305462692dd04ba00e465185e904f24ad49ab457381960cec19e937304b60a246c880d1194514fe2f9913889370fc41e043c78a5a1164a0b43038b26169a163d29b26c909f60e1807f0e5505ce0e0915080a7014c67b416789b613741dc956e80a7320401c8c3700a609f41e4888d186d014e61b84d909ba0c0c6cf80531bb20f84282937c80a730dc1818d9f00a6149c9af83fa80a732040408c370606367c9eb8dc1007206fc8798167058e014c70c4167a6be3022029c173007243cc3c788810f221d8c3c4911b01020d640df8bef099a059c13c873b01ea18749ab805500a6013c0ce814d0efe05ec3e787c7261e46bc99091a51a950b1e3c893d71b820d6416381670e76015400683c71a490c0e64080390a6643cc3c887f12262385a163c4411979059e06880cf02cd09f61fd8201001a38640b9827d04f24d5c3328dfe84fb302464041738bde17b40b3cd65274a37ba09bc49b092a111209ac2c7048618fc34b87050c2e51f4a3f81670f72224c450888f1a4609f4337866d0d7a1aec01e81bf0a4212a49ff87d126424504182830302e205bc0b98135026e164c70487d70f8a1f242e7853f0ae615b4100847708e223a44b287f90fee445c2fd885691d32544474831f12c1254668c895092cb259441087850bf710742fd49658f52005410b873f0b6e0e224a8c951081225922b9c03d21e61e2c39884790ae54ffe12187c327fd059e163824302cd51fe3df87cd28fd457698c915d28c555e6327845eaaef179434655758c56188428e5573867e171c38055719c5a39041378e28aadf15441ce556d915a1aeaab5d4d3096955a651580f315f1559e352851d07b6129236fc56d0dbd55962698a34aac717fc3008df6915b22b43f28348a75f4ebc336556190ce45622d4c2d30b5101ce0218072aabf4adc1a3555d8312129aaadc6a3094d49960a392648d4b1a94354851caab3108c5d946df85ce1b7aaa3c52f2a8d44963c994168dbf1b7c0b681770da64492aabc54f0ca61472aaac22f26fd554ea9b8151100e210425a553daa7a5512aa8c423173d553e01d9537228e0dba41ec3d1107a12caaa6c71f2a25552e3909512a5131fd46878dba877701141dd9288aa8355043c4553789aa1344a9b5549886631d2906d20d06dd551e1b7920d2a89456e2c8915aaa8b17b426884d3083512ce26884cf0965550ea9988210f26214aaa0c5ed09a2134c40b841aaa7f134426985ed2a7e0dc2259c6b9096554fe906841aaa7b205c413553ba70654caa9cc82d0ff10f4626a84d10b220f42687c4d509a6343aa9bc08107a50dae01f836b241a54caa9ac151096954ce26884d301a21072a98c3d3107b447441e552f84ca49ba95ec5f9049d0f5e2c883d688af4ff495e8456a7f702a49fd518983864622a96c33d0ca21c022d4c4790b5122be0d288aeaa571c54a7e445b88b634fa034c0692a55549e2bd85770a393dc6a93827904de3dc2a95c55d074154a632b8464aa4f3d2c1388fcca6af14c49ab4ea19d4a3a841d48e9e8c0b18243028700aa4b154c0fd45fd8bfe17f4380552385c21c549915521835602fa909c0f701f602c26bfc0a9242535f66bf8d7d0331547e2db81db112d547636e8672a51b1c540d7928caa371934325851caa330d1c0ba87df0ed65432a8bc63d08e219caa8ac651022a4fb423182bd05d622e2a89c64f0d0954462c0834ca64706ac99180beaa1f48b48b6550d834a04aa914d22928c554262bc9508a6331c4c98c550b87ba0ff2a84c57f22ed541e35195058e321b2aa81c5b10146483a9e0c6dd0bad3ef69e08fbcaa03187c64454ff842233bc1008e00a5b3193c23242c185824b62a7ec5b301424a8aa7dc39d288e53e62ac8700904b11b441254f78e4213b2a7ac1c7045553ce0d594ba8be3112c2f8844480c7018c1cf54e983560d22a46c70d29194fee2db929729d208923d8c4d5066e16dc3d88224904b16c438685670bae21dc43e882510264fea637c5b1297521863858c6f25ed05a62cc83e082cf05a40b38860a8fb1f7c3ed87c30f9a) (ReplayFast.packedGroup 6 0x1c02489c651056d242688e87e92319241e88d956091ff06fc01c8081250923ae29992928a234c9c31a44838a22031c2414511a38e120e241850906be14441b088eb221a43d247dcd29225d23e622486c9088923ae241896e91a314cc87948cb8b6616c44828dfb12f1120e241802711960d2c75b48cb863a23e416d891289072344241840b07fe0d841af83cb0ac223ac465913d12f1232e38a88cb0b62069c77048eb868246fc47c48d186c20d7c1e585e51311120e1b0835f0796179424188d1004e0c7c190831d0626248c47548d186c20d7c1e585e5090626c447f871728da21543f290ec89070d841af83cb0ac2241c2418239045e009c47d89090dab1c548b6887f0fca12160d382e128c5120e483836306ca23440d289970da61b5438a870712b226ec48480a1257226fc3ac8ee31db61e040978483090a26b24cbc90711a238641a088d106c20d7c1e585e5047e23ec6fd89970146548a70cc36106be0f2c2b08959121216cc05085d710fa1d6c95c49078e26241c0d484e6920f1c4c1b0835f079615842f2884f10f2175c2d985b11c32100c11789069c33104c6fd89049c2f152ca39448586c60d94aad445188a21212705c70d014616c42b4920e9c0b11ac93949bf86c20d94082810712664c2c4d045498a3214241af8365088a15242214959845a25624a3c03106be007c1b28445088618b40804923937e248c4a38773136122be3868569115d38068048fd104d63f826ffc7252455152607e863488e711cca47402d8c9e5072013c031004e00b400f85489bf717241b08363016a0ff26f7c14125ad379e05a90fc9bb3194415b91eb285d37062c0954c9b3f367c5454dad88f211dc57c4da785b249526cfc9fb0cc22a421d9c3b324cd05160a2808a9b2312c40d19208853b3dc414e4a5f85ae0b1452f4d6f9f3a3d341378f729acb1b9c3074d5f8ca24caa689c5051a252d96a678b649aab259407491369a97043c5f64d458c9e513a69cc6f90dd61a32692d4af29623fd42908ff299ef4004333900499df439c871466f8e4619ba66ec6e908c5280e5008477140532f6a0394dc996b2a2c23b8a8e85ef193c32d82f6994744c401d92c8990314341f44c798ca20af2633c48b09953136265848b089130de1478100985f2d442348b4c98373f8c3328fe6982b04541d24c05843a4dfa5fcc53318352fbe01f8bf906dd2fb6327846297d703142c190b694a720c40b88484942355d4a8949f58ad61c4c23a950e92cb196ca05429d853a3fda4b0d39b26c5254612192e1262e4b4a480c34b047d23a6115823e91af0764115488d87e23782207c40f047a10323ebce1d08591f2e2cc849107cd0cbe1f880688603021c1fa83e282d312440b441e58bca162205ed3c507e20de400b801927160e82046c0a303420cc426a9463227a1f8ca1f87e110f21f8c409875b0e2a06ac98885b1014614841f680bd0b2202342d3911107ad065692080ba812f51d48a7405185964aba007cc7903ca38146a2807f19de003c01c80970f221d3c04880b90f161cc42968051042206440ca818303160cf419f8339047e17342f28e010a8a15c432e82f315ca35f20f2cd4500fe33bc0078039012e1e443a7809101720cfc19c935129fd025e6778e0500a208440c881950306062c19e833903ca505c70581ff29fe35f434082f2801f381463c8cef0a5a1bdc007805106720cec0a5832d0dde1b2c1808dfb0d6206440ca818303160cf40a89249196a4b7404b8d5e83cb079490043018b263512007c14b18f2014419c833b065a1b247058e050a521ac4007801319de00e40f281d70f1e220421794a31bcd0796028833b067a1f2a028c0511abe4dd40f2828b0512111a0f2c0511abe06440ca86ef0306062c19e86fd06720c0414181e48603003c21d801280a3003c0098051008a30ba028ce051a8a33bc1328c7924021e2488d8325064e2fb4108832f067a01fc8c9936304420c04a7f80508603003c887801283cb35f43448890801f381419d833d0fae382c0078d5f0c0633bc12e826526a9025e13391831af9003e6a285930a560d5c1088c79007601fc677800f02964d943a4874f22361e449b1912f03ca075a007cd4518f233bc03f803b0b261f5c705852b06ae2fb4108819106760654197818303160ce4446911b26c644bc17f8301043e08840f2920124921e443c686b10e9e1fc4435832d012e024c1b785a30522067c38392a31afa0a6c00741e583820924123878703ca1caa446c33b06721e2443381d706060994358832c83cf461c0e085ef019e1e1c39581e718091f5e677833b067a4d5413287cb84f209bc65a92dd1abd1f2626d92988f8f4a54131445d889643ec224416b844e07e2060c45d074902ee05d816b01811ee638687df0fc2225443c93c10ce51d8e05192191a350c1e9228131060d1b5e36b83048e83076c05085b3112e1cee93680be8cdf0bb42fdc6510d19168623a84e68ae7143428a8261285d15264ac8955006514fe31e933f1126545a27ec2e528650ba6385871117890a7e06b92bc853b3dc4840826d1f1d093e29985272149092e29585250a5e43aa0f6c2e116d5078e28685050b05073e289850b0b05047670e937f27d9042632882b881a714dc2a883b90b0d014601c81cf0f221e2488d81c1225e0bfc180821f00a2092c14f829d03c6)) (q (ReplayFast.packedGroup 6 0x4bbe95e81c7039225944da407780ee0cb24dac98308d625ea4d7d489135e26d472892d78ad21ee295ed249256b4ad495e52cf9f0608047a452c9921607240178025038e00740368e871c5e3a3474e8e6104de09b40e58ebf1c960404220814b27d23aba95ec02b03b624b295bc1c725314ad60e481c712263db4957c23d039e4a6606394aa9edb07240e3801d004a01b4a55850b12263db2949c2cf05b6242a942c1c724fb529472e5253834e5362924c34b05e149061018fc6a46318b46e0445b88b64f7a917c96505f1094e2fc8252a453084467c820319b14896809820120b9486678b82011e61248e0c5892298f307240e38c78a127068c84951a38a0e468a228c5b308a116860d485a093eb06a44fa52098d4651ea8aec1af22b947ae0d5952aa3bb028ca904cc78e22331a468c04111a1475e38b946c8183156406046df88f21b7a8e3c64b2a0146fe38b94e6817b0edc05e40b1803e087401580b0809b134402651af83464772849c7092125468e28794408ef712bc3bd4cc785ca331a6d0c1c31b412c7e0ce8b1ea31b0b2c99e5183857e07240e382cf05ce24a448989668da306ac3a987590f561f8444b86d1068d1d1e23881070e8d36d632794ec8b6b16d46da51518ca253b2887c93d0262236a884c631266d43f62d994baa1f709bc9ac50ed91b612c44af50e7895e4bba4aec6910d2a1a5c4ae5009834e06a44af4fd3847a142c2898fd29fef134c9714fd3881616127e8c405080e08fa7b9c03b26c93dc60d0927c9343204c9334903804a00744d0402b920608bc0154f6d8a263d962f285829ea315a42eb4f45838e0d2ca554ee38c5a55324cfc1c9038e259477182eb133d3b8e0e481c712ca244c4cf4ee18c521a2a166cf5104d23f4a015c02b12060b342098231120539d64af846b12b5392605193229c1340d485f82011fc937be8188201216d348e0d382e11209324e2b38e4e98df028c4c449bb8356518a47ec8fd0ad626f24dbc62d05e126a61718569120926960e3898fa97238a24c3c18f045525de99382fa8a23146c28585108a2f06ac637402b920608bc481802b04620b34208402b918e240c015851711be240c1668977033e08b44aa92450fc61d6c85a402b859a1314015493f85c24c8a015c02b0a2f10244c342cd816a1724a7a402b918e00ac28b83e512ee13542d880a3059a24fca7a86eb245524fe0e481c712ca25ec0c4818f057a18dc378865124a60c444c5897f127e1c3408381a506661a7409c9138859b25dc2d884d5036a231c0e481c7125a2694115818909da131c9928d190e061b9c4c7898b12aa0c4431f81ab059a0d1ca18893e934b1bac85949a1881201c2483c907225d26760d281228daf1b5c1504991833a48c48ef492f828e24ba4c6c5c3045526263889322930b06d491249818a921a2c32882f09047007ca7591a286cb067499084b10faa4b3c428812106c90fbe1be880d10460fbc36e936e89c7138c98d497d803e18a43789509191125e62d88904864711ac191496f972a28ac2578b8c92b3151429382010ae9252e326855e928f2be444f8ae8928b01140384939899617c2499c4b1113d152e2a58172925f07243568310923f06840cf88c29233069c1a149058e2a3b82430c1a7245234c23e0c52f06dd1eee389932e8a931c7c64945199d620eac75d45098e3248ba14dce8b053639d2271d1091071120e19881332765119e32882ba86cb1c2427143638e1a159c2d443618df2119a1afcf451eca09bc7b64323820e34c218dc7b504a500c616d82e7160d00b60d691d6804f15a4a8b401f890600c41af801f06ca0d8c221844501da21841b2836306be009c222802d01fa1524013802d06c20d94985836306be110c18d86110a120c8c572450986c20d940138461283a040c31b802d2616142449c8b071296090c28c82a08a1311dc1b08365004e11840bf8363283a1ba42768103005a4c2c018835f003e26dc49982d30886111430880ed0a1226ec3188101123e0c6c4a282431c1214663e087bb1a4514261b1836506be009c0168443088a146428486b1052a18d2470d4110fa120ce16a889e804f0d8c01388331342238426393250a9123861b1803106be007c1b28443088a218614a810090670d8c419894708e22632419c36310c220cc263854890c34c9c4c2402788d60d8c1b2835f0886184423b89a5128e18a43168def135224644ce84ab10c2009a465c40d082a232605583fc906711c44db44a78e164c8a228c7150bad0d8e228883306c511461b184510812129a228c451094f11bc4b744518952102c1ff8107098a130c25c899111c22624464819d130225e438386950266232c051845106620cdc4ac890486c725f401683631c923b8a1b1c361283a0d8c1b28461030e1bc4253814b1ee2132c497819d06c2507437c836306ca11840c783fd030e1bc42538335005a26344c08979132211e426881330e0a1a544b784090816262446488cb01464e7a7b8c4c3005a3b8e4c284771319217697792b725ed20ce23589848e8306943a0477fa70253a2229c33108a61f8c8b3445189a205ec3bf885d10661142724c4c511c124be1b08365261624ba70cc6510d1137ee0d0813302a526fe34a870b0d7921864ce89a90d2a2182013c31f004d26c63289328935b4bd499049978e16069c7244923831a) (q (ReplayFast.packedGroup 6 0x259c17987db0f9a1f8c0e381c9126e25944d184d300560cdc29f803905f609941938325062a041c0d39201138223b44a48791026249fc3a7817b01422c6229fc071057e009c1a5896705e61f7c3ce8173040d0bce7288343137a06ac11e88d283bf3d0c7dd80cf0bde14a43d9402780e20d2c15f8173004e24a41798711068a099414782910fbe0c1c168879d0536081a013c02703bd0b460e481c71e0e3c5477e82d11e410c1e0e481c71f7240a47b0904f05a3033c42985ef276d09361368f54843f1b4441c41df80e20d2c15f802b118e02844c54027847a071c0e4896500e20d2c15f817300560bec1938325062a14fc1838711068a1f7c3ed88950f5635fc2038999004e264a038c1c700e24abc0b981df004a071c00e806d1cb5077e03881730392071c32481df05a240748098f17206a1d1c10f8173038e01c432481df05a240d429690130b263c5c0e4901d0056087490087890f1a446c4359363049a16d4347823f039e0c74819856912411a3e0e385eb202516d601581bd160e234c45e831d0f0e16d44b342d185860b441648b07063a259a324c071038e4aba0efcf6d00e205cc28d81c90a16071c49b81df04760c741908935039e242c31a8569204e09bc16e90c083bf00ac46080a100e224dc49482e3131101c60e481c7122601c40ef864905c224a2324c31d25250a6e2968039121648041938325063a0c543c8878d1276236449489270e9e21ac8b387db0f9a49fc14d80b916310a6e015821d0bd608fa0efc071038e07244898173005608747d590131e2e40d429681df01720a6c4859201063a1e3411f886b0bd717348ac429b82e6071c0e4891300e2077c05c82652591087e136826f1eb240dc22091312059077e0e38f17202601fc7d58039206a072480e88bb005606f4460823d0472087c49a89290e921d3c3a585b31ca2446c3c887db26c648043d58247044a0294399407182e607240e3807103be3eac80e90131e2e40d401c8b190e921d3c88d87910c91087e0e38fab00722c6480941df80e20b0c16481df04722434193832512d2071c94c823911b600ac11e89630b6615847e990ed2472257a0efc8bf063a230a038c173039200940e3801d0172077c2f5829b1f4e3ea47dc868f00e20f241e283bf208e3edc7d6821f1f5d1a3e0e381731cb50a6e05c81df0bd605cc0e481c70d1e39dca55829b1d0e1d1c75483bd07863a0473e91b71cf51a3e10285eb02e6072401281c7003a01c41e49047204e406482683c5077e1d1c81e91b7208517ae0b98025038e007478382051c561a3c78e41df817205cc0e48025038e007480e90131e2e40d40ef80710bd640c23a3c7e90fe6446c3c98649a6c6090c90045eb87920efc1e29033205e40b410fc54306b246dc3f4911b19d209349b141df82e6071c73c417392060c540b9823d0056076c48181df043e00ac19b81c9038e0c9c192831d1276253447788d5138625a44b2813101420d0c4d38ff70fc5077e0ef821f82e60b8411d918283bf05cc11d89030056076c0ef92731259077e4818173047a00ac19281db066e07240e381df1252236c461910f12ce259448f80a112b6134c3a341df805605cc11e870b043e077c469421f82e608f40e481c7043e2594385897b0443041c238926a843f00ac38581db1182077e050893e82e705cc481802b043a0c9c192831d062a08fc10f802b03be076c11082bf05f2102c183453f8056258c4b4893d12ce256c2d9870d0ad2134c29f4307838e07244b2802b066e267c4d7896312d2236c4b3895b12be16cc386895d09a618f48b78b1e84430afc01581bd0cba102c9398931117624a449d88d9124e24d4267923f0e2e12c433086970b6611ac3ed8f71132e0c1c99f85930b3e17ac324421f80560874481831d047e0c9419381db0a16144c10f85831fa649cc49889291276497446c421f80560874481831d256e08fa0b9c21f1d52240c01581db043a072401281c70a260c9418e823f018e52aca5e9285134a0a3c148807f21de0884494894f12ca0bac1d18172844300ac9428221038e52ac148828f03b6231417580250a26071c0e4802b03b64a1411088c512ca0e8c0b9897312ea23742b48e4e82e74a142c9802b03be23f40b948c592562364a508934843f3aa4481802b03b6071c4b694ab1e8a4a14110821f064e0c9418a823d057e00ac19b81c9038e4af44b282eb118a256c4b48967221e2574269810713861c14a3848c58056069c1a187e30eb6231441c88d4918b1c2c49f88cd118a50d446952bd925224ec46092b58e1624fa754c50b0a2644320b9c1c91d5239bc77b8e551da614b42f780cf06b205ca939c1c9038e0bac489496d804a007411e80709207009428981c703924af44b29273256a0d2c98b802b043a08fc20483a31206142c00e85e506f225b44bd846f21e9262e46389551312262a98bd2731fa606dc11e80b909ae071c95e92b5069600ac10e82fb0ca21c8420594df080e52f494289a528b254b427686850d8610fc288832d21de4bbe17e92a1a6c61e9c3a78b18a4e7071c0e492bd12ca4ad41a582bf25de256c4af92a1047a258c3898e75020e49ca950d2b506964bbc0e381c9257a25944af88c3035a00ac050895b057e39d408392a102554bde2359488a5df4af495a834b057e0bec63c810325de494a97ac3170201) (ReplayFast.packedGroup 6 0x36f2476c12118251a760ec8da5180517d601e94a8899b35742278d58858332341378c60827304e426c82c1063e0cac487924f00ae245c160832b11de136409c831f05ae243a160c2c109521bd4376891d12050b0609c84d709b213344818321122a202409c891711da0b042fa44cd8272245c26c831f0656243c92788ef12220b062348da68273135c09c8b3b06320c5c481413989ae245c58182c10272278a160c4d709b22ecc34e84dd1742136c5d581930df608f4117823917762b345a88a8b0b6202a438a82d50582394459487db0f561f3411292e5228104e626b84dd1742028c26c8bb302720ccc48b8b0309b62eac266891f04762d4454581ab05aa0d0c97187e2923f02e4576491d8c521b2a48bc327064a240a48ad3cd143113f627e8b5505be2baa488d3131789243e5a784ab16ad243654884ab1511242e083932e9207135c26c88fd91fa2efc5d984af147123f647a8a3f095628da47ac4ad09622ee2477c4d709b2233e4678b088d331a646b048ed89ae13649ed48e79bf209e467646e58dca3324648826f19391b963728d6d04da341239ac5ed0bde36549d28d568beb17d439a48e59a8e48a2471d45704f2514246ec0192251236e9bf8e1c91b311ac98248d58a5e1ae48ab83708ca7194c087846091a714d43408c44919f2c0458148cd9e163cd41378f24918f09e47b748c58e924d92461c64f0d11230609990e6917f1c4c2eb48bd81421ada36bc4af0dad22ee8888d0a914b108c2304887804a23d23e2c5b312091ed60338db88f6715fc2bc810a8f4b14440b2474b8b0226023a3c1d92382154c006473f816600ca399c42325e212fca1646d78266482c9f193e48d6f06b48f1465388be3874329825e8d4b0c34196468f897213b40bf92f08c93069490d948c8aab1554a7c401f803e2842304c01f2ae916d600f95668a7f007c352451d803e555a28dc01f2425144600f92b08637007ca754307803e546a17fc01f2a4d0bce00f942085a3007c68f429b803e46d2129c01f23b5091e00f918e83bf007c8bb41bd803e44120b9c01f220d00ce00f80328217007c28e40a58fbe1f6c3e187cd0dad01c640f8b0680af041c38b8e04805f1824246842c804f229435c874d0ea22204438861d09f60742012c071004a0a6401382912491009e012829900e20d2c17c8025053201c401383252491009e0388173039200bc0e3801d004e015c0528c371ead029632e802f038e00740528c371e85035e9d393ad1885029601781c7003a43ec01c8c371df9015e0388173005e071c00e8c371ec5009e0128071057e05cc01581c9037a071c18380271f7640ac790904f203600f49008747019e01fc082878922621d8440b904102a2412c217904520920d749a1872b0216113c052873f0f89009e32e81730392071c0138f1520523ea480880370b264d549259357203e1ae42f69025085e4082013c025020a01c415f8173005606f40e380cf0bde009c7d38f071f7201fc01b85290c36220c4458887102e1fc44359131274e3eb47da842f1f663ec41ae9343040e1cac227879f014a015a013c03d21f5009601380d702e6071c78f8fb90072072481480710cba009400e90fb209e1a0445394bc81af071c0e4807102e6009c0ef802f003a035c7838f15048e3bf4080832b02c63c6c1298f210d7209bc492425380e2009400e8681114e2692123c173038e072478a8f07004e01c40ef924918f2040c4b2826d05a2245a06bc02700e205cc0ef924918f2071c0e4896506960a6c179824704a600e406b814b06563754288843b05fe09b44da902285ff071c7aa93e91eb5035e0e381c912ca146c0178629065a0bf4497842d05fe3d5c7aa8f5d26c6035c2fc831b0f490bfe01c81c9038e09b4808896122aa054480f843b2049094e0e481c71f523d0c06782ff268e071c0e48fa91f4e146c01782fd125e4d8c21687a51f621ed412942ff838e3d0c01b8fa70296375421d93e91f59091e03882f30d0218449248c790206071c0e48965069605cc017801d01da040421f84390c5211044bb814b048e072c01d8fac848f01c41a59009057e14fc123834312d239d44af86b7265d091e03882bf02e6009400e87df0fc61ef413f8247114e4a12123c02b066e06f40e3807f27d225849b28d152072091c17f874906ba517c0bd453f82e6071c80b93e91fe10c1e0e481c7060e3eec136902a860f07240e3827927090bce038834b12aa01c49248c790206071c0e48965057e05cc0d383430fbe1dac179830701da048a183c1a706861f6c3e6830701e6239418b832b1baa13044a089a7095214fc4cd42f3805605cc03882bf034e0d0c3ed87ab1afe492463c834b043a0bcc18380f30b6a4c9c7e888e28b6b03cc03882bf034e0d0c3ed87cd25ee239c18b832b1baa13044a189b9095226ac29fc697090e265a183c1c9038e42347a142f3805605cc03882bf034e0d0c3ed87ab1afe1f7c3b5924918f2040c017801d01da04046988323133a4c9c2378995119e100c4b842d1805605cc038834b121a0afc0d383430fb61eac6bf891524a611bc235890f07fe247214dc17300e2009c48881df8cba07240e3826524e60a3c148830705a20a6c0ef8fa8804f01c41a5817305e6009c17d8bd304ca0a3c16842f382e601c41a582fb17a609941478306804f01c415f80270696)))) (q (q (ReplayFast.packedGroup 6 0x1ac426542c18dda135c26d86fb074e2f5c16086848d7f04e40298c4b0876306437283a90d7d1b9610d8c028d330d2c17c46078a0e160a27cc2ef099b11ac5a0438f8016135c26d8af508d62be2160c4d709ba4dda10dc00b24dd07162f68ce8831b19948934185a4b208c48ea400b8582300c37f800b04ca04e402980ed02c6259c0c284f919c9061616084cd0016099409c8053087a1afc0b189670436312c60c86990a62010456f400b8582063461582c1099a1b9437a818d0016086c09c80531896306413c843d17f9002e10d836708920ea402093150fd2205c2278185038a099409c805302c6259c3a385ed083e002c1c784ef07f6303430389268e8f086c62546f58dca133416087f50fd21d1c37a80410a664de23a3c6e50dff0b0410d8c4b04f22ff237ac13900a610f460c46e58582300a35fc3a70bf20fec49a8c1e8d33374460f896307f619944ac44f998ae258c60444cd98660b060e282650272014c16084cd1ac232e406e8163129d133626682c1031a086c27c844926be314227cc18d04360714132813900a6136c26e8163008604045f8843d019635b466a8d5d1aae17b42988041083e445c3f7836f074e0ea43228d58899b06340e282650272014c26d84dd09f2058c0218bf112ce358426683bf073d13e61608cb9043613744738c51089e0f0465542c1831a086c07682c126be1122160c6ed04361bec342818504ca446210dc18504ca04e402984310d92086c16084f9032e1a6446983fb001a33b46798ce1007e14941b787e90fea2494672873718051a660e282c119a913e609c805308760e9c0c284d709b613e449d85f9874e0ebc49844f999e60b0616083fb09f2065c2fc83a712620ebc61945f985820fec00684f91256306227cc2c1001a0fec100813900a610c427c85f9032e31ac6ca8d9b0d32140c9f08dab1b16505c3fd89248d3313e40e281971aae04e402982c107f617e400682010a4e13bc10d803d0d920994622865d251e15d22fcc13900a60e9c21d893089f30b041fd836709f20e9c67e83af11dd13e6160800d12560fea160c9290309086e09c80530d9210fc0c281c504ca31444698c9c832f04e45f341938272014c21d8d9a831b04e40298417086210cc47341858d7e360c35f821b1b0e336c13c8ca10272014c13286fb038a354c0c9818505764b7417e843d1ae634dc8aa8c64830b1afc69b813900a6086c6c38cdb04f232840b182c104ca154c27c821d046231946c1912f0f4e1fc40ec8dc5032e064c3768185031a1bec3448d7d23aa46dc29b8d7289f3259c0fc42c18d7e086c6c38cdb04f23024632421b8d7e07146a982650272014c0c984db0df61374301821b07f600340ec82bb04be008c66d86c904020b042818539074a35cc6ba83ab26750b0637686fb2291086e35f84d909b607146a987a31af225d4650818d032e064c0c28d7d01a2099409c80530dfe1bd437684dd087635cc01f8cdb11da0f046ba844f07524c543f4911b0fea205c492841f1a2213ec27c8747071e496c004821d04364f1c1e4914c84370bf410d8d36838b0b0413686bf19b60b0413680ed0482071409c8053125e0fec3728431001a1a6467685f912ba300c672813900a610c4676835d09de136c26e8d770c8a33841d3803f0a4a0dbc3f48787123a34024aec3ad12b924be0768241125d0b0612086bf05823284628892f92521b92160c13900a610fc49782c11a0a058c219826519da33cc62b843d19c214bc01d896712c625cc6724967802e4b42160c13900a610fc120826f12ce0b024b9c3a9241a2e224b3c13900a610fc21e8db10a66058c26b84d909961ac471291310fda21ac1818d50925f302409c8053087e0904160892e8d7f0b6c4c0897b0272014c4c58d0512ce1afc2198ced057e1bb426d86fb12e61a242278669152d262e4c0897b0272014c4b382751a9a25cc21e898b1b6126064c08273024233ca4c0c13900a6260421f8c909303136c26e82bf0df6064c4c082bb23ce04e4029843f087632e46558ca713170ea499d498192ce00344ba898124222ff44b3800d12ea260490882bf04e623b46794981992e09cc6664967857e099409c805303261bec0ec82bb12ce25ec218898104e6099c6288cb919663274301825f0876008c65389630a66010465583a9184224924c0c96719e60484648497b92f6341413b8c9092f709cc13a8cc892cf0afc37d89750dda25cc34482bf0df6064c0ec82bb12ea259c132897b1302335496e831321fd260613a813900a610f46d8933b074e0ea449a8dcc92f725d40768c0912f609d4646497b81da24ba4bac139087e014a4b9ce0f04ea33ca4b6d1e903f51dde88e88170eed25a68c3829e92c7136c26e896292cf09ac1338d0492c715441d2495f818e4a7a4aec44f124a4e0c9a1495b847a01d24aac2db05ae29aa4a7c04302012536188832c9293154c2c2494392062e524a0c4ef27a924f60a88bee87d34f2c1f4493b87f61a045eb49378d02079249ac4db09ba55ba498ccfd09b613746c58645183124be6048c56925b12ac4ff492b84024cea494c68117a5249e6198c0718562496227872c924300e49ab48e789b2136c37287a311ce32ca48fc53104de529a48bc5ed0bde245c676491d8b26334a46ac5ef11a9245e9d28cd4922300a4216490388d611d45c548ef9ad6) (ReplayFast.packedGroup 6 0x329e6cf8a6c99430cec0cc4c9d8c52541264bc2c101c61122648c50d074932361008e1698f30a2c6224c77a58615ba50fc2e705c2287a14fd1cf053d31ae17382e1168d31962358b728a970d642a54c6194fe11ac53d4c57951652245364c5192ca01a470e4c2d83ee30b40fa4c4b96ee2df451184b118872ddc93a8b3e986f2a2c547933914d930ce01784489857193c08b4c21967e49545bb49b3936638ba60fc9af057930662cc83fc884f109c2304c138852132a353c6ab0d4e1eca606cad915b926062a98747130130263868672980f1c3c3828be2980714bc2999493201d2ff62fe860508912fbe37c86eb0d112f9e2a8952897b303e40194bcf8de2166c4d743118d5a4ed20a1c1430332038418845b98b721824a1d4bcd80160e8a5e4c74703e92ee60d881648d8f1b0c3634b5993f603cc52c4b239fce3f2c1388f48963f1dec5444b0f85760af414182fa960329ac92a8a7e93473f944d18f8495db1c642fa437f835a0dfa532c2cb14c92a4e26b81fa94230ab410d49ff83760be415581988ca71e8432940eb81d600ca3e4c7c90cae042a4e8c4b1141d270683f826d1f19234e6b788d31f9e40124dec9e713a646344e849b98802479a4dad1b119dd26ce71381211c711b1e363821a874315541d049af8cb2195408549ab843a00ac2e385c30c1250224d3c5990435269621d868a8b4334ac2d049a384da41da4cfc6790cfe086a4cdc3ad1c6513362668b42933300ec0f04995a3da03d24c9cef5075a3b524c5c55f03bd26060fd8511037a06624bdc6f10dce1a1a4bac1170331078629281e083fb135c0fe497381ba00ca4b1d1b9163104fe0d8813f02c925660c4818f01d525060ef86ca927710d42304935811600ca498c53f093d1d8606887608a9f1a042c382fb05f2153ca63492f82e61182493c03927a12476a9c847a922f20b423d48ef8c1204e2476c4ef04bd239e2378bd891b31774a1c4777a9c60d1a164c2c923b9129629f84a4846f16441ad85290bda08da3afc0d102a200dc3bb875f01e91e8e04081d48bb322e42ec87a291a735bc13c826d2121222e7858fe102a23d22442c4b1095628a2417c6890c96097a368d2e725050b2616481db0da1208e23a9254903f0f6c354955d07f91f1e29993f88f6b02c4115474780ca01840cc473784e247c239ac17301f63752380c1a105ae4aca37fc0a30b624a8a37dc3e507c6166425146f58c9e1a32376ce6b1cc20484721400b80161ed2372c00b2581155600585548d7f002c411469d80161f1a322c00b2ae5186e0058d428c0b002c30245fd801617f22fcc00b29f517d6005952c89f3002c70944ef80164a5226ec00b2555038e00580e289b7002c95444d98016458a26bc00b23811066005918a848f002c12343fb801644aa1e7c00b22650e0600591228583002c88f421b80161c020ccc00b0331064e0d0955f23c1059e0058605254904e61838688819b002c3da83a0814f00e401b8f4880a703340a680f4801b14941b7400b801600341d3819306ce137426d81670c8a36f467e8052801b002c0068cf280a7257c1fd400b82ce257c005400d8436064a005c0a70702113c09c805300163144604843318ed002e0c980a707520e04227800d07f6002c1e78d050cca0b021e7c193014e0ea410d400d87f604e40298431001a106467640a7879e059c39b83fb03260ebc0538ce50833064c005820117f10f3e26e81670792135c65743c180ba49621c0c4d709b64e3400584db15fe059c37686fb0c5a257c34241938702064a1c7c66508310e060b384d709ba0f1465742378f0e456a0c9c1931b350756900803926d9064e0c98167074e485a0cbc3a703c9064e0c986ed09ae136c37d819717ae1a241c781d50dda064c37d84db09ae065c5eb868502ce1a241c782eb2422345c8a6807509ba19146c584d9170e2c8c53f844f03b63654563842d046e0a1e28785070b09075615f813909b6227c27c4197832e064c6d8873502ce002c37684d709b61bec26e81d516162f242388bcf0d121a142a482eb05de0afc2b083c1179a2a4c9088b591b16345c38a81a7068e0e343ef87f90f3a220410685310c3507560cb81931b621cd40b3800b0dda135c37d84d909ba0f241df83fb0d0a362c2918665136607545ef858d079e0f846c741d586b2186c441888b0f0e20bc1c0847a832f064c0b386ed0df6065c1e48684832f059c1e481931b621cd400584db09ba0fec29186650c362214398894111b2064c6d883fb0cca059c26b84db032e031c97c41978272028c35b4193832e059c26b84db1b3617e45eb83c909b6135c0cb81931b3617e45eb83a719c204e4029843f194e00f42188d9500160fec00684ef0a4e08042fa81d5103e1e242388287102e4d0c6ab45f9832e04e40298193087e329c34085f88327064c0cb8d7309ae136c34e8bd70d7e0fec006820319791afe1e481668d3b18b40cb813900a610c46ca816700161bb426b84db0df613746b48b070d1a0f046c5844f161e11d41e4838e8bf3065c6cd83fb0bf213bc006800b0cba17d467042c1922e449a0b3cc331806002c35f86110582059c9378c1882cf300c298800b0272014c21e842f17fa30ac01e85ed01a21b9420f844f183e37440b383fb09de199434e92908dcb002c09c805309ae136441088170eca220c89d94a30296)) (q (ReplayFast.packedGroup 6 0x168a434cd25138241942d1886710d24474398856f1b8a342c6e649399f363e6463b90291f111d2e18b8f811271117631682f10c56221c11889ab1f6a40247a2853f0be1016e0638075077e0f1470788dd12be1174178874b1c3a08fc209805b1d011176175828f12be031c03a9409077e0f1470788dd08ba08fc20085e72a9a0c9c5fe848f1b1e06ec4ba84d9016d11760638231082602d46f3902108b90d7e1af8e7504da09e482a4da797d23f047f58fad0a8a369a0f4d10b03d140a67f7826d20f53ffe8458f9704da3ffa80ec67f0bfa4072804c23f0826379c1f987cb133d3e369968f8c8527031c707895f00860a4c8e980b1281208aa5a3cb470ad22d127fdcdd505790e8e80483a297172e1c5c584ab170925d62248ffb099635bc4ba4f6184023d8413690289f37400c7cd826d211d409e036805d1c1e02c4443829b0455409611491d317f92fa65f48ff282bf34948098f190f12461c81d8201219a1cdc83e41598086057c0ac86e49317330c4c55023969a11c45aa4483820e120a810c50d2386263280fcba508e22e7280ec6af133d31de63b84f719dd406e4f1846b13bd405e153830903313c6681f901523263c625f4d0d1218e419c5f48f8aa0273bec0eb5009a33a15520adc16102b60662247c44b091e11224bac42312e9401634584352af13fee316844a9fef1be45e74ff18a0647d27e9c261286e186a6aec0e11ab9157e2dd855e8bf71c842fd4fd185f60bc43908fcf8ca21a127e4c6fd0dde1a1a5dcc14117713ef607991ae9ceb3ef47e44a739cea29ca5dcc4c11771295e16f8a569f773c6c9034fb79f063f8c136907494bf0b6c52f4fb583e6252a740cca11d013ebe16d8fae9f67269c1f04a5594aa495452d4fb195f249545744faf85c22baa610cc6518413286224844b08ba122c9e540e581ca0384650825c9cef39dca4b8a8d0ace2a3a247c48f08593ea60a88d429f27269c1f34c19975a11c45e0405b808601b402c805b1c1e253c8e9888705e234b432893931f2618ac31082d11a2230644cf4f93a5b214eca04868512960ff487b84430c1a10b41ed941a9f1b37dc1964f718e2a3922790c9c31e413dbea1b85fc934f165c4d34f6d81e604a26b9cd7312aa0b845744aed95da0bc2549c5f515253dae565846b159931966328b769ebb189c1234f5ba96e2a2a7abc76b13393d56a0487210d163b542fa82f09e8b34b44cf4f2181e61dea78fc27926b93c6e78d90a5075242b278dc3ad075e426a77dc0411df539d62b68e7516d529ce73a8a729e2f06041fe46a9a8860f941f186a9133d2a96390841294cb29945904a6394c6299a0f6c1ed154a29ca0f6c2e703d93c5653c8479151d3c0e28685050b0935466328d509dfb527c53c4cb9807632e277dc039007a3c0a76ac6f10dce1a1236bc6d71c49181e28786069d5330cc20c473d8e7a530a688c88700da34440854e819bce104a73bca7916f615a45bc4aa585ca2a92635cc6b299539d62b5856714e938ae5b690931665198651d8b53177619845e14e25947615a451e4e17a33a135a709c9e708e2277a707c01b23892ede2258449097210b236bce0f0ad22f145aa86d7176d383e5e18b530dae2ed2702c56913cd37e63858e489ba349bc8644dc5a18e3fec6e2926e9b9b414c1368f6a9b8b3fec842826d1f2536f6575805795fe015c581490b88d6242a241c1a10905014e01b80529b7314b41814d458e2a488a6a1c03b27d1301e28a91a28c17182c6a1483b8e1a301a40fc5c1103d1ede301883a8183043c6a2406780ce030226bc1d909ad01363db804c8eff067c3bf4453895e114a47fc35b11fd120e26884829b63031ca604dab8e1a48826d3c35b2311369632d93b89b3f2af453681db1635366e7ad826d203d36569b98448985f30bc5aa4d8f8892112c260842c998f29b45478a8713f6331c52c42c5858a29826c5cd8b15de0b6c5384d8b85ae0b8452d4d8796ae12c450c4d758572509c0de4b6796ce35d26c1c311065935f60798a169af30f841f1850d1aef00840fc4b6785c20b9c5b34d7594e20b945504d7392aa295a6b7c4cb091e112247cc319117223e26b6c60508c535aea2e945a9ad33f7c99d90a09ac32a2c92a8a6c9abb03940cc4cdb99b653226acd3d1253645926abcbbd24aa2d526a9c70b24f2223a336c7050c2e19b25afc46f16bd29062378a409aa311bc5d5460f8a7e183a6a6c44501c617c2619cc330895319623a8c648f931f2410d4d47863610626a1c30b04b934de04483e29a631d1c0fc4d2b989a112a68fc30b0506186a68bd37f2955344602e894a9a03041c6804d058f5635fa680c12b07de1d9a67ec711068933ce1088c1103fe2ffa677c52b23f6168a676c1ff1d0133960ec81f709af084426b496f9bc225ba670d37f0aa250641d14b8f9baa03ec66a4a3192ca4dfc98546bf867a194435f8c89238e1b04313825315d925be9bf931f0739236e46d89648b7316ec2dc488592de221451884ad171d336e5418a7f096227e266ac187011606f23d8c7050c7a02a43d84b2194ee0b3c5904cd38f56266256fc52515be15ba666d4cd16a125d626c89749333076c6bf41e183c22664664c0411e1531de2928c76997300fc77d4427821e109a659d02d1fae08048524caf840608147d64caba4323c2a110ca9114da2a3c54387050441) (q (ReplayFast.packedGroup 6 0xef42324935830e063c49a4af180fe4d9457882169937006464d503b81f603dc019503997ce0ae232ac50f0caa50ba5f0cbe124aa2daa12fc6e904bd345e68b83ca94ab0ef41fe493989fa24e452a4ee7856e0ad473fc6e928dd011602280d51dce39a41008e7ea06f51145df5035872e117a819d43d14313d5e38a8347127e1f7c0ba8f56a05f089c15e50299bce08fa09ec13d0115366e7148e2704f23902520ca411b3611ac513494580ba25127fad1011bce3fd2813d3a102c940961db8e1ca0430c2419644d982ba055c26c406f803601ba80acb0708e22bfa1c3d11b22162224831838720294026154830b0435344e19d825a981b11d4a09496f865a0cec4b7434f869e1ca256dc14903f125be0cc86a5043525964b2896e81bf110c06f842c95b3303456c8ada81bf037c2254135967604d45df4c1f9a26307c17a4ffd8b6616c45644fc3854e0aa47e18923033139ee1008e7a9ff30804744494b87fe252a722c2011c89290623a8a409feb4dfc0fa94d100c20ff25a0c90b16811e863cc87a1088927c625889f09fdb20ec384871317c9172e2e5821a8e7f02bc39f4feb88d22a1a555d1730a62075c555891e9fd330dc9c694c09e331044919840c949b16cc2d88a4c9a13342478c4fcd8b66497a2e5c4d70b953f1e73d82011d8d24d6045817287f30e541fc83f112693f0e0cc830f0441385e70b81f8955331dc11f4aa795522a9a3e4c6e90f913f062d992349f6b100c519485982821282142c28510b11f2637886f90f913eb6073949a84bf1bc437c86fd0f910396072825e98df31dc8808de694b731bc2d143a3874600840118a5a9f3f180c4894f89930e119a7b0c50d27853d5671c8e3d075e38c228cc5191d5d3d162f88eb689ff18c427f4f1987ea066278ac70b2ad933562c984588a0300ec2c9850098df457c1b74be7831e33525afc1810a360592496c4b112591336266847516bd2d8e5aa847716a12a5e78a8be70bca08c411d937f1e3231bc54b90f518d52a5e63785e517ce08c478c937f08ba08ec78a8c6b28f211bc5b182e1152d31be75b85e517ce08c49bf8fbb1e32117411d8f15047a2f5c2029023203e2dec63789d49e331c7c69c91ad0bea339278acbe70bca0f2c740c23126fd188e311862f02152f9e7408be70e3e179469c91ad0bea1a2c11d8da69d032f9c2f28eb7295617947408f15081229e278ac71f0bca1a343278f5a97cf08eca5a8be70bca1024a558f151d6d3a0675783af1d7535b65458a6d13f62a24256889e97cf179411d94ab186d2a064898a5e94f72a042388a7a8a3b2f9c085851d1ad91166296845903ad39d675f82791c95382e705827504d6397a705cead04ce39ca6f0d06d1fae09bc8544dc594b229a44fd8a910ee62a2a2f8c5f11d5d36f618884ca938338744e04da78c5a297a6cdca411455297e45d8a5f268105260118148964310ec68c4a6596420b845324d53976e50dc0b3439d80d20e726a8c5511799352e7ef926f214102ce05992589a2321a475b49af8a6e47522acc9af05750e769f6839d1bc2156415d4c778b9231da677ceb719db39ac1028eea98ef02d41154c65a98a38ba4dcc9b907953186a4e8b7697d3318423a846f1529052601081490e8d2f664d782b6979f50bc8de4ae18a4a14ac85f45838a6a160a56fce1d0dad296e0a4800a94af069470549178fde199448b49c1a79211924bac0ff17b12576255931d0d6e21240b888312415252e8f383ca92732c1c23b8a5a91bb430c7f2827904de3e14998907691770b6c17082cf15c121a66768e6a8e971d1c92c46e5a4b2008c2b946d7a2024f2496c429380620a4a354d1372202117c230855b279117c61d48eb08a8b19441a644b78e3e17d222ec11d03ea4dfc0fb81132a510a4e52b8a808443357413041e984be1e846a5415f82be319209bc0991699016e02d833d05e20be4316805b067a0be4063813682bf0e9c6a841378dfa0cfc03a8549047d016e02d8bd300b60bec147805b05f609940638075077e0be470e8299078a0e9c70788dd12be0afc22483150896105c0af8409176e13ac27484b9098a130c650823f0bd2301c81281491a4a087409b86e524de00d41b782210fd21b5c88d8dc511123f1a0afc0c700ea0efc02d82f91c3a383c1e28c3305f62374443895f1942057c2ef85e704364fcc5e7415f9d0208fa09bcd2517d2369c78c901302be15140f4878880b7031c03a83bf110e257c02d8409264e08fc4d581370c5a18a47a282f11f6a1824355832c826f031c03a8409047e1c841e28e0f12be3d54a8986850c960a4c5db405b818e01d41df8e0f12be016c33c867f0c5a188431582f1026e010c8e89027272608fc9e385df079e344209bc05b0c5218b40638e0f00ea0f1433c867f077e0bc470e895f11ba117411f85df0e960cb40a582bf074e19742e684010d523d1468f939300da00d46de80b71a4a18ac308888712723d6c43483690fd21fcc3f787f50ea2210409b860924b614fc2c685f1086233bc25b8fb91ffa24947fc44b79ec237349b28f3e826f052c348865d057e14f44a5919d15be0aac23e813709823e7c6e28199096a12dc2f1819b1aa65332434c93910d2496c29f903b0be210c445d8fed1f5a3f347f4895d1fe522ee6cd826d040241f2434cd250a7a467423e88691fea3f0c7e08feb1176) (ReplayFast.packedGroup 6 0x3f6a7a0d39108ee47624c0c22713013cee7548de69daf14dc4a44ed389a613445d44e2ba9a645826d5d36525360c0a69bcd3702c9306e60d866b0cd240326a9c2fb1a6b3f3c1784d0d828e0c44878819899fb0a3c0b240e59f86039265cc5070a0634320e2c35d0389325e1df841498c711d48eb40598442098401480589857076410881c71eb92ff62fa8c2a97c3213c0ba923a932b17bc067899496730b841a34b01820e11bca864afb814216cc3244af9820e11bc0954adb85da0472551c1a508f21c44172951926450fbe05190b507de1d4a550c713245a36aa54fc3c30b092a761de93de953718b4a5a4a99a84e0adc301810a952b0ce419e889095033ebc53682d714b1298e1a5805a8433164c10c4a43852e2532517d0a324de3f82502ca8109f928065f7942287ab00ec1ea928a93fb3bec65c49ad8472016a4c9c9ad22cd24b6a438450904b06a40d38b508f73004c6318cd9292a34d23d8ce2b14391d8631892088e8f11bc913468f8afe007a330c66114022a8c54a84231535198633084b1095a2a642118a9c8cc327f450284231259094625c84230d1e13b43789404816f09c4128405980b202da285cbfd176d12761cc8464892311bc521440d87523b4a1f4c2ad03ed0d3e4fb8a6314ed07f68808bc9030e4b620decef7075a3b5a09bd0651cdd0266a428a2e808b0dd40244027864a0a0c34c822f11b6009c205822f063a0c9c15f8a1b047a30dc9c686611aae15a48279255026d009e11786990506236c013822f063a0c9c132823d01860324022840708960d3c57c4027845e1a6418e8327062a0a0c13282bf004e102c2019025013208f49c68d570cc23fa4a2985690f7207641a287b0813332f46b040278192030c01388db008b08f42068729057e02e45eb8a9f17c2026479d84cb2982124c1f984910e8e07f2013c40712ca08f446d8027069e10bc25c849d21de08f48348e77132606f41bc80171c2e01144c741bd847a209459c80b90a064c1c8cd8adb043649f44c794c10c6e164c4b1901f204633f419984d50b621c2c43a402792ca08f405c802706f2005c24e8aa11d060aac0fc81990a1a3bc43b0402792ca08f405c85030a3e14142858377004e038c24e81bd07d21d84550c23d20d239dc41289930d723bda013d0ef047a02e424e81bd1de2009c3b0ce7715411d7e2b58be4804f08f405c90691cee2094580875f004e1ae47d18f4102a21d820dec23d0172066469881bd1d06263ca5e80791cee0754013449d847a127257cc4b9192e354a4b2d37f12c92bd657c8afb289a47f457a50bf884623f26b2c6e91ac92bbe0d481a715dd40069978b4283fb086c15681fc9f433fdc15e47958dba1e5279fc53706f120965d38bc3178a20945d8475fa1ba436479f875f1f413cee87190011e7542b65d0927b1599264e4c98eeca12728bc2388a26a11f193c64440279e2240340138f4e96cb08f45b2498b8d9647344c5508da4ea2baa83ac52d248e505a800d0752001422e1d78e6ea0eb1e8c86a4f3991fa3a0a491c52d1615127679c8a7881130fcc044849d124541a65bd8ac31cee2cfc5bc8a230b660b8c83a4f39951e2a34543882515090f5e04083d6960308f42c480b91cee3ce483490db21be2c0486e50858ace19c2289c5130a16161283fc86b0605238e4719099201e09b47d24c039806461283ed307287141ee5a29489172141de5ca948916913bc604483e4942f3bc475c449d893a0f9a508ca2b2912285a291c2291421092e125852321a214a486745238a42148c86949d196122744581506b80264e64605434f89d20d3a5c9ca7f20ee2e4a81ec1ff2079418e2498d36a09f28e45dd8b5120c62b32555c26f15553fae26580de992300846484c47951e315c7f58a8a9817302c62390fb17fd3eb67d684429d530e141158c77288d2a7e54f80989aa7354c22444998d023aa21f4c08909320fa203bd32d00ed1866291861896172c2c805852920192c2e29385230a42403a558cab127f62c2a803cbbd1b562e8279ec4190b112a865508f3c99fb2f042368bac97c308f405c80991c722a7c800906b21ca438c87080390a5a2c0635c929c9543401c87487a321ad2a7e5f09255168d02665808099154229c454f8cfd14eb159c3dc4099a91649545378a7514e602625a3ca73168d2f8683b904f17c141de2b685691721009e2948026a0eb068448250659cd60eb473246198cca1862831c5b31c9d413e2b58b92a097173c9f84a9b895e12c454d49f193e227b2824c167281a10b2823c70909cd194e70e86529a2714941b4437f8c7a0dfa488c91107cd23b668988ec962b055c0804b11962211ac58a4dbd9b7a0cb2779ce6d1de609bc75347b196ae2d345a58b3116aa2af434b87b0a08b4ba45e249e9896227a249ac93525b1410e18f832505f52ce634b8695167103ae28880ea98272bac44f8b028c1f132c609860e9de33bc41028e6c91df0c1c346857911dd256611589590f69119e5f38466a06f3f8499d90a291eb23d481b49b58dce26d2820c713242940d632b90349fdb137c7f64d1f8e421bd2056c0ad045525ce0e48972809b00fc0264981838e26020f3c27103cd2e3e0c78b8e9a0311bc680454f8a6a153a22dc45b268923e619388f88b4311d42d044538342114a4dac6f31a3d16be15f89b48b5b16b42d78786a07f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1460d380508ddf49d45b246b5968e29cc535454f86aa0bea299c1a9033a28e2239c4730ace1e5209acbbd026a2ca21dcd46324062eea09ac13516050cfe6c38b50867b193c978427d84fa231212bc01b04ae35d219dcc0d18c10ce664e86290d461a7c06f426395d62c1457e8f71139908462958d291111064629b83b8831708a492c4183808e2fc206ac56d1fa901be60d8cf71fbd004e1e1854c801f0844007854f0a65003e0c1821101aa0cfc009819106761bbc19e86fd0d1a10bc21d8463001e2f5c26180c726fa01bc28382630e6e1ad410886f703160ce452147378e6e060a35ac1830422035400986b508763f2235ac183067e004c0c886fd085e13142318bd7001d060e2a780d50422239419f86ef0306003c27694988a9f084406a934a842303546964099813211d452240d581aa0cfc3a581910f720ce410881d90a9e1ad4223474ba6a633cc06a87b9067e064437781830dfa1d2a3dcc013086a4dac3dc9375047a4d4c19f858921de197460547b9886e004a06ad35317e60cfc009853726a60de4217843b00260354613474b801e13b42318be88e6f10f4009433f80260f0c1e2833f269614ce54a8c10867f004c1e18d2c80270cfc2998c3919f2004c19c8737197e4e5402d8d671b02099c9aa4737802614cc19f8cf927b2387c3a593bb1acd14ce00987370f7200ec29989ad273a003c2e683af0f9e33fc3598cce8f9f0ebc49582108a671ee4009821117fe08042998c3e8f731cdc19c805b17e51cde39b8cd9067e239447580128e970cec19e8c728e6f0cfc9a58a948a6714cc02090f30f221fc489846b5867a0a3c92446b38b26296a19fc6b326a60cf419c833f0d6a33ca19fc33f067a0ce435ad24905f20a0c32e906a867f1acc19c833f0bca08fc05c86ef0dfa1ee43448a948d670ce419f85e5047e02e49a9833d125233cc3dc8da715291876665874a8b1f154c5e741e7a6920dbc2928fe282f74b3c7ac40f5807e0d5c2f780cf0c3a44c407a86b50d661fa43f7819d029a461c4408737016e4d6c082927f0c7e1f443ea87cf0f8605ec42f82a300f6163c0f34027847a16240134245848a009a541caa71505435e01b803f1c6138164f28e051391435602f88a6831b17bc0c6461d8a5218748f7913097930aac5e44397872e0f2a7dec71302623ef2869c5b304493d463868f50a19b473464450c98a860eb42ba5097878a485a2c5c52d0b16214a7c8c5df0829162e3c788810f2209e42f6858b03a52ce60d38b389e7702d479d41438676050a25dc71d097531161df8f9082d701840b5449d8cae12724fec36713f902be057950a936b1bdc4da4c1f988a307a46ec26511b91b9637291bca073509c81c4a5b8a56296a22dc00b08b51df642487ab10aa0cdc3be822502064a9a81ec2eb02393fce0db8fa5897253da25dc6a309753e8e01c845897c32f8497d4f9d96da12c450e4cdb9ae6336a7cac39d1c3922fe05f9135117d3e3e315857f0d153e1e81e8ff29ea73d4c38a870b17853d4e5a9870716ad3c168d68d390b35396684b8f951ea63c147c7933b040a39645318f869f2b3e747828f8f075e425a7c8c3f123e53d8e8b485b49e0b3c144af8e589e0b3c1472c8f5300723e8c29383c51f4a3d8ca0b87890f221e3488e874f10d63e547c88f9d075a29e2863c0c708213d8e72c83c5018e39647a98fa3040225147b14d5b8a4e202c88e879310ce356c2b59164a133099417d50979cb2257c7d15095a24a202a7cac3b7017a349c7ca509184ce01b2846c3992af13aa60c4818102c9018e1c28c7700c63aa215ac11105692f668ea81e317b1422638f8688a10f0e9c99d5083a13e428c21890a890772da411d883a890300ec24040f5807e03d48cf9160a1034234581490d921a2a2a83cd16501024d9a417c799105d32be6578cb2a0df398458ad33b1d5d036e06d8b14a0d33afc1378e9c8f372b3c5d18b2b03b6081c3cd8d7e81cb13bc072506580722c6282ac0dd05124bd496e4b3585c20b9c59a504f98fa297a10bc0090096085c815c21d03f10fa637886e909ae0fa270cc72305da38627eac71105c64e8a7bcc4791dd53c9e0d387150ad61dda550caa116952a4e8d68d3915253ab62218803088d1f263e4845e8bd72f9c7fb82ba8ae3031c74943c1952e16221dcc55107721612036c06d20563f541e082011d5a257c84b43c19faa426429683c101723c9c9b0905487833f542b8908126760f0484183a921210f061e08789223a3c9c7ea8571210201043c8874f0f1a21ac84c852d26760e9c693908707e241542f584108ae33c9c7ea90990a5a0f043c6886b0f221d3c3c4911d0fea00e475683c526be349c84b9087017a420c8278f790ae205449b290548ae301b48159095085e15c2827c06d205610dc2b8d09121120eb449243c19faa3c9ca0b909880db3ab484c83c1045e017482a821d0ae241e40368fd500863c9c7bc8273232515c61e0822d00b50f067ea83c1212e15c42e68ead00ba031c9818075047e42041d3933b040a0d2c83c45719d5a0f0484b8fd5209e41e4102852724b614f479391910f161cc42b8866b2121413e5318eac8f5b0c143d6889687830f04756500d85d6042276bc3c31dad3fa62a8910c9b231a5c6c84195832a26ea04bd3ed26fe025a7e1c3f107953dfe75792c71c5d3d767bf906f04da) (ReplayFast.packedGroup 6 0x505a32bced3017a1b7c5ef85ed2a8a118422f817f0dd2195c276843d1802323c6548039103a247464f91a719293006aa288210f26214c6788ce3105630049af8cfa97bf4c2c6db891d08be347432b91c318512cbe3fe87f90f26445c4209545096634bc6f68853087a32c236fd30b09a2133c5c68b2f2af22f7c23c86df1b7634b43fe87f90f26445ca0b954519d534b6169847902da05dc48e92ed261d31264168d8d104e0e2c3fd8c4919bd34364a78c16989300e42948c491b265514410881b0f521d443c9886b240209bc13a8d710696192469d830326c6264c9b24c4998823674259884110da4e9c69d4c418dc213440b681790da6133c2458d1317662dd4203840513c22ed49518a88905b1fec41385290dc213540b681790da6134c2678591279e202c403911d0ea21e4c41688671882366466f89272402505c8898c490b45340e26884d3099e55645d54c4189aa4f3c40391172a8a4474433882d10161e4c3a885910a521b840b681790da6134c2678c41087a34b442989272402505c88985a3196e312630b92a308f5310626a93cf100e210425991172a8a37b467a84d5279e202c3c98853086e32ea48ec4d509a64fba040c08109aa1344a988d029057134c26783ad1239209e1c588268f831f046e34827a42e31023e0c49b18810e2e1c587c11b5200ec70387fb122e386c1e48c408f830f14620438b874e1fec26984cf07160edc1e183c51862312461d866508f6209c41587f5107e343c25987c0989331243fc8c3b09a6133c3328d0f08f654f46db4c4989a6133c88b882d2a8a11ec3328df08f8310bc6df438b8f820f2460b87c1077a1fec29483a709a2133c01d8d0d1892553c3f78841071636cc68984b307fe36fc2458bb287170e9c01d8c490fda21ac3f487f50ff614a4aa78d0d0f820f2426a84d307160e2400484f718460f541b681d102961ac461a8d1307fe319a3e0c7fb0a520e9c26a84d109a6133c6988da3007634343e08c492a9e370c3f487ed1bb61fd4435838909ee0744708848b1a260ffc5d94d31874e1fec698803b0f82312448b92890fd134c63fd83a709a6133c60b83bf1b1224746cc4d2f99ea34b62178cea9a531ce46244d1389aa1344269955117391f0668683a70ff614bcaa7803b09aa13441de87c11a521fbc70d8ddb108212cc1f88d131c2134a63fd852f2a9e00ec26a84d10f82245c3f78e071ba6210425983f11bfa344e2458b9e9a1b0e9c3fd803b2a8e37d462487e90fea34346db83bd1be2245c6f44d0d874e343c6f883c9185100061d384d509a631d4aa39545000220645fa87f7077e0e2c636491d8cca24746874d0989a6133c33283af08f644fc689491789a6133c48b4d0389a2133ca9a4cff89a2133c611955318692426484953684bf097c98047398e72343a48bc3af122e1f0267cc793108933de39088c28ff71fec7114cd9881e05a427483a0991700ec62447fb8ff6340a624c52b06dd25162f281908ff731240638c490ff6257c71047fb9892322c3fd8daf02f21b4c2698945282e4ef4100820504ca34bc6c2805d23a20d2c72c864904da4c8c03689df2302194a4a2c7910fe24d241d78e0c8ff7322c01c852d26be0f147108cd91bc602f46e58391128a34ba1c8c54309aa134c100805521e61fec1c84cd9a6be38841e28c8b09aa4f3c4058793128a505c1008d2e8c931b8466c864916a533ce95c9271024933662678b5109a62d342688b4f0e4a0942324c4d51696133c5a884d3169a0ffc59f84d1169e05e467989d30c9233645aa4cf389aa2d2c267840716a133663908250999f0f2420a4ccb857e52d439e86512a2132fe18f823e995f08e4657457180fe02042b848b586b222d2659c317044132be1928fae99570b845a44c73847a0b8490f491f8d72247a630d0f5081b31841d7840c98c33b041d68ec6873f002c1cf4c3f8e3225f410d4c39850e192c84440d583560352613c00b27bd306e10d86a311c9302e23c90929647302c71448c79646231c72c8c1184da01b2463c26f118d3036433911b225e3a32605c1511cd90c16098830497ff0a943054bc9979232aa5f9ccb3195e3e1a5f8cbf103fe08148264bc9979207fc1028f1c97e3402c1018fb897933c441018f06801f003c5e44027801e009a5e7c00f2805136600784d88f93003c3e44a93801e2a4a4c0c00f130101660078058979b003c68640e5801e03925a3c00f202d07f600781fc8a17003c2854523801e148a553c00f20112a560078d308933003c24c4a73801e4122535c00f1e79172e00785ca948b003c684451d801e14721d1c00f0745290e007901c8443003c1104159801e05624ffc00f1aa105260078148935b003c7c949a7801e35720adc00f02b5267e0078fd29257003c4d348e5801e3eca462c00f1edd217e0078d468fab003c6a646c7801e1b1a3e7c00f17991ee600789fe8743003c1d04795801e267a0b3c00f02cd033600780cc8017003c0054555801e155222dc00f08b51a76007869c8c37003c30d4605801e18122fec00f0bf917e600785f88e97003c69f44f9801e13e2277c00f09dd038e00780e28833003c20c4247801e091a1fdc00f07f50e0600783808583003c160421b801e086a0ccc00f03311cde06391fe83474bc421194d482ab12c40d1928322f6055237ec00f286e181237bc2751cb1)) (q (ReplayFast.packedGroup 6 0xdc61ec895f000201cc220828d0b6a10ec6118371191e020467a45b5800211042da843b1c2916d666280811bbd0f66039828d07b2368c6d485e5000214d41d385850bca000429a89491a2a16242a88d89123a1ff43c980010d0235c466f81ff282d0f661ec8da888371b9c0d143d987b23674146800109a2134c267841b222e210425a814b02a2329421c82951b2610740658d0c883701cc1d3828d09aa1e3c40393cf1b1a337ca0b82011a2a366419783ad1b110f666d48073074e0a341ec823d0836305c40785b507e6510a2dac23d074e203c3e584fb1b1200042d18da3075a36622d1c5350bc20fec297c4f90b0d13ee1f8805f19b1106e2e684d51b1a4f3c2c8911d10ce17946d185210b450f6603983d9182e0e9c86343d980e60a3400084d51b3210fc2188ca51b2654cc40d8805279e36341f88d89075a106c6d1437189aa4f3c88e886710161e4c3a886e102da05e4369852d282e249c951916480e70a341b8807307b214bc2da84fb0caf134426784c1176513ee1b884fb07b2195c1c985b5051a01cc2978dd51a06118232bc5b50c3313542678ba08b6b0a34039837107b214bc26a84d107fe12f45cf452f994a1354268852f07fe28cc5cf815109723672297c4d5099e2e8400086110db605b40bc86d3099e100c4f18a3902a236743648755177d13ee1ec84b309aa134c1ff8b9c87b3134c1ec8b72897b12f40a0847b836a05921ecc07306e2329414683d908f636740a88a2288f711ec279c4d109722dd223dc3d900e60dc4652800109a2134c2678a2b171a108c6cc8d932a662064414847b01e604846d682911ae10f6626884cf07b213142608b8c87b3133c5bb807309a206d40b2814116e90dc6039800109aa134426984cf0a720dc41ec84a909f614bc2798b8d17022e1c4b89563028216d4168816507323c5a279c4a91baa00041db84f28a5f0dc46ea84d509a2134c0da8165028214bc1db83ff24564ccc5e3452f800213442698b85086a337485944fb86e212a46ea800109a2134c05e84fb036a05948bf814107fe24ec5c244fb86e202f42548dd5000213ce49d84b389a6133c5d543d9800210ec000853926fa30d21b8c0010a720a349be83d9076e0f0c21a8bfb183a30a4a9d837087b3000429c937d08760de421a801d07b22fec0a88c3487b3000421d853909aa134426984cf144a28ac5138a29103a0e6405e8930872314d47f44073851a00041c8844107b213542698b7116e60e6c0398c1687b30004146839108820efc60b439180020e442208d8887230e441ec841b92be305a1c8c3d91b52305c6d1852119be00e41c88bf71a290f66220800086e3343c61d428d80020dc4627828d088231a2146c371189e000426884f318da195c63a84b307b20a3462a8c5f1bba4d221ecc4f318da1864259865718ea0d9c1b88c4f0002135426884d318aa4d243f4911d102e4ec420d841d18be13ec0088c850f420f64996913718e20fc45e344f38a5e1fd43f487f9222e31ec1d48371189e000426884d3087231d420d841d09e600141b7452f86e2313c48e8c5b17ee2fd2259cc7b075e320c5fa852f0965195e1b88c4f0872000230cc371189e0e2e21f800086e3186463481790da60e2c638865706e21fa440b953318ea31ec6818d131a32101c1ff83f10c9231b493083a913a90dc630c8c69007e0dc464346578c3231a401f8001086231d463d9533222e1fbc0068c83190e14ac1b7865717e900361d7800c87171864634803f07151866000853926fa2fd2259c49b18e20e2e1e88c8687070eac39c838280030e2c64380010ff612cc63a842f18f631fc41e8c71017a31b44158c8326be2fd2259c38b0966313c3fd954318a912ce1c58c8700021fec2598c750bda10f4aa28c7b18fe205c35c88830c32316464144b3886e00061c58c6900020e2c259852f80823152259c7fb0a5e0e2c6438c7f1c5612ca000c38b0ff631a40008c4f007e31ec48b8c8312be2fd21e8c3d1228e0dc2000c38b0002552232bc3a9093631b2000c38b0ff6105c000921717e90e2e3fd838b104e14a432b803b2a7e458448487ef108212cc36f8dcf1bda37a46848df10bca20b425c8415018e30a2416c4d509a22dd45cf83a907e236da36fc6570ff6209c294890907161b7c416883f086632b241fc4d10916344c5ba83f1086632a41d48cb6905b00ec29491610fde210425987f30f261fa488d8cf5240209941378d6311720bf49b18d488dbf1fec4138657007614a48b087ef108212cc3f9879310a633d43fd88270716195c01d852922c21fcc3c988531212310467346578cae312441387fb085e10dc36f8cbb0966210443693a719311b7e3fd8827105a312432b842f086e1b7c41f8dfd017a36fc4158e1126be30d241fc8270ff612cc42288410f2621b442993a719a11b7e6738dd7195a12cc67c88528caf312441688270ff6195c6e795451042206c3c9883f0966375c21e8cad10a6339a32bcc49104e0e2c3fd84d3099e02f459786570dbe103c1ee8bab081e207cabc8bdf08c2117c60081870de2128c21e8cb71ad61f241bb892e97bf36dc48e8d1d038e2f7c6f8853704bd2f7e4158de88dbf02f436f881da6021ba412846df89760e2c41387fb09aa134c5ce84d3080a101c5b989df0dc205b40bc86d309a62ec45d686b909724a8c6f68cf52a82) (ReplayFast.packedGroup 6 0x1d0450445b5847227122d5c5ab08f242149438a3f0c2e0c7450745ab947214cc239455985ce27ea2a6d16d0a2708b450444f386e62502269ca390812288a1f9c3f3080e134a26ac0b90ae2024a1f9c239047a1bcc37585ab0df2031c2b084d30a2607942a683a107e60fdc34484d502be387449a82f1051e012226ac23d104a315c26a8b511a462eea26acecf29122d4a269c23d045e41f2059c3fd1bce02ca268c4430c0a037a267c68712f6194467244bd8bbe086a1d7c3af1cf512ce76483af1de912868458e62893f266c71e449b86960a0c917446188ba52aa213c3f107be19d220dcb690ce50f461ab835921890eae0908ebc8537065c8d9425d938a27a44f141e384e61bda0e4c1ad0e1e11dc1738ecf25f646ec371817502de4bca070c28b0c5203843a183d081c30eac20d86290c5e180c14586c50d82072412e8435047a08e414d913706560c641178261004603841c5855903c652ac663441b818e0f421ecc0c7079603240618403001630540cc43d184ba0eae18c8c8511f10ea6a55906e85a3032406189a685370a2c18c936884bb0b44301828b0632097414d813505620eac1908aa885a3180c145831904ba098414d81350a7200a49d086c9117207241d4429b8d9214e4301828b063209841d581c905a218a414d825d004603842098d1905f61be4a5682ba8757180c145831904c2097445c853927421b240e48253026a006c1bc8029039210041d4c6fb1fed0e8629a839989f216121c5c4d703f10e0e158855b03f6008c34e4371843a00ac14d436b8c9e091a000c0010ef903d600080f4860b0004825428d800244e212fc00110e9065e000933e82f300043c0417780021d120b6c00110b504d636286c1043502be4b98d74810342f47f0826f20e501ce4878b50801b14d42fe810a80030a3403980af000205b465b9533222e1fbc8988e06800302040bc8001001a10c40578073196237a41c183a9185237c41e4817681030004040800d026a10c427483f102d215546228c29026a02041f8800d02d213a4275906300160e841d380af00e605b41b58cb682f305b46dd4177826a13cc006416d801a04d425c816d001b02040578073001a32dc0bb83af07523304654849b17f505de0bb825f09a22dd20bbc0af001a05dc660895f17f505de03980af001a32dc12f8081026a135426983af02ee32a412883f116fd003609a8179080a101c0064179815e01cc1b38d130889003612f8135010210441f88179001a04d468c8649015e134c7698bad097a065c51a41799a32192426881790da638741288b2713c20b2c991425f810204d426a84d307fe344c20d8b9c801b097c1468073007613442678e151c0e386c1c5956b0019097e040807309a2133c70a8e07071612d442087ef0fce0ea43e0417780e61494146803b07561ce41b74081851a05dc12f9537223a1fa405780730f8e0204647425f82ee02bc039828d09a2133c6eb8cad02a212d442087ef0f8e339a0bbc135097205dc0b6c13500e61b8426a84d102da05e43698b9f080a0ffc20384f3176a27841d7920e82ef0a34039803b1ba60f44703413586e20f6400081770862134c2678bab09aa2e841c9930b103e260c00084bf084a55e412f88a50c6647e4188813482ef13542678ba109a62eac4c1817707b212a400086110db61b4c230842707ee0e642189265226e2cec59484bf177e1af445087cd060a090c58186330c4a042c29f859a884f0f64000843108c213542678ba109a62eac99a88c907fa10540c792d9084d11862678b7709aa2e842698bab07b21b84369848b07e24c2c5949579177a109c5dd8567291a21dca09889527ed109e2678bbd09a62eac9858b29000218440b6941318a608ec324417782ee133c51c43d99a0602bc03983670889065e14686e102a236fc0cb8e4e871702bc1468cc502a238520d9c59315e105de30c80af09a205b40bc86d3099e195c6ea8bb302822f3c0b289e3036619241a487e30eb602fa057c38b02ee02bc00084d3099e10fc21c849f09421bc40c392f117550e2e0bb837189a2133c5d94177815e03b4039800109a210fc21c8d19071610141ff84070c920dc47698bb516ea44dc0bb82cb164d0dc6269849f04a21b9c5b98bad06e2277a1c5c001087e1354269838b04a22e721c5c4d509a22e7a057c38b01da000426884cf087202bc1ec841b084e0fc422f84610de2061c2518bb2884f0e2c0008439015e03b41ec841b0c3105de370816d02ee21841d7890488371354268842707e22e7c128c2510dd2106a213c45f1cfe11821ecc0730dc2135426984b31a322e745d68ed3169a0ffc2038b7313be0dc437387211bee2ebc649956486e334642698b4d0dc205b40bb81792456559472783af19e502be26984cf015e0dc45d540af89aa134405784050e4a09445cf40af910e000421c838b00e60d9c26a84d1099e2e845d983f307e202bc20083db114a1f24213873516ee14d4319894f18c10dc626a84d3080a2e720cbc28d00e600ec1d58d28810333d40408ce680e7065c00083d90a7201cc1d3828d26e210ec1b88c3b000211041d68bfb183a02f467f4371800214e41d393711861065e00083d900e60e9c26984cf06e210d479f843b003200740cb862d0cfa19dc31489ad12564cb430483e5211a2eac0008b21264a0cb20cbc19700e5))) (q (q (ReplayFast.packedGroup 6 0xf0c29b8379003a006420a840f07e6064478188c9060e0f9c2c385db0472315a2f0c7192411176e29b83c306d615440c8894906f2007478183070032103c20a83f311920f9c2c393711a21161e980815e8aa30f0c2c4449198161244849436b878607944a286830cf61a041b583c30a6e0de49b888030ac217944a480131e06161420c801b002e0d2c4da85510b0e0c54175919d2602045c2ed8aa90821176e06480c31fe6066420780891195161e1a58019065a0c441f393ab0b0e08bc507819d0b6b2c14575892d1559161e81484108aa342cc18b8415177246721b5c3c30a6e0de400e80170b6a15446e4934506d6161a2dac3c3126e0f0c29b8379003a00642ed81e50e3210642da92090d420f9a2edc3c307e64b6c7c845b590be232c284889d1e2e1042234c27903c611a22d5ca8f154629b22d4c21b0616186a2d1d37f1d0515660d887a48aab0a24998454d95da0bea299c275212113e627c85550795144e7ad8ca686670cd41988333162d12560c48b5e8017123424a845f00162a7227dc1ad117d0b1e163915889a719948644469a12e3afa0f3c3bf09f505ee2348e4b074e3c040538f49078a0efc1e4817b1f0a3deca578f7d1f06079c0ec83570a861fa43f987ed24de446c3a8886b1ece45648aa8d4319d244bc58c85cf0d3604c412487ac88db1fc43e34469a42e392a1f7c22929ad05ee1e28f7b074e3d240bd933a8767163452d42a3826a3fc20edc1db112e1b74151437d8cee24ac00642cb8076010471442c38bde09c48934235846a078c73a42359cc237ac7214233a55a014206ac107034a0fba028c4690596286402885db1471014623482c3047a27144fd8051046628d431e8409144615b406a8a19046a28242368a3306fa0eca236c405058511a61618233146a0144236846909a50b0e1198a3500a211c402889fb147608cc51a82c3115e2712161ca3b058601441198a350c7a19744fd8e251812226c3f286331ca20b0e2ac8050846701441658a190586288c119823d15462712119c0510586288c51d82cb14320b941198a130cb6045432e89fb1e4e076458742cb8b6a01442ac80b90586288c0288479059628ec2d588990ede1d6c169d50d02ea4ae2165c2c31446014423c89fb00ea15b42f28eea84670b0c028863f144611e416982cb1476159c1b18c09138a226c3f28e51143208cc511805105a60b2c51d84790c7e159c60488930f7e1eac45889fa8597014416587110c490b2e028823d138a16a42b689fa858701441658a3905864ce450c42c3847628ec1658a3905862714028865d13f638940e442cb881228ec16189c500a219742a642c380a208f451d865d0586102c51c9391109a22544fd86191ea10b0e028887d10a24e442058a3880a301441618a3b0e2614cc4fd82cb10fe1f9459c86328597178451e805109be0b0c165851308d628d423a8a230a66168c46f864f057e28ec38985d70ac253b432b889f0c6708e450c45e18a660144289847514460b0c51d85b11f69168e2bf862b06e614ea299c9fb00a20b0c51d89c5147a144c2358a350c9e11d451184df0a660b2c15f871311be178451986750b6242d40518a190eb61adc391887d0b46175c32b856129d9178602882c3147628f4289846b146a193c23a8a2309be14cc46f94db2852284c20b84230e8228dc504895d0b9230fc51f451385960afc028851324aa2862119c2331411168e28185050d1d0b2e31985e114320b0c51d80510b46284c1658e510fc621446318a2309be14cc3898a3d11be11ac51a864f1f1e4cac2728657895223f40d18423206a14fa319c5e10c6628622f0c5a314260b0c51d8239138a08b42f089fa8b47168c32b85138b6a014426f8533058628ec98c92810a25195e50c85a30c6701442edd25505c227ea2d1c05109be14cc1618a3b147a11ac23a8a351446387489b92cd29b6357c1bd8417146e28cc51f88fd0d2a16c498e946b14a62122161c23b0585138e93690b485870b0c50c823d138a014411884e314110b0e1618a330b46100451145a388ea0142161c23d138a028c0288a190e2e24fc4fd4051947a28e4161823d138a014451f84051466028c4fd85a3256a28622d1c405146608f44e284091446069485a87570ffe168c2b08747146a27ec3a987ab046a282456d951f1425168e11e89c5080a28cc0d290b50ea61eac0518051147e168c50c82350cde2824509951f13f5168e3859323057e18ca028c23d138a10240d2872111be130c68c8405146642d43ab876b00a215dc2bd831b0bb6168c4a04051944601442378db51469014650c88df00a21afc50942c3947a28e451d82c3143227ec17086570ce6288c1ff8675938a28ec38a8e49146519ce4e28a3b14321c5417081a723d63c9c37f8a0903b231dc51946578586286438a8b390fc221e42058a231a8a101c519464988de041c0d382cb24d23942319c2cb0bf6284a161c1b90586227451f46258476286230cca3d05ce173471286dd0b623024519847707fe28e22a6c9fb017228f42e68e2514ae28cc1ff8a230b1201d47bc42c393f61c1c18e8313141e285468c8697095215348d486111c32284c25c82c3048628dc4a892e1146a1f443e9954b0f8621e42b0810525d6175a2a6c9fb0e0e22a443c8619144615ac2a6461991561d6c1ff840b1466271405192b88bc3) (ReplayFast.packedGroup 6 0x57c5f681a30e6a23f475c44f99a7246b434685f50c9e297c0af805882fb1a2c29c8379003610ec314862d235a4c9c2fd8b2129ee51540be894c8843467427c441fa96a26c439e43d384d63c22003c64d0aee157a002c71f1549000e23185250596110429280031c82149423183eb0842000c71e82cb000a38e42938e3707a638cc4cd80072706107a1e9c3eb07e210f41e94527886e0b2a001c46307d6149421082cb000a00e47398e6f00060e9c1db8e6b1cca001c3fc9117083e10dc734441f8bda113c20f40038a4a118c1f58421059600e4739843d1cda39c435c84371daa39a464e80031cce02f409b8b7c8843004c16543d39c8238d471d8e37000717b4002800308fe108488a83d285970b2c8b98e628a4b031c70780350a4a118c08084d9114d149653180a78c5a257c345403d82f6029c01e8f0a894b50242e085c50c11118e87789fd212e0f820d5c1ab06861f8c3ad90b510722aba1f0cefb1e1a00dc7a543df8b7e16ec2de8d77288508462dc84b68103084404043dd867601621e8ca8b05c22d421e3c891057e413a1cccbd700b10dfe1f08c9107c50466258811886c31c2c45689be82e705cc019873f07360d841fe42f582624b7a0b7d4ab293104660b7811918b904ee262813a84230afc2998e00818b40141e540599d6e01644af90b680b33adc063905b1fbe158429380c51e5a42e42c98fdf00723adc8ac83c710ce37bc88d805d225e4c0c10e90a126fe0162062c5cd009d01667dd8a5a809f013c1d38eb70822257c0628eb7074e4dc4850914b07d642dc7dd83f1215e42e47ef8d5b279e3cb2027c04f1d6e01641ff921680b30bd4850804f1d6e10441e483bf21722b8485b90ab06fe150c82d90a122960dbc3f4911b06ae3adc8d2821119d20bf410e85e9047e0c740dc8d4b00b20924838437f809e0bd4850837f0a56452c1b787ed10d61fac39887e90fea0d5c75b8d7b215e0f4420883c9077e416c85b90ab0386164c18185430ba2173c3c3818b0aea0e641ef83dd0e421c9c7028e4916a90f7e75b805d29c90f7685b94e503b22a4c9fd8e0515a239241168b54873342dc431838d174a012c1cc903087a33adc06283eb07e20ffc855838d2062252402e90b71cee0e663908a9286ff14ac8a5836f0fda21ac8ac905a85eb3adc062937c809f3adc66790b9216e325c8558543018a4df4850852508260fac1e88fbb1fbe352c6b493491bde1fa43f587ed00ba1fd4398886b10c60e2402782f50ba215a41bf89e3177a4c8c549872316a10dfe9a487ed10d61fc40df90b70a4a49541bf8db920b50dfe85b85cf0ba23adc02e8265018a35ec358859d0f0617a434986410c2a05b485d88490c6a4c64549872313a50bd64f28bbb0ade0dfc27842b382a205ea0c5c6390d26184c382816d23c90366220817a80cb2c54376400d80ca49641188ed70b4a00342a9806503f60acc0c5932901b20abc14b9259045a0bd422584a91825062e06c800d0aa601940fd810d022a496411889af0c0e2edc2d2806505ea4964118855303f6045415780d9001a0a5c2b0807117d500361cc80652a4a01940c5800c830b1804218842d0216165c252400d8a6a0194006867d030900361598553038e00344958be701b2257c02440d98aa601940fd82b324b208a417a85a502fe071c11880d90a6a160c33e83fb1856252429f837d074e2f9c023843f052a28bca7b88ce81b301942a99259046216940fd82af0566036430386891aca10dc03292590462036414383a70b4a087417a829f89e649bc82b90a723263ca206cc0650aa6496411881c70b4a07ec157822d022a0a641148bf705ea061c1cc8c0301b22f9c1ef83dd053e10cc4518b8f01fe48dc23143dd8aa601940fd811517ee16941d38551018a252206cc3990aa6019492c822f046208b40fd82b3022a0bd42d281c70ac20364062858511460f742bf932902bd0f7670990151832408c89e897507ba407a2c2c5a500ca2fdc2a981fb022a03142a883df18060abc14c82f5053d15461d393450be10f7e16591731fad0366032855324b208bc1188399180607ec15782b3022a0a6406c82f50b4a071c4a48bd902164ca41d3841307be0f6c019842d006a0a7e2a88fd71fba3f2c14f836e8aa3075c937878920da25a484f453ba0d2398217ac5a500ca496417a84f39e163efc10e82311fca44bc3d387f122623b5c7eb42f58aa601940fd82af056649642d2818f02fe071c11482f50a6a08bc11881850b0a19f41be8a5512be13cc21f94f7082513ce022903885eb16942a9806503f60abc17a88c688c7253419686e7062213421ccc55300ca496429b8231153d0bd62a9806503f60abc2d28bf720d109460ab815d0331077e44e817f2396077c12884090c520ffc943840b05ea18c4263805106d713f4079826283bf077c44e817f2396221c261871d0c6225048e6903f27e9077e44e817f2396221c263819107fe326c4b383e306d618bc21c862303be118c37c859a86d722740bf91cb110e130c38e83ff128247341b98465153a14ea17ac89d02fe472c94382510c5218c407094ef15ca0bd40bd4251910e130c38e84f32801064625c8250802717941b583c30a6e15440c8872100262c84a78839880270dac1e185370aa206443908379003a004c7818949060e4ca421d94f72466060447441918aa2)) (q (ReplayFast.packedGroup 6 0x303c29a856100263abc02c8ebd0a5617944a48e7900c219f41c883a11d623d143488b7906d218a43f48b7d0fea1c1c396838d08aa0842030c0130781013e027806106420c9c17d857b0afe08fc1f9804f064e0c8417d806124b20cac4b380230a6e46f418c8da509310186193804f0642141c28281c700c21ecc17d406180c2154c0278231045229ac35185890e320ab4363853700e2013c1188061045e08a45358081055a1b1c2c487191e320fac35186910a6e0c9c65c921705960afc19083190a3e076419586b10ac23cec059913706f6014420b80970fbe20d443b891916a62bac5988b4f0ba655c409891130911025e3ff879d0762082c8b088eb0fda397483f8e708103013c15686c7064e32e490b832106562bcc53c805116f22cfc4ea84f92ae205447794071a78a27042684061864e013c19082f0809f13ac006832700e2013c92c80610c01013e18c8507064e01c46a0852f074e13ac358804f0a6e13cc937906d2152257c555404f810201c42838319064e350419584eb001a14bc0e385050f66154c0b58097229e12a411780ed0afa0c84261804f185e01445ea8715113e064c59d40978c025492040c5370632141c19380711a8213ac6f083ad007614bc1d3800d0a3e1ac48e6808105720dbc46e87ef06da22042c984f320c2247c828407189d614dc28f85530d6205ec038825b03f60f84114809700da0ac436384f304f2430c79a9061217a05446d5409780e2087429783a709d6025a12dc0710a5e0c9c0f883190046096c03683a709d6087404bc537053d01c6275852f0afa071c28385050f660c84193831924b246f404b802304c201b411f840b00e20162297c5e5064e1624297822f082a1624261868689d70c8419385050aa6179431d81e50a5e08bc11486810d0e1c6436184eb0bea18f42084687a39a4ca2340c3270642179431d81e50a5e08bc20a463b8a0e14140e387b309f914be283871924b246f46ec80230632098218dc4fd07310bd638d853505ea1b0429742f5910e0c6c1fd4243801a0ae2052c13105ae06840828243014a0d1c36686cf11c20bd209ac291026a0cb223fc5cf290611fc31d46738ce6250a33ac0a1094d19ce48188e68caf2aec92a8ac686ab0d540dd463f94e23f34528463d9fea4f2452246398ad61f12319d28300a118be92e80508c4f132c79c4625831243e2183c723060d04e639181388c47028c2d884fa8b8f170c5f785c70c1118660d084ad277d05e605f875902f1136602188a709b2259a30ac1310d2e0a322c3d217201e161c53190c28b0f0afc1e490eb0b0e1a2c309c205151d183e3458a8e8c0b14b4a59460184a2259a2f8c23d172d178671482051c7909ae34b899680db231c036827504d50c1e183868c8bb70b8c2b489a9068e1b749d742df85be2a3a2e7d16727c649322e2c6510c5a0bac99445c18eb202ea2dfc75f173516e644882f900b116be1968e8725de3a322d5c41329b610522cec22d1559165e93e898f058e52f22c3d1b10b5e01621dad2b910020ed227cc2e109f11616355859a839315a40e440d588de03521c1c6e90705003e0c3800e8b070b8479343e193fa0f8209dc1b5027515de31485e08aeb102c1f9455981c231e212bc02904ad1546287860e8a671814539452782963c820e7c1cf17b114965fe821a860b174418244f9834e3d5a24fc1ad12b9118e5f88e0888b30afc502441f893e38e2044c92b011106f60de8eee87a73e3c47743bb894239aa13bc8ed056216a2135c26b04ee3d1a134c17b04d208141018f4284d33d3c0ff8f5e80db39640368269118d0eb6466853307a63c4a1d5c70927d50dde18f8050846f18443838561046e0c121adc2bf083d09f60ec8c7684bf027c9914253864a014211bc6370d0908462d8825e81e3193c6e0871f12fa471c3138253043503162d981a71ca224143f183ad1341015e02b80c5081229e411e89c9009608ec2d540d3847a034a02bc0c5047a015c069c40900e9015e062801308121014a5580d306f2140c28f85050a7208ec11881f900420f9402b85cd009652d47598ebb1cc23af47588ebf22ca150c0df823710e23ad43c9843710a605ea069c013018a52ac20287250b9a012c00b8019006a011c1bb823b04620e2c0fc850d0a1e0f94a5a8eb302f6398475e859108b2099423486c10c69031611d80c5009630da062c23b0026012ca5a8059271a0cec1e2823108c1015e02580d3047a08ec74083bb076e52ac4e485ab14f1012e0098c7d002605f402585fb078a1a2c220843b264a34640288a5f02f63ae40a889b28097084411c80c30192004c0be868b0882118c20183b7078a31f40628621086a10ec7708375235a221c540805902f63d6c66684f9142e38bc02b819902a201442ac902722fe012c7ae8e8d01e20d6c13e4211802605f41db83c518fa03148d6888707561c7c10882310476339454094ab1eb601621d5c413110e004c0be83b7078a31f4062868b086a10ec220853908c61494540805902f63d6c50b8e2f047e054410e8e8d03660eaa292cc7d018a3b84391831f11de014440f88f5142e3d6c5ac8f9689f3061c6ea84a300a223f40798c12858b0b1452c417d80261a2c29c84350c5a4dc41bc86290876006400e817d09f21c8c346864f02be33bc18f83131b8913e63458629235a13e43748a8100b2) (q (ReplayFast.packedGroup 6 0x9aa0d8c1b7029a08e40be82f10016103c0558be9022a09140d8826b89ba08bc6d24245848a06de0a68239057e002c11e81b704d62a320dbc14d0472004c11180c702fa0bc432e82bf0016103c05594c105560a94064874b000655540db8fb111a6011c0ab8380836f031c0de8e6b21f63a920bec14d018e088c00982eb036e0ae40be94c08573053411e8a8d036e002c11c82bf04d72a2c9468a6c836f0c9c005815f04d6088c0a682eb018e004c005864f064a06dc96c8bed2902440485f8e82836f0c941358223029a0bac0098ed5018e002c2078187057210bc85f81b6857355e435483f124c6189a135c325048b053415f82390016088c0098be9211e193c2268ed504d60ae4122845e8573061c20783f124c635b2135c44d17da091633094be8447053411c8013018e088c11bc2fb05720912111c14d04720a4417d41c793a22ee446741b79d0605f61178c2c829b031c009800b029a05f4a4c8bd702cf08bc230414d82fa031c0098cef0057002c11c8c368017002c11c802b0e7a52d42fd800b081608e439e823d005e1622062c5670ad62a3a015c14d001608bc2058239080e031c11e80c516a629b45a5856b1d76162415d802b1d6233dca3240c5834e03145468acf174602a46808bad02ce1ebc3d588130fb6499c041837b178205f40e341679afe26640ec93ed165503160d38e510fc221e40b38a851496031402c41678c723514564414d801608bc2058239080e031c11e8ac316e22cfc5bc80a9034e29e41678efd090a15842b28e770fbe1f8c3ed8d1f02fa1dac40987ab16e649446bf927b020e076404291431d5e3194091814d07a9039e601810d1a4900be2fd8651021a4ca2005c22f036e102c11c8407058a00bc07385750832002c1788da51c3a25941878c26801706dc16294f7047a102c0738287005e193c20385750832002c781889d062a1aba073c2c5036e53dc01782392a9610c489b89b6805f06dc16294f70e420b340178575083212340618166805f101c20581b7058a1c84a7b82cd005e08f4117842f113a12a415f8239018e31847a982cf14f22b0c5b88b3f16f22dcc5be8565066e16cc05481a71ca2158c91a87e30fb6204c3d5823707da088c1358da10d2619040b6402f8bf20e7c073802e859b08bc1c882c50e4206dca7b840b074210ec34283e904723f441328fcf061a101c7f98301264e142432e80c70172014416694bd1b62263c1d18137037a1e8c49085ed1db10e8e5618b71167e2dcc5be8b750152114a1d0c30d07220b147f993270a1208bc2058239080e031c0288c6115862dc459f8b7316fa2dd40548482861b0b147f993270a121c840db840b080e17e41cf830d07450c060b4906307c63a441808199004200a42924391845e102c11c85611252004c22480ed059e0b149938509036e53dc25482bf045e08e4203823d1ea601440ce839116a62eb423793dc87233ff42eb890510ee2d343b58af8859f08f453c8ac3167e1b545bc42cd847a2a345368a8714f2192453042c584720bec1478291081608e4063802705f50aeeab7839119ed0ae614782fa824f08f441281270ed61f7c1dc8b510f762d4a15bc4fd07b90ac61479118853f49d42358b8a84b7011c14780db069611046448ed51299095e11e8a8c848701fc962912e81eb09c407a421184860ada0e7d255111e518c5f141c79f76257c7a24193859a3f920c7c27304ce3dda0b0c5e11c5d04360b085350ab2064c0c7810c808324a40204193864217940b0831d23ed063e2f28161125214d40e78890830b008400c88a682c3179401540458b66028427d402b80560c74022810d023b0b1416d82cf15c50436494895f008100ae316804514be00ac11f8929018e0102084c8870d4d0116494867d0cee00ac0228579285e509c30187b30c5a24ac29a8109047e100c08680c7023904364cf86e5021a0aea08ed42f0c064e840709427047e047412b8585062e0614932803501922a5201ac40b01720e9ca138467006a0dd426588fd150240dc2d78f2e821319dc494942f0c06042415d817f031e0c4c11041098cee24a418986e4808b19dc494853512920aec08689130cfa236431685a8805719dc4948535008a04240158949130e0aea084c37104523e7a059c0b514a900ae0228579016624a411786770cfa257c1e1802b056e40e4084816b045201240bf8a55087e0842015c22d0cfa14d433b821d005615e40c980b31252180c14587b306e216a49d08585003600a4a33832d0bd605844c040b3843a00ac33b867d125214d41be892b04522a62022c21d005624a40e380450d4e02ca022c95f008902ce2e383fa808b14d433b821d0056071c2bc81930cfa08b402282292a4a1b5c1fd85fd004614fc21680b2848f39ac7768e951c7102cea928579279205ac3168601065a056c0594045838e24a411685350cee08740158579032608bc33e862d0c12171c9b48c77131a060412380450a360cb2022c04512b1091e218821189da104a0e3c535129208bc63b84108327187c1b8824681670f0c22240979c9a09b474f4061847652d2020c0131d5e38bc03083a71cc249bc0208ebd00e21fcc3a887e9102e446c3f6852b012e3a34076886b0c222c649b2915906064d8c0cf870705fa1dec6428e9d08724ec475a409782f603cc040cd431d1901c66458e2e80c3) (ReplayFast.packedGroup 6 0x2dac35a8f41004e46ea0c5c13f047a0c9411c81ed036206dc5b5847700b20c9409f8239047a07b40db8b6b272221243d58b5b1fda002c50d8abf0b6e287425880a91c060cdc23b818b0da2005c0638abf015216dc50e927b044a16540428315052250943d8949321ae03bc2a541b792664ce452341b196da4ce45f2413f847204fc0058b50827f002c09f8a8a82cf158463e413f827e0c940058a1b05c2059c201817d96ee18e41178acc82cf04fc19284850fb61eac17081670016286c0638ba10b6224142b0822f159a26646bf8b2903b20baca55416780162d44192813f00162d9c50d823d28c61f8443c8167120a03145c98403200e2a2a0b3c00b14362d9ca3185b10b66059c1178adc82cf002c5b3816702fa29fca4c8a7482fb002c96b84791895059e0058403174104fe005823d1775009e75d861101da009a093c4b100a1020675e8eaf010238ba08bc2651dea38f476e87a31cdd024650d8a1110fa21fc42887e527fa49145a1407381da030c11c800b04a2040c093402b8192030c11e82d1168e267a00bc09100e600ac00b83b70016045c70e938c822f031c11c82f911223af2048c073002e0edc00980c70472045c81292d902fe024411781fd297a29b2048c013002e02440398117204a0edc96c817f027e100c34582bf018e08bc0fe94bd149a497a09fc0c7047a2a34a5e822f03f9045e0098017012200ac0398239076e1a2c15f8ed5001608bc666800b104a05947e08f6a821f08f45ee846b17c501ce015800b00e632d4039802b00163d6c00b809100261a2c15f8ed5281201cc1db800b089a409496c908f2af2061c0bf8113021e149439182f1297e12a467e866080e7005c0488013001600ac0b3938d0d160afc76a9409022e0edc20180c7047208bc0398825199a04fc0b28f6b0662518c3f187db102605f45df8ba11756499c22a83051ce505f6235889f17621ae473941678122004c0be908f02cd05f600b902504721cf40be816700e708e40158091002e0edc0098ed500e505f61178117002e409411c873d00162094064802b01220edc2018013018e08f405c879b0ad205f45de8ba516c62cb48a98ad082fb11341d38ed525b255e40fe8103030e263c72d8e651b3e1cb4a3187fd0fbe1d443b580950246052c5918c672895045e0158091002e0edc1d38013018e02e408b8205040208e4064817d0d163b540d8844d204a0bc413281650ac608bc0fe898f1cfa48040ea878900124dea0d8c22f0026005c048817d1daa08e408b8201040a00ac1db8403001605946668e511ed61f6c3d58d7f174211ac5ce417d8472045c10082050056005c201800b047a059c5ea8c2f0ad2069ca3187db045e1eac56c8d7f1795059e11c80170026031c81282f902cd045e0158091002e0edc0098239022e1a2c76a82bf00e701cc0b2c00b047a2d4c5dd889f08d612a45d68c9d2af2108c8d54073802e0244009823900560edc20180731a4616c42d9822f159101ce0058825080633345a88b4b211e55e42d8921d084601ca08bc2390056024400980c7046e08e400580c7047a52ac117845d15b22f5436a8c2e8057024400980c7022e19740158cef047208da015c1170cba00aa08bc013012208e40b2800b018e045ca608d60827f0c9c2a64117845e05f406480c30472005c048801308060edc0b28059001608f40ec83e9001e322434292d903321c0c097813f05d60c9418a8a1b066606c4254811700a24bf45a88abd11662d2a0d8c2390016286c00b8403018e08f47748117067d04fe0488013002e08bc02c83e91912032400781d90472100c00580c705e20a9409f825b1b7a234c0e38ee8827f030c064819902b6050409f417d84720244009816500b2031c11b4165818e0afc676860e829b03cc028409181220cac2208013064e08e4005822f018e18a43a184fd00b205ec0558461127203cc50140ab80164e32048c14d0882031c877822f0472002c05580c90186005c1db8403002608f405c8375087610d43169579065a0bf499688fd1c763ba402582bf0cf219fc1788b4711ca05940128e8317ce066435285cb0b1a0244840896301e63da20b2c2390016144a0a6c22f015608e430880130016031c5e9843b02ca05342308c3682cb52d402c414d8472002c50d80c7047a2f546178cbd0e2a176c8228a16815708e429c80170806002c11e80ab0e5208bc19288c50c6902ae0a580c90882005c1db8403087610d45dc86210c5a375469b9027045e012cabc8239057e19e417882bd03b202ac09fc0c71dd208e4005823d104a01cc08bc1cf29121f6c5d08d05159902ae11c800b018e024403988251ed60d0c3ed87ab1afe2e9c5cf84ab1741024687780b91c7615c40488749102e3b447538b891dc9005e009800b081e02ac0a68239044605f433c843b086a14e4220862d0c5219fc1bc80170036007425280c901ca045c0b2813f1baa2ee4044822f05e2385c7d041178016103c252867f0f2a18a433c82390362045c846801f0d5604d208bc239057e002c0638117055609aca608ca6836308e4005840f015603240728bed0e9602241fe8385057a0bc20bec1b1036e088c0a68239018e05f4178865100263b54a04854d001609141358e1d022a44dca4090bf2aaa3a0a135c00b02bd091606481b7029a08e40be82f10016103c055815f022a))))) (q (q (q (ReplayFast.packedGroup 6 0x58c6de401d877a387400e822f0caa02bc06480850472000400b800b01c6055c30e891308b202ae0558058803b000405780c901860b04042823905f61a0c32880e5043604fc080801d0d4e0cb209fc23900020bec341865101ca086c2bc857f0806211c05780c301f6043e128888717cd03962bc83bd1c3a100c00080af045e030c0428239002e002c11e945922ea50dc0718163171e0942071cd831fd502be11780c90186021411c8001002e08f405780e3027e0bec17881670d06039420183bd0dfa055470e8d8f1866123c4a640e58472000409f82fb02ce1a0c178822f0192030c1f9810f01ca236a0b3c155045e08e4000813f05e2236c0b380c705f6502432882bf002e112c25480c3019202bc071800b081e05f46c7850f0a2a062c0c386252aaa0af20c5c7cf18c24eac4a3417d8472000409f82fb1daa005c2258085001635bc4a64167818e08e4000813f05f63b541788651002e030c06480af01c608bc04283cb2aaa055446d82bd030e0f642878d8f1299055611c8001027e0bc400b844b015e03240618085001622e415383171ade066209fc017045e08e4000800b018e04fc34584fd02aa0e9c1e595550751055602c868b07321184a4c413f8016000411c8561045e031c11e8825046a16d2093c23900022a02087c0170896030c06480af01c60214005823d050e0fcc2478d8f08b6313446540af802e1122052d569014a35cc44f4085800202140578742810b02bc0428001047213f400580c7186e0164055822f021a1182057c629010b08e4000808509fa02bc04282bf1abd02be04282390002297a042c32b06320212052cd7d15d102160878085080608e459f810f0472002c50d80a5000208f40288b53015e11cc25489152a0e2d52087c0850806029411c8001002e002c44f84a9239a110c18c88b9045e043c17882fb11b60ce2087d32b056d0216052832b0632021411c8001001608f40578050810b0cac04280a50952330c8e68c1b0dce1c6425482390016286c11e8c37024e04fc6ab92551542043a09fc1a32719049e404933912290216005840f014a08e4000823d010a0bec18c832b00a202bc25484ad2a0a1a8c4bf897c815f227c8408b531f7a2cc2042c00b081e0e9c358801718060212052c1670472002c1958a1b0d62000400b823d16a22c0c5dd8051027e39440bd87e31936259c3bc8127239a0c6459d80a5165202bc00d822f180615cc5668a8b02aa18e420183e50109059e11c800b0656286c000823d05f61c640aa840317422d445dd85b1120a15846a941558472002c1958a1b047a2d445dd817d151504fe0a68b02824f12a4581805101e637ec25f8bb2823302247784001864e0002087cbbb24aa2d4a042c0c71d7a005c06390590b4e21bc3f880711d5d009ea4385d28003021418a831d027e009c3898001064a005c06380b9045e0b2c5248a7714ce0d3c4fb88f10b66083c25892831b22055491c884901261f340cb8749264217cc2a08ce8810b04fc04280a9a4ba094a042c0011521009e12b8001845e04fc19280270002021411c80a9113e4ce4005904481531c4c0058a1b1b0e1394426884f112a21e40058b5508ee15a420d86dd1ea10216192813f004e000411c82e10016286c50f82e716de043c18a8b34800302141708085064a002c11c8a1b004e04fc08c831500022cc40878050800316cc15f800b14361c4c5328a21166e19444fa81311956100c5ae8d87015200042724119810a0c9400582391436009c09f8a071582043c18a8ab6821f4a0c425887322f212c46c8869706ca477c8d4859f2341021609f8119113e08e455e813f004e046444f8713064a002c11c8a1b09ca213c43c88490f56043c2018017018e02e42d9916d0baa15840288b5716961b444cc8d7f24f62c6c0ec808505d63abc6518c6482330c940058239004e04fc00b84a91b0e18b490192550896110c3f090bf10f23dac2288561051e31f2087c325047204fc013810f02321c4c0058a1b09ca213c43c884d0ed6227c62590411bca2ad208cc12702ce2df2087c325001608e4013813f021e04640b38b49110a4954966867282cf27d423a928d158104661928126821f04fc0138713064a002c11c8a1b09ca21543f29463109e21e4175810f1576059c8b6410f88ea0162013c13f064a002c11e80270472286c8df810f031606dc272884d0ed6046444f8af91bca2d8481e8b1c823304fc11e8027047246fc192800b1436043c0c581b709ca212c8bc82bf18e649d45b68a1d08ea04642d080ed0c5a0a5c1208255036106de11e8f9d05c2208a087c027047204fc19281b7021e361c170862d18fa4954a7883bd02c9043e0db810f064a002c0138239143604fc11e81c718e6244c9f6824104aa1bbc0d841c7847a227c5a941b7821e100c09f823d004e08e48df83250016286c00b82bf05d6039c0db810d038e139444f8849163a2afc6698b5a838f12a4147844a836f031c00b82cb047a02e4a5e898f1ab206dc90187e310a218cc5e141b796da2afc50e86d116b5043e0138017018e55541e58325001608e450d813f047a15e48de8adf1a9e1944a178315048206c4087862f16c906c68df84e7291221245b68a1d16661f34990418b847a2e645168b4505c224ca013c239047a062c2018589001617c409f8fed064a031c0f681b1036e) (ReplayFast.packedGroup 6 0x31ac19d9254818f0d0438f8651018e0afc6b985e5269d031e5be889f09562dd426f8341259a3082061c231158d02e60868d1e815f000420a40ab80021042048c1050c8605b42fb82a080f313dc52d401180221202039cbbd00e6278a01ec091065608ec4ad832501a608f41e480a500b200f45b1823100f22f144f38ad7094d01e641d933900f2278a01ec32512b60f240528059078a0e9c06988870b9a1c7c37a8231069a1a2c326925b09b200f47ad860908c60ecc5f940a58476177c2f384fd14be46b42fa40918802256a042c1ad257642d203cce49174101ce56a898880cf1c444c48e4901422b1201ac5390ab100ae234817a804b27340d58aea803b14c4302401783fe3a22005c03b1a79000600e810d045e0324061802b004a05040cc8035001e031c033898f298208e400082f1022a0afc23e814b010a005c005823d017220947a9815f1ed6333404a834708060f2c5dc84c10e9a1f7c3f1837b0b4603b4420876b102612d419192671739019e01280c9018600ac0a081990472000401a82f1022a002c7ad8c56806b00d4012802b003a043404282390002002c5dc84c108723e348d68c36806b00ac00e810d045e005c00580c7195e016468b846102bd0096117823900020094033845d27da297c01a8025045e019c00e810d018e1182033c02b003a043406480c30472000400b80c700ce0f2caaa807308b2180c6594073818e005c00e810d00ce0f2caaa8025253200d2033c0250056007408680c9018608e400080170016031c0338c612aaa0c5c18d86210442116402c94ab17d1019e012802b029608bc04282390002005c00580c7047a02e46b9805917d2133433981a70e160d1c3f08879053e2e4407285651efd009611c800105f60bc415f802b003a04341178085002e002c0638035004a019c039843f062e01e4048802b0186056a048c04917cd01e633c867f1d2224ac52140738b460f2c6308c4280cf021400584a90472000417d801d0cfe0bc415f802b021a08bc06480c3002e031c18b80ab0faa01cc07d825102be043c0888421116d00d6042823900162434a5f402b803a043411780c90186021411c8001002e002c063802b00f202441e59555014a23f42658e83006a0afc6b64035818e005c00e810d0016000411c808501860324117802b00f202441e59555014a23f42658e83006a297c6b64035814a031c0058017000208e404280c3019208bc00e810d005601e404884030796019caaa8187022a0f641bf80351fe102960638017003a043400580010472021406180c9045e00ac03c80910796555419686ad0622050ca2a82a715020ea2048c32d19b602443568311179a050ca2a82a72955024666d88850996285c0078e8280f308e40428001065a0bf406380170596007408680b918c23d54aaa807924fa4a84a5e4079802e031c00e810d07763d5463083a70056061c16580e704720214000832d0192030c8c887910e9e01e435683110286515408a888d09a901e606480b909aa024c1f8807919020332015c239010a0004196801d021a0324061800b018e06641848147012200ac22c8d6c812308e40428001065a03240618199028e04bc005801d021a08bc00b80c72aaa0f2c63088851ae6251c05280af0122117417b8464815f00740638e53087e3ba2048c4cd0ce62174520402ba9560bec17886790579007611c800101220bc405780c705f6194409f8127022a038c00e8fcf0e0600ac076822f001608f4a5e8a8d0c7e242c0d48a6f21fa293a09fc23900020244178801d018e0bec7e78703005602bc076822f0192030c042801700165554142800f0796318470e8199025e094466d832d0622221457a813f16862e5442e8a2a827f20cc5a040e381c608e4000809105e2007417d8fcf0e0600ac05780ed045e032406180ab00162a2c4858a86824f032406180850472000408140e38472000404882fb05e2194405780c901860214081800104720244178801d018e263c00b82cb049602bc042800b01720a9c071927d1d0601fc94e86b919463b2a081c19904a2408415e40ab91b604546d28309033102460008239003a00ac117800b018e0164345809108ba05bc063801d000208e4015822f0d16016400b8d17001632d2048c01d0d16000411c80ab00570afc34584fc803b08bc11c8001047a00742c4802b01220afc52f84590ca2163a048c02b000208bc11c80c70122236c178853b000208e40058aef0ac208bc11e85b4812300ac11e801d0b1219740638017000202bc165856101da08bc06180850472002c093805905e219ec670813f0cae41dc83d870722da21fc04887e504a239440819000827f3a8477790fb2611049e005801d02bd03965c88451158d00ae11e801d050e162400080af045e03240618239002e002c06380b9266208843288309033218740818115054e1a24381802b00b213345f48331034e0d1c7578e871c5e1f6c651807d00f605da015c0c9000202bc11e801d050e030c11083092662066408a89ff045e187400b82390016031c6b99309005621a4777827514b100ae6b984751b15007600e8403045e08e4000812701ca0bec17886830055039600083bd003a194c2b08059045e08e40058825271a33347b594f1125a059200ec0010ac208bc11c800b018e08f400e82f114be209429d85b481c7)) (q (ReplayFast.packedGroup 6 0x520c41b88111a3603362048b52814f012c99380a68137012c04d813e814f2d54025813f255a2d4c53694b50137295c1868b3f07fe2d2a04ccb1b009604fc53681910e7a069408280a7013203c455e809b0eae1d4c3e180ff16ae2d3c0668050813704fc58d8a6d0e7a069408280f1157a03e404d88350eea04fc0258b1b14da06445a7873d034a029c04c8b57216a2d2c1ff8b3f06c62d5499380511182520c57584170c5a1124009954a81ff4c9c859898516aa1bac0c488d72619026e536873d027e2c6c082879d009606940788abd216a02fc5a5809b07fe17242028b3f16a615ac965822a81f308c45a940f1814202fc3ab87530f861eac0ed40cd82662c6c19a813f106205dc92680a3079a31bc5a54099820a04fc0d2833501da048c3b387ab0f7e076c04c8abc814f012c0ef8b3f04462d5423c85b8813304fc0d280ed02461d9c418804b03222d3c5ab809915d603f407f80f900a240cc05881331322520c92681771662105c1e680a3028a05cc5a540998ede22643b688790ed245e40258191169e230402892ad264e2d4c1628b54809704fc5a881ad00960cc45aa94b50131012e09f8b51035a012c5a590b50eb2213c9c88b55014e53340a0813f27222d5432781ad0a925444078862d16ae0bc498e92cd169d029e09f8b51035a411c2708b5709520c3a025c0cd16a204fc536840116a607245aa8329157a0e9c0d6895312ae044c9fe802d109a213c0ba809f013a1dac3ac812b024a02ec15f8a810096029c01b8eed1d8a322c29587e907aa03bc3954113827e29b42008b5303922d54a6692d90c9e536cabc8113082e4c045a7849f18ee2d5ca9294ec819b10045a9813f16a20e9c53681ad12a60dec1de839307e20efc1db8b4d299a3b147758eed1db6041c22b93fd0a56158c2c88641109e03342e04331827e2d440d68b3f04462d5c1d5884f0eb202fc0508abd046202ba194c33716a204fc5a9832908ea2cfca668333102a346c5a5839306610cde09f80a10eba4ae2199c37b16a604fc0508b51005a0cc65a9813f16a2533470e8b1b0e8229b2194c0a100590c6e02b8a96828704fc5a98a6d14ae050c5aa86231ea6088c3148b51167e130c18d4143828604fca818b52828725e4724814286472a0454d835a8637071ca82430f838e3272186c5670e1a11e4169887f11365474a4642d38eba1dc41694223864e088c1d3830d015d088e11186290e3212ec44e92db098605fc8e686cb0d0a1a84027c2f1009e004c26842238c521a2c2f283a70c521c64a7886cb098602ba027c3190e32088c0279514861b0c9c2f286290e3234d4345411992560462078c58101e102ce2e480b286131be41c1400f82fe003a183c5871df103d629480f4848b141c122430581ba20ba138c27113290bfe0ce92b285ef382c29d42f598724ea2142c67d05090bce2f384bc85bb2b5425342d9845209da0f9c1f3034500b6016931882231c8c08842d18bfe1aac08542cfa44a3efa166c10d08950b1616e85691ea21b7433640738452068a000c00100e50096000802481d7221c07542c1910e171a15ec887060d04e644381388577000448042b980020d5215bc0010b5503c644380f082e7221c0b9400580020012159c00106d50a864438494853f221c2134285910e0df213ac001197d09ae443898a84c700044e1425d8002098a12dc8871ec5095e443894084ab00044f8424b800214ca122c8870aa108fe000825c847b221c81d4239910e0f4a11bc8870e7d08be4438c1e844b221c1fc4223910e14720acc00102b1088600085268437000480d420f8002383a0fec0011c2507b600089bc83ab00043dc41cf910e1eca0e3c88712f9007e443801e8377221c30441b7910e146a0d8c8870a2106be44382fe8357221c17941a980024afa0d1c001047d065e00081ba8067221c019419380022722085c8870215063e00089ca831700044f6417d800227aa0b7c00113b905b600089e282cf00044f341658002277a0abc0011399055600089c6828f00044f74143800227920a0c001082504fe00089d2824f00044e741159fae09e48544111821a1a32087c949009f04340274017a956043475f80171ce502e605c8cf681cf268c0c7819281cb0a0c5ff40e380022edc20940cd86ae465c64540c7a39207d2061c2d505b22a3a033c23b00cd02665f0939080cf2cfc04c8b77019210141a080010186270c03382bf06861f8c3ad80c6819300044ea40c381324ab400089d900ce0afc1958b950186129a03acb711bf22df2033c09900ea1c4403392ad000229fc4ec893f018702840614067868201d432e8c6b013200044e180830fc61d6c03389d91072030a063d0b516e1019e202807506821974635800100b23e541188067019101d65bd80750e3e55da03ac3410ca231ac32d80010732101403a80c700b211c45b940c988e2275a063c00113b62e6c6fc8b8280eb0d043288c6b0ca2196c1cc84c700ea1be437886e900b2124453d84c309fe473417a80e104623b9c50b838b02c2259c159409989be033492a80e301922f5c32d80c701c60324195809881c7031c07185e522a1038e063834101c6039404cc1af0e2e03341a387e310a2495406384df17ae0264399861916e9039619482fa81c7033492a84df0cb62f5a066c341057e31ac064c5e50a89031e26f8341018e) (q (ReplayFast.packedGroup 6 0x24c47f80550ec5034685181e721360d642a187870bde420a066c041001a3f5c853801b1e52031c0bd90570b26054400a80cd23660bf484f90a301d24dcc30680d103ce122c3eb40d180823f5c12790a700363ca400a909f018e05ec82b859302a203348d982fd11720994900878d10d61e443a78789223a442c9b98299029e00e4852909d27a24f3c8b28093191a1d8a066d11b0f12214c84140158082003400d80c70029024e03f87890f22446c88e874f225e4f3c04985b709c6225a00ac17b01a23f5c853814b1e52415c03f8151214600e40df9217041e01641d383bf0b16426c854844f0d92033481683ef002a20845c4841d20da11f4145827709d2132a00ac0d106ba164c03f8039037e1ea43c980152366480410b82fd04ca09b4287826120d903361ae872f1249031e020800d1fae093c853801b1e52010c06680c7214503367949057019a10cc84f40cda14e429402180cd1fae093c06a8bf323221e240e280d681ab105c02c8043214a1aa486a909b01aa035e21f90a881ab1844345838e819b150c86a909a818f415c0638c3d17e5031e2c9919120ea1e2435c84af2236205c85491b305fa10e4642909f276241b200dc0411e520104006801b21463f5c01c90a7049e415c2c993651b560b1c578874f0d621ae42e6821d0f2242a4a0b920117e609940d1805d24b60d4c5498ff08037006c0ac80508037429485380c709523f5c01c824f037e006c1df909b06b2150c066861120ae164c3c289611b56014434d8997063e0242066c05902f63f5c85290a90d16094c78f40c782f63f5c3d487932402099408a826d20da415c9b180bd85fa026e10793c6803705ec7eb8039214e093c85281bf20ae164c04d83eb017a079c00d909b0ffa1fdc1ac85430f521e4c42b93632402092417e8265022a41b48a693c6817b429c84e93cf225a4d9200dc09b07d6016485281e71e36426c2a1801a8137026c055401b80b20e341c4902d089a113c6f9909f0032006c2188ca08137034c20740098012218a040cfe31fce3f641c78fdc8083425c006cebd1cc20034757809b1c5e3a3403f8041043a033489040419d1a026c0068eaf01b2026c0208ebb0102184400b800d1d5e38bc06a936305fa031c43d87910f1a1d3c43580bc81ab026c717800d1d5e03363d3911b0e9e219c05ec0bd08763ae2063c00d1d5e14e4020826d1d3a156430180c706120d3433781a281373a34040809b1d0a3afc066817b10a61e344358789102e08d4717800d1d5e464c9d3821d1d724dfc2178eb11d6a4e2402c40cd9d7e0034757843d086e3ae402c8eb50bda004c75d866501ae3a32040ce2f01363aec746852d001a3abc01c94170f121e443c6878b223a1d3c4358731017a3ae421d8ebf0102016475986651a4e43241db8eb0817b164c0068eaf03a200dc06c8ebe813700340098eae8103003475780bd1d62505c3c587310a5a3afc2698058806f054401b9364801b3af41b3800c80d31a5c3aa400d80d23afc0208eaf1cc2003474288ea80d301a47468eaf1c5e309403f913122aa020465187e90262446c89780a103d501a675793d91cc100367578e2f01361734034810d001a154c75f816b27b205ec74680a7043a068c92c831d0c01029e897846d0f4d01a60ec8eaf007614ac034836f0fd21fcc88d87511d1a44bc8328f730142434c0cf873a80d33aec2b59095074e1464197806927a63aca04dce2f1d5e1404746409987de09da048c04b014e024404d804b027e029c5368099169a2d5445780cc812302645a6813f14da012c04880d516aa22bc9568b5281ab4c9c025409180960c8c028813f01aa2d2c0d290b5014e2d5c09f80d51696028c04c8b4d020e29b40d2804b12ae1d5c3a9875b0ed61f0c406887d133a495c17f80ef16aa2bac20485c516a63d4c0a18b1b0b6248f498885630aca0cd4323809125a6164430a8d9681ab012c1ff80a7827e29b40d28099169a2cfc06a8b4b014e2d5411180f116a63d4ca7e8abd01f20e1463b40f981322d3459f80f116a629b42b5846f242e3bac09f8099169a2cfc06a8b4b034a03c45a98a6d014e2d541118f5329fa2af46f3804b00264c9c0788f03027e02645a68b3f01aa2d2c0d28b5314da029c5aa82231ea653f455e85c900961c8463b81d90aa60a1407c80ff0ca23e041f3801900520c54080850a81ff02645a68107027e2c6c39e864701fd03e609f8a6d01322d3459f80d5169603c40d28b53014e2d541118f5329fa2af463b81d9020e012c19680f90b8a2c6c39e80ffa7ce2c0207cc04b01322d3432385c5163503c659f813f009602645a680d501fd029e09f8099169a03545a58a6d009622bc2028b528137130c187409994da03e45a9809916aa52d404d4099827e029c028819d01e22cfc07c8a6d16a6012c04c8e1d06f61d8c5a582231ea653f455e80b50b9215ac11581d9020a4ae40ba811304161e7c3b782ff0b8a2baa089c2bf017104162b587570ffe1e741d8820b04120b6c9aa40f981e204fc04c865b00961c9407c8e1d06f610145a5839d00d2314405182eb1aaa4ae43a9880d24ee16a207cc04b027e03c459f8a6d16aa03e407fc405169503e62b68479296a028c95c82d3076a1d5c44d876b0f3a19c4a3b93d9041903c604c804b226e105c70e837b07fe2d2c0538051027e06440ef8b4f16ae) (ReplayFast.packedGroup 6 0x415f84050812001c177809104620c9c00f80750191007e001800105de0244175800f0bca11bc316954d15962a1c5928b9d05920592003c4090006485c01e840500020afc11d80910042392419382e8800708ec1188001001e1794178805b057e000c2e680070596007c0668067081a12842598e81075e3b1c2f18edc803f001c00082f105f6194438f8033079e17947e7862900b610242ef8f81003e015c18b84ca803f0e5c00f40578006001c00082fb0e3e0bc43288033001e179402d85df1f020f2c7408409074e0b2c6928fcf0c5217347ad94bd131e168c47a805720f2399a003c00105e20bec328871f00660f3c00785e51f9e0afc0018435226e4994030840903760edc03b800680c30004178800f05f61c7c2f28fcf0c5210d489b86110876019c048815f08de37fc57f8bb11752014438582208067000400782f11b4a00cc0af800105f61c7c2f282f11f9e18a4859832c8067000417d871f001e17941788fcf0c520cb40a58da500b6173420480331a4a0b2c4dc85971eb500ce00082fb0e3e17941788fcf0876000417d871f001e17941788fcf0c520cb4030805b088243bc204814b1b4a0afc00185cd1d5204f40dd858d06ea3d6c03581f9006652f44c7927d019603a40e182c715e201fc0ee84f51d9901ae00082fb0e3e003c2f282f11f9e3694314832d08120afc2208dd5076e3aa402d806b00ef0764074406180020bec38f85e505e23f3c3148435000614342dd843b10b2290a02bc2cb012217946928001057e000c2e680571d8e3b0c7188ec9040241e48b2819d10ce44741a193cf0fb61eac7478d7f120d015e9a487ed10d6015c10087f30ea21fa488e911b0122000415f800300c238fc76f8d07033a0d0c3ed87ab1d3222246bf938e80c3000c2e686b322ca3a4a02bc5e50006173477a91651db900962538bbe801f00940078232804b08ec048882500020afc03b400f80020094132823b00b6000c0074025846208ec048819d00020afc48c80770fbe10143b58f6d004900f62f280030326045c0b3856d019100865b8816f15462e92007c5cd1dda38e476d8e6b0b223e8a000c31b007a034c11d921708020f24118809100023b84665800f02da0b745df400f80ae0142000c03d00a208ec0488231242e1004069800f0042000402bc89f126608fc0428ba6804308ec6659216801f08ec0488231242e10041df803d01a6003c02b889109fa387401082e3188d015e11d803d01a6485c1df84010462003c358805101220e9c1e480030b9a000400a84ad15c20da43f487ed223a21ac27890b11a16417a007c091001e227c000400f8122224470e8c4724ea003a010c0d11011003e1718bbc8007000c0078401242e2a5c02b80038bca003c200921700420fc40438c6100c2000c316813704ca0a0c32e81bd064a43ec20f89210bda3a8c217823105d630b403c408780420184177800f080a0afc20080870c9e3082043c0210bca018438f82910d09018611d806105e101e6010800f0bca08ec04882bf080a286c1a187e30eb616f41f880070462100403c87952a0a024490b85cd019a263ca5e927d1d06248c4838839047d01e62cc81bb1da9018600785e50476024401085bd0e3e08c41f88405057e10042fa88250b320184152807711b6057a03bc3430fc61d6c92a925325aa05b2030c6510e3e157c0dd8fce805306244a64021801e0fd41f885e504761014200921705f20bec033944900422a3ca6082ad0bce022419281d4804308ec20282bf01224954551816c8033126c34c8e811c39003e1e68019057e08ec00783250462024402881a106861f8c3ad881300422b2441c816e80434a5c85a818e8033015c54b818507ca16642c6944300320e9c00782650476008403084b70e7900862e680150072296c9378fe48033485c18d400f801e015c00c800f242e2a5a00cc021001e17341d385e5081201dc1e28d250032005401c8231047600a450d808700a202441b783430fe61fb43ed879310d61eac03c84630d6613c492e90ac80f3173404988d100f1021e2ad925a8033179400c4077801e015c0078a968053008411d85e705e6239408c8169092e01da010c00f007a0c6a00cc0a5001f08ec00782bf0b9a016c17d82f10e3e1944472892b07ca0064014802102024c9c966941f029606bc7e78441059634942cb8f5b1ac1008611d82fb0e3e0bc4328892b07ca00a4472800f004217d460d8f810b5205a47fd832c804308ec17d871f05e2194449585bb0376177406b400f847608c41f4800f12561c7c17d400f84620f9401081f90a7a496400780d5054a021c77881991af20c4423e83e904760f7c0ec82bf079a446432e871f1836135c1968169092e052c0da815d1462103c1d380d915622bac074925481b30364074c0910436087c7b540d98b9a3e647ff8f9b0a4215bc43288430122495425a40d784760bec178871f1f9d03560fb8f6103e9034638d8760813f027c05f40cd812229e40c98a4b014226242538a8f04462a42063c1510d7209c2049d0a526763f8a03ccfe5007201e40f040098b26085410c93fb001100e601d8cc8803709944b34015802a257c0064015808200348538fd7049e42940df801b1e5200e4063817b02a2053c82b8593002a033483680cf04da48043c487910f1a44743a7886b01a242749e893cf22ca)))) (q (q (ReplayFast.packedGroup 6 0xce074870d033e185c0a68b1e805b00f4016803302ae00fc57583ff15fa007c5838a5714b100ce0ab802d007e2bac00f80330b3900fe01f802d07fe00b40088b0915fa0d045408df902ad00fe52c803d02ae00fc5838aa315e500fe0ab803f13761f8c3ad883906822ab40688af304fa160a01fc2bf005a0d0401788ba805b055c02180890642013c02980a1007a2c0c52e81c90e8201140168b0715ce158439182ed007d014e027804306422aca027c04f00862ab2027c31f00a6028401e85b3160606b438989f329fa013c50687af10fa225c8b58f510bae080c5058b0705da00e2029cb03007a12c445e404f807a2c0c428804f2409010e1168042809f0c844e84043809e12a458180530086052c25689d10aee088c1878af68087014c02784a900ae088c0214057809e233c02789d115d6014c01e804f160606b43898a81137649543ef876b264605d42548b0308d6048c0768dd5067a2bfa029caeb16064ce4583404f960608b48be8aea809b46b408694f080870cac1878a0c807f2c0c58884770dea2c1a01cc009001900de0068009242d00ce5838afb15e5007e00f80330de20444a784033803e346401980370786269201bc1b9003e1c9c05c803307fe00bc01b831d045a339401c803f021a15fc06493290892192c071842b049500fe1d394ab023a019201cc11d001100de0dc8727003e00cc68c83ff1f4a08e421f94f117de0c042cd4033803e00bc90b831d023a0032012cc770049007e177924905da00ba00ac56d00e5004600a86310c524a1c27e801f113a066c94381df07fe00543148631098e014404880110fbe1dac01980d5025100ce00887e30eb6407c85a81fc803f005400f8321242e18c431484fd0019007e2618d1922120056261871d0d961a8419083271986473490484ed02fe0054994804f000d0056261871d09da06040bf801507fe1b2c34f86a106420c9c18c8cc3239a482426381052232007c0198465073651a40fd4033870a0ff41f389111936111a00fc503093a1574756891107f90056261871d0d961a7c19083272412131c358806703be071c06f8013076e0dcc135825703b2446407f8ae500b2014404881ed203e023405740118106518c02b400f878a1a2c007800904ca01b422488b9062613f2007c00f00de1a2c5838009063a52d2007c009001e0e9c1e281e3002219a4335926f21a100460f18011040a199c5fc90ca8023078c6e8400f8012078c34583a7001e0f143098dd0801f0f14007800903c61a2c1d38613003d003e090800980120e9c00880391e6605ec00a93490fe61e4c3f4911b10a649bc82f830704ca039c03f809b05fa0c4c083821280130e9c00a801126921fcc3c9803902f60024429926f04ca0f2479890c11f6e417405e915480130efc0048015007205ec1d3801126921fb43f4911b0fe61d443c98853001e49bc02c8d3301e600da004c03902f600441d3801524de09b413293490fe61e4c429803304021fa43fa911b1e563cd479286031e46083c13082fd234a0022019c015210e00467858015007200cc0084037807e0e9c295836f0fe61d44240809500fa01ec08f811b02f1003e435852b007e164c8aa9159006e350c58c85a70ba2053c0078068806705ec7f28fbf01e6350a008c039074e3f940088015030a083c08b805902f614ac01f836f0fd2205c3f788811fce04547ee911d22361fcc66b8043084600cc02680531f9500ce02c817b0a5600fc1b787e9223600cc029c0531f7e44bc18e810680a70d9c02f9460806705ec08d811f1fce00fc295836f0fe61d9402987ef11021fa48c3911b19ae0d5c14b8fcb123600cc09382c30bde02dc07a94a70b5a198c32f8697001e0a32021cfdd1fce335c0bd83670086301c21482971f960134586411780b205ec295803f06de1fa440b87ef11023f9c08a8fdd223a0d9c22680430bd211c489340439942010c216411583a611c49c34011802a083c01c817b007e0e9c7f2852b06de1fa440b8059002210c47ee81151f962e241df8fd8822b0a2c9e3805f85fa45547df401182f63f942958fe11116004449e404388fa0f5c7ed403980b200541d38043022a14ac5fb88a700be04647d58fd906d21fa43fa8925022e3f7421c8fe70072136414484331f9623547f04119822e0e9c9378014822f099426c4115874e00547f2952f09b1044e1ed8018811b4bf4046410f9f4e490416740d985061762063c529018d03365be80cd0ada0362083c21d0111041663b808880e703140744001800201ca07fc00103e503e6000810e81e300045bc40e38002038a074c0011519036600085be81af000415b40d580020aca069c00104e90346000825c819b000454140cb80023d4a064c001140102be0008c188157000414340a58002181a051c00117a9024e00081a8811300040d1408780021ca2042c001167901e60008bd080ef00040a3407580022f6a035c001148d019e00080aa80c30004567405780022f0201ec001160900ce0008b12804b000415d4021800202ba00fd26f1f1500660008140801f028404e9120800f18a486640039ce63fe477b40018002000c0078007003e00649c6401f8006001c00785e5003e1004771815e803f003c0018327046200041778091000e0afc207801f2462086a00fc01f159219d45d3401f8146021401240078006) (ReplayFast.packedGroup 6 0x66c1a487df0f7a255413f407d801e52ac879933b13f229f43c483870b9d01e60078017051200b404880598d16030c0064045801e00fea558026804b1a2c0228439226e22da00bc059002e0a2c1a582fb002e01641a5800f125201e41e59181004a0224301828b0cfe19e401f87b70c1607a40118645074900fe02c80170696003c49480790796460401280890cfe24a4070828b13562a9c01f4079802e0d2c02c828b05f6005c02c828b2492005c02c834b054a009433c867f011224a4070828b13562a9c2d4832d0276103a00bc059021a003c145860327420384308807906a2009c005822d002e3fc454a407980b2003c145802d00ef024401382d50019016603b834b00f20a0c0168089043a003c02c8d9b22621fa488d912f1c8e09e474d407980ee0a0c016800f1c9a09e47654077801e08d40168c03063a404c0448789043a446c9aa806d801e015e7188ec9225e3a3a029c279182100fe196809328cd003e00780268073373401c8201049900e6808820120a500ce10594e11231003e90b83c50066485c0078bf712d6298c144803700ba0ad418e8890801f00cc90b83a72a5e298c01b820500660994007810d219e3cdc18e8056801f485c4af800e80671364016803304e6298c01b4033805a083c5318037040a0b5413381e3012204341a9826901323dd2013c03306ee009a019c053152200cc0138a8b007e0c4c5344033804e014c00f8a8f0072131425c805103262a44019803c80733464013c03900da4c9c0298a91004e01e4028819301d202440d392430fc645c404788f711e61f6c3e6875b0fbe1dac044821d0e2a014c95c8077013e05c4016877f062a03bc12192fe80f302440d3819300a203a492187e30eb61f7c3b58039095e2a240c88a8700fa29e423780bb02a201e2013c091034e01b40c9805101d2490c3f187d90fbe1dac01c87210a2e11fca798027150a2a2436c85611e2a0ffc3088a7903223f3c543873d160101f607481a724860ffc03e406d80da064a03ec7e30eb6069c03e406d951e02445518a7901222a3c07494910fc61d6c0d3806d00fb42d4542406d87fe00e60488053007200b454580a9152101760218c7c8073024416b809100a603a40c98a9115164574411862f1eb629e4036803880a70044193802d0642024419582d7186e15dc6b6404f845a013201dc2e10019002e0279217078a1c8c90b868d0c6e0e9c116805d00fa014c03f84630b2601346928bf300760f540058c8b0d660db40cf80a1017e1fa42d987070ea6446c14d405d8e460174549404f863a1c8c11694ab099e19bc02781f680fb0d2c5e44079834a503a03bd2b902ea1c02030c31d0111014e167810f040a07fc80c404d809a2b34069805101120c84569803f06262ae2026c0891496007c5688061031e295c1738ac907fe0c345614043821a010c026832517de0c5c18f816301a6004c0db8443045622e403b404d808604342bc857f002601345f78079077a01f4044805325b22b7c4c34053802615fc0868043009a01e403e8053011101f65f783210e4604e446185150b36044c45184cb088501e600f80890172014e1de83c9021a014c00c822d06b60032029c053045a04342bc857f1bce02d463b83ff00ee0c9c19280790ca20844806818700fa09142658c67103e073a03ec09104b623f493a83d080f30c9418a810d0af2004ca9293c9032e06640a484931f5901de021857900f21944540821080a7004c116810d17de013402180dd00a60a2403b80b518ee0ffc16c871900fa0abc128832d04b2073c1ed8fea80fb010c144857900f354949e4860080ef0064002802f0609014e0598053000a13ba021c077062a0c7419280890026043403b8043064e0ef403c802f1b2901e600c8d2b1bcd01de01683c9021a08d203ac0ad011101ae8178250802b005418e807c802b0054547807d04ca0e9c90b80730022022404882e9034e0b8400683470fbe1f8c3ed87dd0f3a1d6c3e6887300ea0314066807723ba01e482182b1062a31dc03590ef010a076434b899324fe081c66a90fb0d7501d61d39217002a2a3c048807305c2003417c829900fa069c00882e90112087413281e50eee3bd473781d909360b840d383470fbe1dac57c817d00ea069c17087771a46097c0ca854724021e5c0f7401580fa09941d3921703ca005477a8e6f0106022410e8e9681070e9c90b808306960032041c07d05ca0c74048407d874e485c0189119001901ee03b8155031609548ca4073874e008202cc3071cae09e4738402b83c600aa01cc03900f602448eb88550fca1c5c2dc93ed057e0d1201cc059007203f4039801309520b3201cc07b05f613f401c407b80e612a4048948900b201ec1ba80fb059901ee02c857f0182193c26f83bd0032109411b81ab14aa0a7c0e740738122227c15f93ed0e7901660488059078e227c254807300b20f1c17c80092956137c2548cb500e702244d582a104550166044809127da505415f889f09520a84192898d05f6073c4d5805880db0cac354842309be0244486927480d30274240406584da3a9202fc089000203fc29182d102690166115808880af022410e919320cd014e2bf81cf06e2166a00ac65d0029013e281850d0aa6155c2ad82bd0545011678281ba80870a5c036802c806300b401882de807f1dcc01ec31d0059)) (q (ReplayFast.packedGroup 6 0x26ac2fa8aa70c56018a002c34b00b60d2c006800507960074007802300320e541fb80750479008e07d80f723d206c41128018801f000c0118005004a00741e5800d00323f0c1c9804b104a0afc1a187db0f9a003c25484c90982227c5df8bb306c2121c18b8b3a801f012c41282bf06861f8c3ad844501b231dc007804d2206086a011c01d104a0004013809103b20afc1a187df0f3a081a00ec00d000609944bb4005800a11040114005801a008c21d8ea91baa00141b9800304ca0cac117801d0111008e0118005801a000c132808905f60bc41138651054a0aac035815b000a19fc03240258002390a007c00120063ffc7a68f0f1fde3ea47e2400d86960004044821d001e00341d38027297a263c93e912f0f4e1fc46458e630876008e0448c77000609947e88018803b26ac115400f869600040448091001a000c13282bf12321f7c3de800f01da0a0413d861104820bec18794091daa00a4115400f8002022410e800d21de009ca5e8e83131e49f42c98af102a2390a006c00103b20afc1a5809112321f7c3ce8207004d001e84c8002800b238c00090ef1ce6390c7148e5f018e39b2001c02714c600b4030821d05220a3c141800300020eec73982471cde397c721818d1cc5000e0308001063a0afc04889190fbe1e7410e828f0506000c033827d040d000e15f83b7000243bc71482071ce2397c7218e5d1cca070402a80cf06b2090a000c0270002003c00182db0019000e0138001005a003c18e803b01210006000802d051e003c87782910006004c60181d70f12446c1a58089043a001463b806d24de0e9c033400580060014000802d05d60a3c009834b00460222002c001005a0a3c00180130522003c8778c0303ae1e2488d834b0112087400a926f00ad000e000802d06960224013821d051e003c8778291003a075c3c4911b00b207643c78881057e024448c87df0f3a000c0078035048e082c01591931d363a2c6908e4680030994001834b0112001400382b105e219ec341800102c601ac91582ab00f100060038005004e0ac433d826506960bc42b0808901220afc001800100220cb401281d90065009663b942b0212019a000c6830cf609941a582f101120ae403c85a5044e0004291896f038e03e2003c265000a0d2c044821d004e072c0e68003000e00945e9843f05e219fc33c803900d648ac1558073005d00e65e986790cfe18a402f4025800e0994002834b0122009c15f82b105e23f4476a94090ca220942a683430fc61de4076834b011208740018045055601ac196894d00a20c4409788fd02a5001e132800506960224001804708820ac4178843d01b63b54a048651000e25340db806b055608aa002c005002624a4029400580fa01fc0a5802700822f4c314834b04ca0bc4012800f0092022410e8091039a0afc01c80cb034e089c0f882ab068a06c40ad87e308f61d6c06b8005043602ec03480be80ff01045e986790cfe18a4132805f86960bc4315805e80fb0994020853906960bc45e986290cfe19e402f807d08764c9203ec34b04ca010429c82f117a618a433f867900be0224001802100ca01e663b801880cb10d429c834b044e000407f81f1055617f40858375125606c404580ea8073072c001800f297a263c0d9803880bf0d2c0448003065a017ca158063a3320b42029c34b011208740294059801e49f4a5e912f131d00be007927d005e52f447d898e80a7000c029829d06be238c72c826f014e3bfa022c00f24fa00bca5e80a7131d0106001800f025900d6001800f060e3bd472b8eab1a423bb2015c003001e39047138e2d1a4238e2012c003001e025a002c003001e0194729400380b200140018025002600d4337831326d100960018059005a00141a5802b063e060a001c0030c06001429c808906e2024402c8441005a00d421d8025004e0b54020402581c21e54072830b04563aa41964003808a0164002801301120bc415482a7054a000c02380dd087a02c43da8cc3020650242a74003808a016417882a5000a004c00780250006009a012c04500b20bc4152802d000a004c13c8025004d011602c802d000a004c01580470112011411480dd0162415408080db02ba136a02cc0050506010418e804381220b8401340238452154ca9286d700461262012c00f004900be0078fc6804b391472a4017814a010c0554005802e0a240129249004a0a9c1a58089002e00bc012801705620014012801705120d2c04482a518ee03744da86830bea170c02c81cf04b20cb4008801880b300941a58089054a31dc0334005804a005c15880170512009415f802d01da09041a5809112321f7c3de827f0c2202241528c77000a3f3a017c1b704a1009600b828901ba003c0128353062608b418f8c851a82186c28785070192009c4b381f91d09009600b8289012200943cc85550a1e141c017805900863d9202cc00f12da00fa017c02d001e0bd402c40258122005c144802d004a00bc02180c3001e0032017c0250112005c14480ab03ca35049d0802f05820c5c7c48227032e136a012c089002e0a2400780dd00f2038421c913700c601140f882d901fe252c012808680c7005c1448079087244dc30193a1190a0c2c21f84a3001e0c5c0708611005a3494044821d012245cc076824100c631840788b7d0e2a01f4113822909b6) (q (ReplayFast.packedGroup 4 0x7c0024009807a001e048802700060b8401b400380060d2c00340058042000600283c9000a0434000800d001600240028017062600a417b400d801208d4005c03d000300041e48004800300140098009074e041c021801d00020094007801880130d2c0028007804e024415f856112321f7c3ce8022800b003418f8007000a00bc01a4005800a00fc0028007006a0034027802d00363014008902b079619641ba80331ae9001e002800d000e002c0134007800a001c00480310069001e0028006806b00f4006403184ca00c2019c265030500be1328736805b099464d402b84ca0a4a014c2651a8100060008fd6804b000478540238002083200ec0011fc900660008fbe802308740fa400d801a000c0218008801b003400183270d623b840008003011213f410e8fe31fca3efc7858521181a0c0a006c00d000601da007d12f228a01c2006c02d00060174016800d052a000400186ec801b000404882e9064a0224001806f151e33bca55816104c60d243f18851000e03b4144800d229e003c03d84f90145003e000806f151e52ac8a7894b19de10dc1db94b5010100360008b0b043a22448808fe31fca3efc7f38fcb1fb217bc45a400780021bb2001c34b000a00840039327000600140104003800e000c1328011065a1c8404482f11fa2) (ReplayFast.packedGroup 0 0x600040048005002a00ac01b4005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34240 : (runProg 6 (evenMask 217) (s34240,get4 s34240 0) p34240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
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
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h38 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R (R Z7284 u82 82) u108 108),(R u1 Z3 1)⟩,⟨Z974,(R Z5069 u84 84),Z974,Z974⟩,⟨(R u104 Z2062 104),(R (R Z5963 u4 4) u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2946 113),(R Z6678 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3841,Z7596,(R u1 Z201 1)⟩,⟨(R Z1314 u30 30),(R Z5275 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2312,(R Z6088 u70 70),Z2312,Z2312⟩,⟨Z3112,(R (R Z6774 u4 4) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z506 u76 76),(R Z4251 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1465,(R (R Z5554 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6889 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4604 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,Z5764,Z1782,Z1782⟩,⟨Z2690,Z6482,Z2690,Z2690⟩,⟨Z3463,(R Z7113 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3706,Z7326,(R u65 Z24 65)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R Z5998 u4 4),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2994 106),Z6707,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7647 u108 108),(R u15 Z308 15)⟩,⟨Z1364,(R Z5308 u84 84),Z1364,Z1364⟩,⟨Z2343,Z6124,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6809 u4 4),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4410,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5607,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6274 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R Z6931 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4680,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,(R (R Z5792 u38 38) u102 102),Z1814,Z1814⟩,⟨(R Z2775 u22 22),Z6558,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3517,(R Z7170 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,Z7361,(R u1 Z45 1)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨(R u106 Z2182 106),(R (R Z6023 u4 4) u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3030 63),(R (R Z6730 u4 4) u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3998,Z7686,(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1395,Z5463,Z1395,Z1395⟩,⟨(R u106 Z2381 106),Z6159,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3210 94),(R Z6839 u4 4),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4490,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6320 u85 85),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R Z7035 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4730,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1854,(R (R Z5814 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3574,(R (R Z7192 u82 82) u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R Z7433 u85 85),(R u65 Z126 65)⟩,⟨Z1286,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1286,Z1286⟩,⟨(R Z2237 u108 108),(R Z6052 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3082,(R (R Z6752 u4 4) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4156 u38 38) u102 102),(R Z7843 u108 108),(R u65 Z446 65)⟩,⟨(R u12 Z1411 12),Z5510,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2476 u40 40),(R Z6196 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3244 63),(R Z6862 u4 4),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4539,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6432 u108 108),Z2647,Z2647⟩,⟨Z3417,(R Z7066 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z927,(R (R Z4871 u38 38) u102 102),Z927,Z927⟩,⟨(R Z1918 u102 102),Z5869,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2902 104),(R Z6624 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3617,(R Z7234 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,(R Z7289 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z993 u4 4) u24 24),(R (R Z5093 u38 38) u102 102),(R (R Z993 u4 4) u24 24),(R (R Z993 u4 4) u24 24)⟩,⟨(R u104 Z2073 104),(R (R Z5972 u4 4) u85 85),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2955 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z7622,(R u65 Z238 65)⟩,⟨(R u94 Z1320 94),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2321,(R Z6098 u70 70),Z2321,Z2321⟩,⟨(R Z3120 u108 108),(R Z6778 u4 4),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4356,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1479 94),(R (R Z5558 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2528 113),(R Z6236 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4612 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨(R Z2698 u84 84),Z6535,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3488,(R Z7132 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R Z7330 u118 118),(R u65 Z28 65)⟩,⟨(R u88 Z1162 88),Z5152,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),(R Z6007 u4 4),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3003 106),(R (R (R Z6714 u4 4) u70 70) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3877,Z7651,(R u15 Z320 15)⟩,⟨Z1371,(R Z5312 u84 84),Z1371,Z1371⟩,⟨Z2348,Z6135,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6815 u4 4),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z4426,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u94 Z1545 94),(R (R Z5621 u38 38) u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2546 49),(R Z6286 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R Z6972 u70 70),Z3316,Z3316⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4692,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1820,(R (R Z5802 u38 38) u102 102),Z1820,Z1820⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6563 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3525,(R Z7175 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3758,(R Z7391 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨Z1242,(R Z5211 u84 84),Z1242,Z1242⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6027 u4 4),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3042,(R Z6735 u4 4),Z3042,Z3042⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4016 u38 38) u102 102),(R Z7760 u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1399,(R (R Z5473 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u106 Z2393 106),Z6168,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u94 Z3222 94),(R (R Z6846 u4 4) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z669,Z4506,Z669,Z669⟩,⟨(R (R Z1630 u24 24) u30 30),Z5716,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2609 49),(R Z6335 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R Z7041 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1863 104),Z5824,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),(R Z6596 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,(R (R Z7201 u82 82) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7476 u85 85),(R u65 Z130 65)⟩,⟨Z1291,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1291,Z1291⟩,⟨Z2248,(R Z6063 u70 70),Z2248,Z2248⟩,⟨Z3087,(R (R Z6758 u4 4) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4175,(R Z7849 u118 118),(R u65 Z452 65)⟩,⟨Z1416,Z5532,Z1416,Z1416⟩,⟨(R u104 Z2494 104),(R Z6204 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3249 127),(R (R Z6874 u4 4) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4550,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5749,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3433,(R Z7078 u85 85),Z3433,Z3433⟩⟩,⟨⟨Z939,(R (R Z4875 u38 38) u102 102),Z939,Z939⟩,⟨Z1923,Z5882,Z1923,Z1923⟩,⟨Z2912,(R Z6655 u108 108),Z2912,Z2912⟩,⟨Z3632,(R Z7248 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z7294 u85 85),(R u1 Z12 1)⟩,⟨Z1038,Z5116,Z1038,Z1038⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5982 u4 4),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2965,Z6691,Z2965,Z2965⟩⟩,⟨⟨(R Z268 u22 22),Z3855,(R Z7626 u108 108),(R Z268 u22 22)⟩,⟨(R u94 Z1327 94),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2329,(R Z6104 u82 82),Z2329,Z2329⟩,⟨Z3124,(R (R Z6784 u4 4) u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4386 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u85 85),Z5576,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2532 113),Z6248,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4620 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z5783,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7338 u108 108),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5156,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2168 106),(R (R Z6011 u4 4) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),(R (R Z6721 u4 4) u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7665 u118 118),(R u79 Z343 79)⟩,⟨Z1382,Z5427,Z1382,Z1382⟩,⟨Z2364,Z6147,Z2364,Z2364⟩,⟨Z3177,(R Z6820 u4 4),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5654 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6292,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6979 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z4712,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1841 u4 4) u40 40),(R (R Z5806 u38 38) u102 102),(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z7182 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R Z7411 u85 85),(R u1 Z102 1)⟩,⟨Z1260,(R Z5218 u84 84),Z1260,Z1260⟩,⟨Z2192,(R Z6032 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3051 127),(R Z6740 u4 4),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4036,Z7767,(R u1 Z415 1)⟩,⟨Z1403,(R (R Z5479 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6175 u82 82) u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6852 u4 4),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4515,Z689,Z689⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5721 u38 38) u102 102),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2623 113),(R Z6348 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R (R Z7051 u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4829 u38 38) u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1892 u38 38),Z5835,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2870,Z6608,Z2870,Z2870⟩,⟨Z3593,(R Z7223 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3817,(R Z7573 u108 108),(R Z190 u84 84)⟩,⟨Z1298,(R Z5264 u84 84),Z1298,Z1298⟩,⟨(R u12 Z2252 12),(R Z6071 u70 70),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3095,(R (R (R Z6762 u4 4) u82 82) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u12 Z462 12),(R Z4211 u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5540,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z6878 u4 4),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4574,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5753 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2669,Z6455,Z2669,Z2669⟩,⟨Z3439,Z7097,Z3439,Z3439⟩⟩,⟨⟨Z960,Z4903,Z960,Z960⟩,⟨(R u104 Z2004 104),Z5942,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),Z6663,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3639,(R Z7253 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R Z7304 u85 85),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R (R Z5139 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,(R Z5992 u4 4),Z2096,Z2096⟩,⟨(R Z2986 u42 42),Z6700,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3863,(R Z7632 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1341,(R Z5302 u84 84),Z1341,Z1341⟩,⟨Z2339,(R Z6111 u85 85),Z2339,Z2339⟩,⟨(R u63 Z3136 63),(R (R (R Z6791 u4 4) u85 85) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4400,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5589 u38 38) u102 102),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6922 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4638,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z5787,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6551 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z7164 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z7356,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5161 u38 38) u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2172 106),(R Z6018 u4 4),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3019 63),(R (R (R Z6726 u4 4) u70 70) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z353,Z3886,(R (R Z7680 u108 108) u118 118),Z353⟩,⟨Z1390,(R (R Z5445 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u106 Z2375 106),(R Z6152 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,(R Z6825 u4 4),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5675 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6310 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R Z7024 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),Z4718,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1847,(R (R Z5810 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3563,(R (R Z7186 u82 82) u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7426 u85 85),(R u65 Z115 65)⟩,⟨Z1274,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1274,Z1274⟩,⟨Z2229,(R Z6038 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6747 u4 4),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R Z7815 u118 118),(R u65 Z434 65)⟩,⟨Z1407,Z5495,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6857 u4 4),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R (R Z4520 u38 38) u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5728,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7056,Z3395,Z3395⟩⟩,⟨⟨Z917,Z4864,Z917,Z917⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R (R Z2885 u24 24) u40 40),Z6616,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3613,(R Z7229 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z7577,Z194⟩,⟨Z1308,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1308,Z1308⟩,⟨(R u12 Z2262 12),(R (R Z6082 u70 70) u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3101,(R Z6767 u4 4),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5547,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),(R Z6222 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z6883 u4 4) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4592 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u102 102),(R (R Z5758 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2681,Z6472,Z2681,Z2681⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩,⟨⟨(R Z966 u84 84),(R Z5063 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5958 u4 4),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3647,(R (R Z7263 u82 82) u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z4 1)⟩,⟨Z979,(R Z5071 u84 84),Z979,Z979⟩,⟨(R u104 Z2063 104),(R (R Z5964 u4 4) u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),(R Z6680 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,Z7604,(R u1 Z206 1)⟩,⟨(R u94 Z1315 94),(R Z5276 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2313,(R Z6091 u70 70),Z2313,Z2313⟩,⟨Z3115,(R Z6775 u4 4),Z3115,Z3115⟩⟩,⟨⟨Z512,(R (R Z4334 u38 38) u102 102),Z512,Z512⟩,⟨(R Z1469 u30 30),(R (R Z5555 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6231 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6891 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4606 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z5766,Z1783,Z1783⟩,⟨(R Z2695 u84 84),(R Z6488 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3464,Z7115,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7327 u108 108),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R (R Z5148 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),(R Z5999 u4 4),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),(R Z6711 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7648,(R u15 Z309 15)⟩,⟨Z1366,(R Z5309 u84 84),Z1366,Z1366⟩,⟨Z2344,Z6130,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z6812 u4 4),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 (R Z586 u4 4) 12),Z4412,(R u12 (R Z586 u4 4) 12),(R u12 (R Z586 u4 4) 12)⟩,⟨(R u94 Z1542 94),Z5613,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2543 49),(R Z6276 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R (R Z6934 u70 70) u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4686,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,(R (R Z5793 u38 38) u102 102),Z1815,Z1815⟩,⟨(R (R Z2776 u22 22) u38 38),Z6559,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3521,Z7171,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,Z7367,(R u65 Z63 65)⟩,⟨Z1236,Z5181,Z1236,Z1236⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6024 u4 4) u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z6731 u4 4) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4006,(R Z7687 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1396,(R (R Z5464 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u106 Z2386 106),Z6160,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3213 94),(R Z6840 u4 4),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5713,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),(R Z6328 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3342,(R Z7037 u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4757,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1856 104),(R (R Z5815 u38 38) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,(R (R Z7194 u82 82) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7444 u85 85),(R u65 Z127 65)⟩,⟨Z1287,(R Z5245 u84 84),Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R Z6054 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3083,(R (R Z6754 u4 4) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R (R Z7846 u108 108) u118 118),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5512 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2477,(R Z6199 u82 82),Z2477,Z2477⟩,⟨(R u63 Z3245 63),(R (R Z6869 u4 4) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4542,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z6435,Z2654,Z2654⟩,⟨Z3418,Z7067,Z3418,Z3418⟩⟩,⟨⟨Z934,(R (R Z4872 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1919 u102 102),Z5870,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2903 88),Z6627,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3618,(R Z7235 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z7290 u82 82) u118 118),(R u1 Z9 1)⟩,⟨(R (R Z995 u4 4) u24 24),Z5102,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R u104 Z2074 104),(R Z5978 u4 4),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2956 113),(R Z6686 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3848,(R Z7623 u108 108),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1321 94),(R (R (R Z5281 u38 38) u84 84) u102 102),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2326,(R Z6099 u70 70),Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R (R Z6780 u4 4) u85 85),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4370,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),Z5562,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2529 113),Z6242,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4614 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,Z5778,Z1787,Z1787⟩,⟨(R Z2699 u84 84),Z6536,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3489,Z7134,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,Z7331,(R u65 Z29 65)⟩,⟨(R Z1181 u85 85),Z5153,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2116 106),(R Z6008 u4 4),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3005 106),(R (R Z6715 u4 4) u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R Z7655 u108 108),(R u79 Z335 79)⟩,⟨Z1375,Z5418,Z1375,Z1375⟩,⟨Z2351,Z6136,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z6816 u4 4) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 (R Z590 u4 4) 12),Z4430,(R u12 (R Z590 u4 4) 12),(R u12 (R Z590 u4 4) 12)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5622 u38 38) u102 102),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6288 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6973 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4694,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R (R Z5803 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2806,(R Z6564 u118 118),Z2806,Z2806⟩,⟨Z3536,(R Z7176 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7394,Z88⟩,⟨Z1247,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1247,Z1247⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6028 u4 4),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z6736 u4 4),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4020,(R Z7762 u108 108),Z406⟩,⟨(R u12 Z1400 12),(R (R Z5475 u38 38) u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2398 u102 102),(R Z6170 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3224 u118 118),(R Z6847 u4 4),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z671,Z4508,Z671,Z671⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5717 u38 38) u102 102),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2610 49),(R Z6336 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7043 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z878,(R (R Z4804 u38 38) u102 102),Z878,Z878⟩,⟨(R Z1868 u108 108),Z5826,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2855,Z6599,Z2855,Z2855⟩,⟨Z3585,(R Z7215 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R (R Z7480 u85 85) u108 108),Z139⟩,⟨Z1292,(R Z5258 u84 84),Z1292,Z1292⟩,⟨(R u12 Z2249 12),(R Z6064 u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3091,(R (R (R Z6759 u4 4) u82 82) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z455,Z4180,(R Z7852 u118 118),Z455⟩,⟨Z1424,(R (R Z5533 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u104 Z2495 104),(R Z6211 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3250 127),(R (R Z6875 u4 4) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4553 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5750,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2666,(R Z6444 u118 118),Z2666,Z2666⟩,⟨Z3434,(R Z7079 u85 85),Z3434,Z3434⟩⟩,⟨⟨Z940,Z4892,Z940,Z940⟩,⟨Z1977,Z5915,Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R Z6656 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3633,(R Z7249 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R Z7295 u85 85),(R u1 Z16 1)⟩,⟨(R Z1044 u22 22),(R (R Z5118 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5984 u4 4),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2966,Z6692,Z2966,Z2966⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3858,Z7627,(R (R Z270 u22 22) u38 38)⟩,⟨Z1330,(R Z5288 u84 84),Z1330,Z1330⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R (R Z6785 u4 4) u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4388 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5578,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4626,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,Z5784,Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z7149,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7340,(R u65 Z34 65)⟩,⟨(R u88 Z1216 88),(R (R Z5157 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2169 106),(R (R Z6012 u4 4) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3011 106),(R (R Z6722 u4 4) u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R Z7673 u108 108),(R u79 Z344 79)⟩,⟨Z1387,Z5430,Z1387,Z1387⟩,⟨(R (R Z2369 u38 38) u42 42),Z6148,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3182,(R Z6821 u4 4),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4456,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5660,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6301 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R (R Z6980 u70 70) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z787 79),Z4713,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1843 u4 4) u40 40),(R (R Z5807 u38 38) u102 102),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,(R (R Z7183 u82 82) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7420 u85 85),(R u1 Z103 1)⟩,⟨Z1261,(R Z5222 u84 84),Z1261,Z1261⟩,⟨Z2193,(R (R Z6034 u70 70) u82 82),Z2193,Z2193⟩,⟨(R u127 Z3056 127),(R (R Z6743 u4 4) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4042,(R Z7768 u118 118),(R u1 Z420 1)⟩,⟨(R u12 Z1404 12),(R (R Z5480 u38 38) u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6176 u82 82) u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6853 u4 4),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4517 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5722 u38 38) u102 102),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2624 113),Z6404,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z7052 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4850 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1893 u38 38),Z5855,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6611 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3594,(R (R Z7225 u82 82) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3823,Z7574,(R (R Z191 u76 76) u84 84)⟩,⟨Z1302,(R Z5265 u84 84),Z1302,Z1302⟩,⟨Z2259,(R Z6078 u70 70),Z2259,Z2259⟩,⟨Z3096,(R (R Z6763 u4 4) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4217 u38 38) u84 84) u102 102),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1442 u84 84),(R (R Z5542 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2511 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6880 u4 4),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4578,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1752 106),(R (R Z5755 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2670,Z6456,Z2670,Z2670⟩,⟨Z3452,(R Z7102 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z961,(R Z5059 u84 84),Z961,Z961⟩,⟨(R u104 Z2006 104),(R (R Z5954 u4 4) u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),Z6664,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3641,(R Z7254 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7306 u85 85),(R u65 Z21 65)⟩,⟨Z1049,Z5144,Z1049,Z1049⟩,⟨(R Z2104 u42 42),(R Z5994 u4 4),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6703 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z300,Z3864,Z7643,Z300⟩,⟨Z1343,(R Z5303 u84 84),Z1343,Z1343⟩,⟨Z2340,(R Z6112 u85 85),Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R (R Z6792 u4 4) u85 85),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u12 Z569 12),Z4401,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u94 Z1536 94),(R (R Z5599 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2538 113),Z6270,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z6928 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨Z1809,Z5788,Z1809,Z1809⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6552 u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3508,(R (R Z7165 u108 108) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7358,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5162 u38 38) u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2179 106),(R Z6019 u4 4),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3023 63),(R (R Z6727 u4 4) u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3923,(R Z7681 u108 108),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1392,Z5454,Z1392,Z1392⟩,⟨Z2377,Z6155,Z2377,Z2377⟩,⟨(R Z3199 u30 30),(R Z6826 u4 4),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5676 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6311 u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3325,(R (R Z7028 u70 70) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z810 u76 76),Z4720,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1848,(R (R Z5811 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u127 Z2837 127),(R Z6583 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3564,(R Z7187 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R (R Z7429 u85 85) u108 108),(R u65 Z116 65)⟩,⟨Z1282,(R Z5231 u84 84),Z1282,Z1282⟩,⟨Z2230,(R Z6039 u70 70),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R Z6748 u4 4) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,Z7837,(R u65 Z437 65)⟩,⟨(R u12 Z1408 12),Z5497,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z6858 u4 4) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4530,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6420,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7058,Z3397,Z3397⟩⟩,⟨⟨Z922,Z4866,Z922,Z922⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨(R u104 Z2891 104),Z6619,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3614,(R Z7230 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R Z7592 u108 108),(R u1 Z195 1)⟩,⟨(R Z1309 u30 30),(R Z5271 u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2263 u42 42),(R (R Z6083 u70 70) u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3106,(R Z6769 u4 4),Z3106,Z3106⟩⟩,⟨⟨(R u106 Z503 106),(R Z4240 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5550,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R Z6223 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4598 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5759 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2684,(R Z6473 u108 108),Z2684,Z2684⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2019,(R Z5959 u4 4),Z2019,Z2019⟩,⟨Z2935,(R Z6674 u108 108),Z2935,Z2935⟩,⟨Z3649,(R Z7269 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R (R Z7286 u82 82) u108 108),(R u1 Z5 1)⟩,⟨Z985,(R Z5072 u84 84),Z985,Z985⟩,⟨(R u104 Z2064 104),(R Z5966 u4 4),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,Z7609,(R u1 Z213 1)⟩,⟨Z1317,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1317,Z1317⟩,⟨Z2318,(R Z6092 u70 70),Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R Z6776 u4 4),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4336 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1470 u30 30),(R (R Z5556 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6232 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6900 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4608 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1784,Z5774,Z1784,Z1784⟩,⟨(R Z2696 u84 84),Z6491,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3465,(R Z7116 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7328,(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),Z5149,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6000 u4 4),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3001 106),(R Z6712 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,Z7649,(R u15 Z317 15)⟩,⟨Z1369,(R Z5310 u84 84),Z1369,Z1369⟩,⟨Z2345,Z6131,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R Z6813 u4 4) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z4418,(R u12 (R Z587 u4 4) 12),(R u12 (R Z587 u4 4) 12)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5619 u38 38) u102 102),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R Z6959 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4688,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1817,(R (R Z5794 u38 38) u102 102),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),Z6560,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3522,(R Z7172 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,Z7387,(R u65 Z65 65)⟩,⟨Z1239,Z5188,Z1239,Z1239⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6025 u4 4),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3035 63),(R Z6732 u4 4),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4010,(R Z7736 u108 108),(R u88 Z396 88)⟩,⟨(R u12 Z1397 12),Z5465,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u106 Z2387 106),(R Z6163 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3216 94),(R (R Z6843 u4 4) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5714,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),(R (R Z6330 u85 85) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3345,(R (R Z7038 u82 82) u85 85),Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4759 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1857 104),(R (R Z5816 u38 38) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2849 127),Z6592,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3577,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7445 u85 85),(R u65 Z128 65)⟩,⟨Z1288,(R Z5246 u84 84),Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R Z6056 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3085,(R (R Z6755 u4 4) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4166,(R Z7847 u108 108),(R u65 Z449 65)⟩,⟨(R u12 Z1413 12),Z5519,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2478 u40 40),(R Z6200 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6870 u4 4),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4543,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z6436,Z2660,Z2660⟩,⟨Z3420,(R Z7069 u85 85),Z3420,Z3420⟩⟩,⟨⟨Z936,(R (R Z4873 u38 38) u102 102),Z936,Z936⟩,⟨(R Z1920 u102 102),Z5872,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6628,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3619,(R (R Z7236 u82 82) u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3680,(R Z7291 u82 82),(R u1 Z10 1)⟩,⟨(R (R Z996 u4 4) u24 24),Z5105,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5980 u4 4),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6687 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z3849,(R Z7624 u108 108),Z249⟩,⟨Z1324,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1324,Z1324⟩,⟨Z2327,(R Z6100 u70 70),Z2327,Z2327⟩,⟨(R Z3122 u108 108),(R (R Z6781 u4 4) u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4378,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1483 94),Z5572,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4616 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z5779,Z1788,Z1788⟩,⟨Z2700,Z6539,Z2700,Z2700⟩,⟨Z3491,(R Z7135 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7333,(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5154,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,(R (R Z6009 u4 4) u108 108),Z2135,Z2135⟩,⟨(R u106 Z3007 106),(R (R Z6718 u4 4) u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,Z7657,(R u79 Z340 79)⟩,⟨Z1376,(R (R Z5422 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2352,Z6139,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6817 u4 4),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 (R Z591 u4 4) 12),(R (R Z4434 u38 38) u102 102),(R u12 (R Z591 u4 4) 12),(R u12 (R Z591 u4 4) 12)⟩,⟨(R u94 Z1549 94),(R (R Z5623 u38 38) u102 102),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2548 49),Z6290,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z6977 u70 70) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1826,(R (R Z5804 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u63 Z2808 63),Z6566,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3538,(R Z7178 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7395 u118 118),(R u1 Z100 1)⟩,⟨Z1248,(R Z5214 u84 84),Z1248,Z1248⟩,⟨Z2189,(R Z6030 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z6738 u4 4),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4026,Z7763,(R u1 Z411 1)⟩,⟨Z1401,(R (R Z5477 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2401,(R Z6172 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6848 u4 4),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,Z4510,Z676,Z676⟩,⟨(R u94 Z1644 94),(R (R Z5719 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2621 113),(R Z6340 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R (R Z7048 u82 82) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z879,(R (R Z4817 u38 38) u102 102),Z879,Z879⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨Z2859,Z6600,Z2859,Z2859⟩,⟨Z3589,(R Z7217 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3814,Z7568,(R (R Z188 u76 76) u84 84)⟩,⟨Z1296,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1296,Z1296⟩,⟨Z2250,(R Z6067 u70 70),Z2250,Z2250⟩,⟨Z3093,(R (R Z6760 u4 4) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z459,Z4182,Z459,Z459⟩,⟨Z1427,Z5536,Z1427,Z1427⟩,⟨(R Z2503 u108 108),(R Z6212 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),(R (R (R Z6876 u4 4) u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4554 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),Z5751,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z6448,Z2667,Z2667⟩,⟨Z3436,(R Z7081 u85 85),Z3436,Z3436⟩⟩,⟨⟨Z941,Z4899,Z941,Z941⟩,⟨(R Z2001 u40 40),(R Z5935 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6659,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3635,(R Z7251 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R Z7297 u85 85),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R (R Z5129 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5990 u4 4),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2972,(R Z6695 u118 118),Z2972,Z2972⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3860,Z7629,(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 Z1333 94),(R Z5299 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2331,Z6107,Z2331,Z2331⟩,⟨(R u63 Z3127 63),(R (R (R Z6788 u4 4) u85 85) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4390,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5583,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6919 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4634,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,Z5785,Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7341 u118 118),Z35⟩,⟨(R u88 Z1217 88),(R (R Z5159 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2170 106),(R Z6015 u4 4),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3013,(R (R Z6723 u4 4) u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R Z7678 u108 108),(R u79 Z346 79)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6150 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3188,(R Z6823 u4 4),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z630 15),Z4458,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5661,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6302 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3322,(R Z6981 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R (R Z5808 u38 38) u102 102),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u63 Z2824 63),Z6572,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3559,(R Z7184 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7422 u85 85),(R u1 Z104 1)⟩,⟨Z1262,(R Z5224 u84 84),Z1262,Z1262⟩,⟨Z2197,(R (R Z6035 u70 70) u82 82),Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R Z6745 u4 4),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R Z7809 u108 108),(R u1 Z424 1)⟩,⟨Z1405,Z5484,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3236 63),(R (R Z6854 u4 4) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4518 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u88 Z1649 88),(R (R Z5723 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R Z7053 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z888,(R (R Z4859 u38 38) u102 102),Z888,Z888⟩,⟨(R Z1894 u38 38),Z5857,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6612 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3595,(R Z7226 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3826,Z7575,(R (R Z192 u76 76) u84 84)⟩,⟨Z1303,(R Z5266 u84 84),Z1303,Z1303⟩,⟨(R u12 Z2260 12),(R Z6079 u70 70),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3097,(R (R Z6764 u4 4) u85 85),Z3097,Z3097⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1443 u76 76),Z5545,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2512 49),(R Z6219 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3255 127),(R (R Z6881 u4 4) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4582,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1753 106),(R (R Z5756 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2671,Z6460,Z2671,Z2671⟩,⟨Z3454,Z7104,Z3454,Z3454⟩⟩,⟨⟨(R Z964 u84 84),(R Z5060 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2007 104),(R (R Z5955 u4 4) u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2929 49),(R Z6667 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3642,(R (R Z7255 u82 82) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7320,(R u65 Z22 65)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R Z5995 u4 4),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6704 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,Z7644,(R u15 Z302 15)⟩,⟨Z1355,(R Z5306 u84 84),Z1355,Z1355⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z6806 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z577 12),Z4406,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5605,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2540 113),Z6271,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6929 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4676,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1812,(R (R Z5790 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2755,Z6555,Z2755,Z2755⟩,⟨Z3510,(R Z7166 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,Z7359,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5163 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2180 106),(R Z6020 u4 4),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3024 63),(R (R Z6728 u4 4) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3967,Z7684,(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5455 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2378,Z6156,Z2378,Z2378⟩,⟨(R Z3200 u30 30),(R (R Z6827 u4 4) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5705,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z6312 u85 85),Z2594,Z2594⟩,⟨Z3326,(R Z7031 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z811,Z4722,Z811,Z811⟩,⟨(R u104 Z1850 104),(R (R Z5812 u38 38) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2840 127),(R Z6584 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3566,(R (R Z7189 u82 82) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R Z7431 u85 85),(R u65 Z117 65)⟩,⟨Z1283,(R Z5234 u84 84),Z1283,Z1283⟩,⟨Z2235,(R Z6040 u70 70),Z2235,Z2235⟩,⟨Z3071,(R (R (R Z6749 u4 4) u82 82) u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4150,(R Z7840 u118 118),(R u65 Z440 65)⟩,⟨Z1409,Z5504,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6860 u4 4),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4534,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5731,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6428,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7062,Z3399,Z3399⟩⟩,⟨⟨Z923,(R (R Z4868 u38 38) u102 102),Z923,Z923⟩,⟨Z1912,Z5861,Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z6620,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3615,(R Z7232 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3831,Z7594,(R u1 Z199 1)⟩,⟨(R Z1310 u30 30),(R Z5272 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2295,(R (R Z6084 u70 70) u108 108),Z2295,Z2295⟩,⟨Z3108,(R Z6770 u4 4),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z504 106),(R Z4242 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1447,(R (R Z5551 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2521 49),(R Z6224 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R Z6885 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4600 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R (R Z5760 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2685,(R Z6474 u108 108),Z2685,Z2685⟩,⟨Z3460,Z7109,Z3460,Z3460⟩⟩,⟨⟨Z969,(R Z5067 u84 84),Z969,Z969⟩,⟨Z2029,(R Z5960 u4 4),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z6675 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3651,(R (R Z7281 u82 82) u118 118),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R Z7287 u82 82),(R u1 Z7 1)⟩,⟨(R (R Z991 u4 4) u24 24),Z5091,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨(R u104 Z2065 104),(R Z5968 u4 4),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,Z7611,(R u65 Z233 65)⟩,⟨Z1318,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1318,Z1318⟩,⟨Z2319,(R (R Z6095 u70 70) u118 118),Z2319,Z2319⟩,⟨Z3119,(R (R Z6777 u4 4) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4340,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1471 u30 30),(R (R Z5557 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R Z6234 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4610 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,Z5775,Z1785,Z1785⟩,⟨(R Z2697 u84 84),Z6492,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3467,Z7117,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z7329,(R u65 Z27 65)⟩,⟨(R u88 Z1161 88),Z5151,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R Z6006 u4 4),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3002,(R (R Z6713 u4 4) u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),Z3876,(R Z7650 u118 118),(R u15 Z318 15)⟩,⟨Z1370,(R Z5311 u84 84),Z1370,Z1370⟩,⟨Z2347,Z6132,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6814 u4 4),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z588 12),Z4422,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5620 u38 38) u102 102),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2545 49),Z6282,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z6970 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4690,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1818,(R (R Z5795 u38 38) u102 102),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6562 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R (R Z7173 u82 82) u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7389 u108 108),(R u65 Z70 65)⟩,⟨Z1241,Z5190,Z1241,Z1241⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6026 u4 4),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6733 u4 4) u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4014 u38 38) u102 102),Z7745,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1398,Z5469,Z1398,Z1398⟩,⟨Z2390,(R Z6164 u118 118),Z2390,Z2390⟩,⟨(R u94 Z3219 94),(R Z6845 u4 4),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1629 u30 30),Z5715,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2607 49),(R (R Z6332 u85 85) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3347,(R Z7040 u82 82),Z3347,Z3347⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4766,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1860,Z5823,Z1860,Z1860⟩,⟨(R u127 Z2850 127),(R Z6595 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3578,(R (R Z7199 u82 82) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7450 u85 85),(R u65 Z129 65)⟩,⟨Z1290,(R Z5247 u84 84),Z1290,Z1290⟩,⟨Z2241,(R Z6062 u70 70),Z2241,Z2241⟩,⟨Z3086,(R (R Z6756 u4 4) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R (R Z7848 u108 108) u118 118),(R u65 Z450 65)⟩,⟨(R u12 Z1414 12),Z5520,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2479 u40 40),(R Z6203 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6871 u4 4),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4546,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨Z2664,Z6438,Z2664,Z2664⟩,⟨Z3432,(R Z7070 u85 85),Z3432,Z3432⟩⟩,⟨⟨Z937,(R (R Z4874 u38 38) u102 102),Z937,Z937⟩,⟨(R Z1922 u102 102),(R Z5874 u4 4),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6654 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3620,(R Z7237 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3683,(R (R Z7292 u82 82) u118 118),(R u1 Z11 1)⟩,⟨Z1037,(R (R Z5106 u38 38) u102 102),Z1037,Z1037⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5981 u4 4),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2961,(R Z6688 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z258,Z3854,(R (R Z7625 u108 108) u118 118),Z258⟩,⟨(R u94 Z1326 94),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2328,(R Z6103 u82 82),Z2328,Z2328⟩,⟨(R Z3123 u108 108),(R (R Z6783 u4 4) u85 85),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4382,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z5573,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4618 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6540,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,Z7136,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,Z7334,(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5155,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2167 106),(R (R Z6010 u4 4) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),(R (R Z6719 u4 4) u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R Z7662 u108 108),(R u79 Z341 79)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨Z2358,Z6140,Z2358,Z2358⟩,⟨Z3175,(R Z6819 u4 4),Z3175,Z3175⟩⟩,⟨⟨Z618,(R (R Z4436 u38 38) u102 102),Z618,Z618⟩,⟨Z1553,Z5643,Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6291,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z6978 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1832,(R (R Z5805 u38 38) u102 102),Z1832,Z1832⟩,⟨(R u63 Z2811 63),Z6567,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,(R Z7179 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7397 u118 118),(R u1 Z101 1)⟩,⟨Z1259,(R Z5216 u84 84),Z1259,Z1259⟩,⟨Z2191,(R Z6031 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R Z6739 u4 4),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4034,(R Z7766 u118 118),(R u1 Z414 1)⟩,⟨(R u12 Z1402 12),(R (R Z5478 u38 38) u102 102),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6174 u82 82) u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6851 u4 4) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,Z4514,Z682,Z682⟩,⟨(R u94 Z1645 94),(R (R Z5720 u38 38) u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2622 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z7050 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z885 u22 22),Z4821,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨Z2860,Z6607,Z2860,Z2860⟩,⟨Z3591,(R (R Z7222 u82 82) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3816,Z7570,(R Z189 u76 76)⟩,⟨Z1297,(R Z5262 u84 84),Z1297,Z1297⟩,⟨(R u12 Z2251 12),(R Z6068 u70 70),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3094,(R (R Z6761 u4 4) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u12 Z460 12),Z4186,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1433,Z5538,Z1433,Z1433⟩,⟨(R u49 Z2509 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R (R Z6877 u4 4) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4556 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),Z5752,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6454,Z2668,Z2668⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩,⟨⟨Z943,Z4901,Z943,Z943⟩,⟨(R Z2002 u40 40),Z5938,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3637,(R (R Z7252 u82 82) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7303 u85 85),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),Z5138,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z5991 u4 4),Z2083,Z2083⟩,⟨Z2978,(R Z6696 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3861,Z7631,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1338 u82 82),(R Z5301 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2338,Z6108,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R (R Z6790 u4 4) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4398,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5587,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2536 113),Z6256,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R Z6920 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4636,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,Z5786,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6550 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R Z7163 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7342,(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),(R (R Z5160 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2171 106),(R Z6016 u4 4),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3018,(R (R Z6725 u4 4) u70 70),Z3018,Z3018⟩⟩,⟨⟨Z349,Z3885,(R Z7679 u108 108),Z349⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6151 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3191,(R (R Z6824 u4 4) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z632 15),Z4462,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6304 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,(R Z6998 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1845 104),(R (R Z5809 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R Z7185 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3765,(R Z7424 u85 85),(R Z113 u4 4)⟩,⟨Z1273,(R Z5225 u84 84),Z1273,Z1273⟩,⟨Z2214,(R (R Z6036 u70 70) u82 82),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R (R Z6746 u4 4) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4123 u84 84),Z7812,(R u1 Z426 1)⟩,⟨(R u12 Z1406 12),Z5486,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6185 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6855 u4 4),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4519 u38 38) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5724 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z7055,Z3394,Z3394⟩⟩,⟨⟨(R Z889 u22 22),Z4862,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1896 u38 38),Z5858,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6615,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3596,(R Z7228 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3828,(R Z7576 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1304,(R Z5267 u84 84),Z1304,Z1304⟩,⟨(R u12 Z2261 12),(R Z6080 u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3099,(R Z6766 u4 4),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5546,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),(R Z6220 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z6882 u4 4),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4590 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1758 106),(R (R Z5757 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2678,Z6464,Z2678,Z2678⟩,⟨Z3455,(R Z7105 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R Z965 u84 84),(R Z5062 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2009 104),(R Z5957 u4 4),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),(R Z6668 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3644,(R Z7256 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,Z7322,(R u65 Z23 65)⟩,⟨Z1141,Z5146,Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R Z5996 u4 4),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2992,Z6706,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z305 15),Z3868,Z7646,(R u15 Z305 15)⟩,⟨Z1356,(R Z5307 u84 84),Z1356,Z1356⟩,⟨Z2342,Z6123,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R Z6808 u4 4),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z578 12),Z4408,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5606,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,(R (R Z5791 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2764,Z6556,Z2764,Z2764⟩,⟨Z3514,Z7167,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R Z7360 u118 118),(R u1 Z44 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5164 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2181 106),(R (R Z6022 u4 4) u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z6729 u4 4) u70 70) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3994,(R Z7685 u118 118),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1394,Z5461,Z1394,Z1394⟩,⟨(R u106 Z2380 106),Z6158,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3201 u30 30),(R Z6828 u4 4),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4478 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5708 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6316 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R (R Z7034 u70 70) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4728,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1851 104),(R (R Z5813 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3572,(R (R Z7190 u82 82) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R (R Z7432 u85 85) u118 118),(R u65 Z118 65)⟩,⟨Z1285,(R Z5236 u84 84),Z1285,Z1285⟩,⟨(R Z2236 u108 108),(R Z6051 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3074,(R (R Z6751 u4 4) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4154 u38 38) u102 102),Z7841,(R u65 Z441 65)⟩,⟨(R u12 Z1410 12),Z5509,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2454,(R Z6195 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R (R Z6861 u4 4) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,Z4538,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z6430 u108 108),Z2645,Z2645⟩,⟨Z3412,Z7065,Z3412,Z3412⟩⟩,⟨⟨Z924,(R (R Z4870 u38 38) u102 102),Z924,Z924⟩,⟨Z1913,Z5864,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6623 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3616,(R (R Z7233 u82 82) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R Z7595 u118 118),(R u1 Z200 1)⟩,⟨(R Z1311 u30 30),(R Z5273 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2300,(R Z6087 u70 70),Z2300,Z2300⟩,⟨Z3110,(R Z6773 u4 4),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z505 106),(R Z4244 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1464,(R (R Z5553 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2522 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3262 127),(R Z6888 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4602 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1771,Z5762,Z1771,Z1771⟩,⟨Z2687,(R Z6476 u108 108),Z2687,Z2687⟩,⟨Z3462,Z7110,Z3462,Z3462⟩⟩,⟨⟨Z972,(R Z5068 u84 84),Z972,Z972⟩,⟨(R u104 Z2061 104),(R (R Z5962 u4 4) u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),(R Z6676 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3654,(R (R Z7283 u82 82) u108 108),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34240 ok34240)
