import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s19016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793387331960856) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 1044942872669577284) (lf 2751766537) (lf 2751766537)) (node (lf 121510733439179) (lf 990899676335603760) (lf 121510733439179) (lf 121510733439179)) (lf 3490079)) (node (node (lf 9731907719) (lf 819747497601056808) (lf 9731907719) (lf 9731907719)) (node (lf 417813) (lf 6125057697579801018376) (lf 417813) (lf 417813)) (lf 7315693605) (lf 3514795)) (node (node (lf 14161207443) (lf 1080977167783559246) (lf 14161207443) (lf 14161207443)) (node (lf 17248559265) (lf 936825693676109836) (lf 17248559265) (lf 17248559265)) (lf 1974385) (lf 864783498371137576)) (node (node (lf 1269903) (lf 1004411578487455764) (lf 1269903) (lf 1269903)) (node (lf 7315628101) (lf 9002947938064399990804) (lf 7315628101) (lf 7315628101)) (lf 16980599029) (lf 6862945479326081286160))) (node (node (node (lf 1335435) (lf 1135020364117164056) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1099000917913403462) (lf 1400875) (lf 1400875)) (node (lf 8389402717) (lf 1098999263142838320) (lf 8389402717) (lf 8389402717)) (lf 3359023)) (node (node (lf 7453250302387237781643) (lf 9298140890235679752232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 990866690986606600) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16577798375) (lf 3252619)) (node (node (lf 12282159239) (lf 122606687084582) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 909804097791148044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7852679219) (lf 878307492936286266)) (node (node (lf 4362346513) (lf 891802892548751396) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092016033906830) (lf 1044925280483147812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105567) (lf 864770299735310352))) (node (node (node (lf 9463472261) (lf 7084333436405832597532) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 1004423677276291154) (lf 61026184060943) (lf 61026184060943)) (node (lf 12987084341976450695248) (lf 9002902928456405270596) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195205)) (node (node (lf 11745222791) (lf 9298023799943902789678) (lf 11745222791) (lf 11745222791)) (node (lf 8120705065) (lf 8560226073697495678984) (lf 8120705065) (lf 8120705065)) (lf 15638257833) (lf 878304191582781456)) (node (node (lf 12550627467) (lf 1004423672310235144) (lf 12550627467) (lf 12550627467)) (node (lf 1908933) (lf 7674584206371291693076) (lf 1908933) (lf 1908933)) (lf 2023543) (lf 113260637192270)) (node (node (lf 11342749829) (lf 1004418176765280294) (lf 11342749829) (lf 11342749829)) (node (lf 16174948497) (lf 909817291930681380) (lf 16174948497) (lf 16174948497)) (lf 8658067553) (lf 756690501989793816))) (node (node (node (lf 13355786375) (lf 85768350122012) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 5460866824533992112136) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990887) (lf 990900776921169990) (lf 1990887) (lf 1990887)) (lf 3227987)) (node (node (lf 114909770817677) (lf 864793391090106426) (lf 114909770817677) (lf 114909770817677)) (node (lf 2072763) (lf 666609717912698892) (lf 2072763) (lf 2072763)) (lf 8389533805) (lf 105564055535640)) (node (node (lf 14832345237) (lf 1004411577950584844) (lf 14832345237) (lf 14832345237)) (node (lf 5436432453) (lf 7453367392674450538516) (lf 5436432453) (lf 5436432453)) (lf 8255135803) (lf 783705503086870544)) (node (node (lf 8486322021408760414342) (lf 134148203995184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810629) (lf 7674728331454972461094) (lf 1810629) (lf 1810629)) (lf 3350935) (lf 1080956277062172696)))) (node (node (node (node (lf 155659) (lf 1080966172666970136) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1098986069003329604) (lf 7046832169) (lf 7046832169)) (node (lf 9224371956933029675210) (lf 936857579513495600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227941)) (node (node (lf 756683911430455428) (lf 837761897721184296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852154901) (lf 7674584199774221926408) (lf 7852154901) (lf 7852154901)) (lf 16443580645) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 119853210615894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1098955282677366796) (lf 614467) (lf 614467)) (lf 62129722695729) (lf 819750800632234030)) (node (node (lf 1826967) (lf 945837291984273428) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1098959680724369428) (lf 1695823) (lf 1695823)) (lf 16980549853) (lf 8855193839290336739344))) (node (node (node (lf 7158066364012550996100) (lf 131948912312344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1044957722653294666) (lf 11745452171) (lf 11745452171)) (node (lf 12839492374438441861148) (lf 7305793456577180106802) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277113)) (node (node (lf 9731940485) (lf 1080956277599633448) (lf 9731940485) (lf 9731940485)) (node (lf 450585) (lf 7231925392399170682888) (lf 450585) (lf 450585)) (lf 16577781927) (lf 3219847)) (node (node (lf 1677893641) (lf 666607518017028104) (lf 1677893641) (lf 1677893641)) (node (lf 14027382981) (lf 936825695555420172) (lf 14027382981) (lf 14027382981)) (lf 16443662515) (lf 927848738507571264)) (node (node (lf 12953329821) (lf 1004423674189283364) (lf 12953329821) (lf 12953329821)) (node (lf 5436465169) (lf 8117369123332002562084) (lf 5436465169) (lf 5436465169)) (lf 2056415) (lf 927820694518611984))) (node (node (node (lf 11074117765) (lf 9297942725255005323292) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 1098993765584724050) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450596896) (lf 909834884116725828) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162439)) (node (node (lf 1187857) (lf 95665565466670) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 990866692060708872) (lf 1531963) (lf 1531963)) (lf 16175145129) (lf 927848735286345744)) (node (node (lf 51129237020685) (lf 1098953083654496264) (lf 51129237020685) (lf 51129237020685)) (node (lf 1712265) (lf 9002758786880050085908) (lf 1712265) (lf 1712265)) (lf 7986798647) (lf 10939531350)) (node (node (lf 88859811120685952419553314) (lf 1099000915765919782) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12470512451469747699730) (lf 936838889694953508) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8657969249) (lf 864776894657298456))) (node (node (node (lf 13355901063) (lf 9298140883638609985564) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333678120) (lf 7453115184498247565320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1925315) (lf 8560280153176907939914) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 936836693155233932) (lf 1135009369001230394) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 2072733) (lf 7453223273088327909388) (lf 2072733) (lf 2072733)) (lf 7584210991) (lf 10939449368)) (node (node (lf 270351) (lf 990868890211549196) (lf 270351) (lf 270351)) (node (lf 6241738821) (lf 882786898073387028) (lf 6241738821) (lf 6241738821)) (lf 16846315739) (lf 927820693310210064)) (node (node (lf 2751782949) (lf 1004423675128807474) (lf 2751782949) (lf 2751782949)) (node (lf 1613973) (lf 8560226090190170095654) (lf 1613973) (lf 1613973)) (lf 3326217) (lf 837765192095219736)))) (node (node (node (node (lf 1204357) (lf 981890277923356696) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 945864779774967878) (lf 128104447402149) (lf 128104447402149)) (node (lf 9224371956382669815962) (lf 936859778536783920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559)) (node (node (lf 2885804043) (lf 8855301938875533361192) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 9002749773083725561864) (lf 7852040213) (lf 7852040213)) (lf 1099005867796758692) (lf 3178861)) (node (node (lf 10182728842672787832836) (lf 119854821277786) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663171) (lf 8117450174931155845132) (lf 1663171) (lf 1663171)) (lf 111225898279995991998988336) (lf 878304194132918326)) (node (node (lf 1318945) (lf 81371108990996) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 7674593222366639472676) (lf 114912858300615) (lf 114912858300615)) (lf 1007735) (lf 783705506442493968))) (node (node (node (lf 2483101701) (lf 1135039055815114776) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 945870277333106768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138553297944732) (lf 9002902918560800620594) (lf 138553297944732) (lf 138553297944732)) (lf 3506491)) (node (node (lf 5301739535) (lf 7084387489496965791790) (lf 5301739535) (lf 5301739535)) (node (lf 8120623129) (lf 7674728314962298044424) (lf 8120623129) (lf 8120623129)) (lf 66527500754985) (lf 3506557)) (node (node (lf 6107144219) (lf 882780300131205128) (lf 6107144219) (lf 6107144219)) (node (lf 1712327) (lf 990868891083964428) (lf 1712327) (lf 1712327)) (lf 16309182643) (lf 105564055797824)) (node (node (lf 319523) (lf 1099000915631702052) (lf 319523) (lf 319523)) (node (lf 7584096337) (lf 7674728330355460833316) (lf 7584096337) (lf 7584096337)) (lf 2023615) (lf 1080943082923016208))) (node (node (node (lf 13221798021) (lf 837755300651417628) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 122610311331932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 843843) (lf 936856481880997956) (lf 843843) (lf 843843)) (lf 3342663)) (node (node (lf 44533509398537) (lf 1135002771931463726) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 1098953083654602760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315742763) (lf 89619862323216)) (node (node (lf 10478164980977407000588) (lf 1004392886252634124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 936830091722620948) (lf 1663051) (lf 1663051)) (lf 66528440393833) (lf 10939727968)) (node (node (lf 96218610196615) (lf 1099000916034355242) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970752647314) (lf 1044925280752042020) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249050817) (lf 1080949679992307736))) (node (node (node (lf 22541666164743) (lf 1080949680529866780) (lf 22541666164743) (lf 22541666164743)) (node (lf 102816619585683) (lf 630578721870413832) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929278100447367282850) (lf 1098989367538319434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178845)) (node (node (lf 3422724115) (lf 9298086860234290741312) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 747674507178983436) (lf 516151) (lf 516151)) (lf 16175194319) (lf 131952334995480)) (node (node (lf 778267) (lf 76973062479884) (lf 778267) (lf 778267)) (node (lf 6241738765) (lf 9002902902068126203924) (lf 6241738765) (lf 6241738765)) (lf 16846119099) (lf 1134986279256260624)) (node (node (lf 26940786663433) (lf 909834883244310596) (lf 26940786663433) (lf 26940786663433)) (node (lf 16443482261) (lf 8560172049193664806954) (lf 16443482261) (lf 16443482261)) (lf 3326229) (lf 95665565057048)))) (node (node (node (node (lf 1204359) (lf 1135012667535654936) (lf 1204359) (lf 1204359)) (node (lf 127554691580068) (lf 1044943972181205062) (lf 127554691580068) (lf 127554691580068)) (node (lf 53332555816989) (lf 114356457701424) (lf 53332555816989) (lf 53332555816989)) (lf 3162411)) (node (node (lf 13624270987) (lf 8855364989270316662824) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 8560036922513145774088) (lf 135801968418983) (lf 135801968418983)) (lf 7047274567) (lf 3482023)) (node (node (lf 1237015) (lf 131949449314400) (lf 1237015) (lf 1237015)) (node (lf 1876165) (lf 7674737324360576057356) (lf 1876165) (lf 1876165)) (lf 140753663541456) (lf 100066497658934)) (node (node (lf 6509830173) (lf 1004393987374891044) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125297862) (lf 801730896981262372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 115457138689183988937637950) (lf 819734305072136208))) (node (node (node (lf 4630618117) (lf 756690505747988508) (lf 4630618117) (lf 4630618117)) (node (lf 1351821) (lf 1044957723055947856) (lf 1351821) (lf 1351821)) (node (lf 778327) (lf 1098976173398786098) (lf 778327) (lf 778327)) (lf 3506497)) (node (node (lf 11745239183) (lf 9297996778346138517550) (lf 11745239183) (lf 11745239183)) (node (lf 335897) (lf 9002893888271801679880) (lf 335897) (lf 335897)) (lf 13282196226605860044840) (lf 3408255)) (node (node (lf 10537361547) (lf 936823495659749384) (lf 10537361547) (lf 10537361547)) (node (lf 15637995657) (lf 1098955282677858316) (lf 15637995657) (lf 15637995657)) (lf 13724936103172250681444) (lf 105564055994432)) (node (node (lf 1400995) (lf 1004410480183771174) (lf 1400995) (lf 1400995)) (node (lf 12396716473473078771728) (lf 9002893903664964468772) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9445859000902036996286) (lf 1134986279256850448))) (node (node (node (lf 2617319431) (lf 864776898415689756) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 127558314983528) (lf 35737416622097) (lf 35737416622097)) (node (lf 1925349) (lf 1044942872938086468) (lf 1925349) (lf 1925349)) (lf 3490127)) (node (node (lf 79724190736521) (lf 100063611977782) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845856939) (lf 7305577262904345001996) (lf 16845856939) (lf 16845856939)) (lf 16846250187) (lf 95668450738200)) (node (node (lf 10805813397) (lf 1004400582834143244) (lf 10805813397) (lf 10805813397)) (node (lf 981897982089117834) (lf 7674647256766074994708) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056315) (lf 131954482544752)) (node (node (lf 127005875364007) (lf 122609505796144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728661) (lf 936839987327270950) (lf 1728661) (lf 1728661)) (lf 3187075) (lf 819747494782369816))) (node (node (node (lf 9740061028098481635332) (lf 8855220874082240544808) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376620322978) (lf 7231790284410349322248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7047258181) (lf 1044949470007853136) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 10403094675) (lf 105561170116672) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 747674511205515276) (lf 1564855) (lf 1564855)) (lf 16040911055) (lf 138551552344088)) (node (node (lf 1319055) (lf 1004392886789505044) (lf 1319055) (lf 1319055)) (node (lf 5436383245) (lf 909808495837659156) (lf 5436383245) (lf 5436383245)) (lf 114852675792889672658419804) (lf 702640713149677584)) (node (node (lf 57727112241161) (lf 945863680263340100) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 97863783039024) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 100062001020952))))) (node (node (node (node (node (lf 90117) (lf 927843783054671896) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 1044957722250641476) (lf 7046766629) (lf 7046766629)) (node (lf 138003542139083) (lf 1044942872669356080) (lf 138003542139083) (lf 138003542139083)) (lf 3522847)) (node (node (lf 11342520455) (lf 8855256902879259574312) (lf 11342520455) (lf 11342520455)) (node (lf 958515) (lf 738665108900970504) (lf 958515) (lf 958515)) (lf 7852564549) (lf 3539297)) (node (node (lf 12013756563) (lf 113257751511118) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922720) (lf 990868890009862156) (lf 140750441922720) (lf 140750441922720)) (lf 62129856913457) (lf 1080956280485314600)) (node (node (lf 1564827) (lf 1004413777510744084) (lf 1564827) (lf 1564827)) (node (lf 6241689613) (lf 990873289130475540) (lf 6241689613) (lf 6241689613)) (lf 16980599005) (lf 7084306408210998558736))) (node (node (node (lf 1597579) (lf 6443155480) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 1004417079669555274) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321693) (lf 127550597431344) (lf 6510321693) (lf 6510321693)) (lf 3506479)) (node (node (lf 1155085) (lf 1080956277062631464) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 1044909887320358920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257863) (lf 3424633)) (node (node (lf 100065692762246) (lf 122608834625599) (lf 100065692762246) (lf 100065692762246)) (node (lf 12027736550504384708614) (lf 9002920912068589207564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7718199347) (lf 102265520914490)) (node (node (lf 6509830161) (lf 1004411579561197604) (lf 6509830161) (lf 6509830161)) (node (lf 1712209) (lf 90167201628196) (lf 1712209) (lf 1712209)) (lf 2105535) (lf 8855301925681393827856))) (node (node (node (lf 10000343173) (lf 783712103512260636) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122137102) (lf 1044950569250971730) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12986944728738600452128) (lf 7674755369545411149892) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260741)) (node (node (lf 13892706439) (lf 927837187193028654) (lf 13892706439) (lf 13892706439)) (node (lf 8120705049) (lf 936823496532164616) (lf 8120705049) (lf 8120705049)) (lf 16175145189) (lf 864780748316999696)) (node (node (lf 14698111115) (lf 1044909887320743944) (lf 14698111115) (lf 14698111115)) (node (lf 1613961) (lf 8560027921910960783380) (lf 1613961) (lf 1613961)) (lf 8121147479) (lf 113262784675918)) (node (node (lf 15369314469) (lf 1004423674323501094) (lf 15369314469) (lf 15369314469)) (node (lf 131955422773392) (lf 7748569349845961801764) (lf 131955422773392) (lf 131955422773392)) (lf 8658067521) (lf 783712100156669976))) (node (node (node (lf 11208351879) (lf 85769960734748) (lf 11208351879) (lf 11208351879)) (node (lf 62125695639569) (lf 6124949611188743929864) (lf 62125695639569) (lf 62125695639569)) (node (lf 1892547) (lf 8117504252211544850506) (lf 1892547) (lf 1892547)) (lf 3277139)) (node (node (lf 720655664502898824) (lf 981886981401952314) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581213) (lf 9002677717688710758412) (lf 1581213) (lf 1581213)) (lf 13429788193594314408036) (lf 105557613084696)) (node (node (lf 14832345229) (lf 936825694683004940) (lf 14832345229) (lf 14832345229)) (node (lf 6241787979) (lf 7674728321559367811092) (lf 6241787979) (lf 6241787979)) (lf 16980599027) (lf 819734300642705424)) (node (node (lf 8486322024707295297670) (lf 134155384815664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2007261) (lf 8117450189224807006246) (lf 2007261) (lf 2007261)) (lf 3211529) (lf 92367030124568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102262634922008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1004413780866187334) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191345281055680184474) (lf 990900775847247920) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861)) (node (node (lf 1138699) (lf 9297996775047603634216) (lf 1138699) (lf 1138699)) (node (lf 303125) (lf 8117306057544056471560) (lf 303125) (lf 303125)) (lf 15638241445) (lf 3211625)) (node (node (lf 1220629) (lf 131948912312406) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 9002812825677532119052) (lf 680003) (lf 680003)) (lf 62129722499121) (lf 864786796906020910)) (node (node (lf 1564815) (lf 1004418175557320724) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 747687701318516772) (lf 44535523139655) (lf 44535523139655)) (lf 1153060609606975708) (lf 756683910288834576))) (node (node (node (lf 1089541) (lf 8053850136) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 111057922941002) (lf 15772016811) (lf 15772016811)) (node (lf 16980353243) (lf 7674728338052042227762) (lf 16980353243) (lf 16980353243)) (lf 3326265)) (node (node (lf 10537279629) (lf 9298239969427482083368) (lf 10537279629) (lf 10537279629)) (node (lf 991287) (lf 7674647250169005228040) (lf 991287) (lf 991287)) (lf 15503777959) (lf 3375485)) (node (node (lf 10330320810210796666888) (lf 1004384089891045384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630405) (lf 9002947933666353479692) (lf 1630405) (lf 1630405)) (lf 16577880275) (lf 105564055715904)) (node (node (lf 12953329809) (lf 90167202013220) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 8560090981101837107236) (lf 62128917192783) (lf 62128917192783)) (lf 2056383) (lf 8855364976076177129488))) (node (node (node (lf 13221601413) (lf 8855256896282189807644) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 1044956066809110620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 843877) (lf 9002920942854914785348) (lf 843877) (lf 843877)) (lf 3211591)) (node (node (lf 26939175837705) (lf 1135002771931267118) (lf 26939175837705) (lf 26939175837705)) (node (lf 11584834533905444192282) (lf 9003001974662858768392) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1080992019110461608) (lf 89619862126608)) (node (node (lf 85837127537679366701088780) (lf 1099000913752653832) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638077577) (lf 9002776801278559600660) (lf 15638077577) (lf 15638077577)) (lf 16577880247) (lf 13087014998)) (node (node (lf 88859811084653856798556166) (lf 1004411579963850794) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668770955282) (lf 9002947946860493013028) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8657969217) (lf 927827290380009496))) (node (node (node (lf 13356032135) (lf 1080949679992864796) (lf 13356032135) (lf 13356032135)) (node (lf 11216124826914795094032) (lf 7674476113383164837896) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1925283) (lf 990902975944425546) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 936836693155233928) (lf 927847082797678656) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138551351525532) (lf 7674584201973245181964) (lf 138551351525532) (lf 138551351525532)) (lf 7449731119) (lf 13086933016)) (node (node (lf 778273) (lf 1004423672578670604) (lf 778273) (lf 778273)) (node (lf 7315480645) (lf 9002893894868871446548) (lf 7315480645) (lf 7315480645)) (lf 16846315707) (lf 79171279847440)) (node (node (lf 22542605918217) (lf 122607492759602) (lf 22542605918217) (lf 22542605918217)) (node (lf 2007189) (lf 936839989206581286) (lf 2007189) (lf 2007189)) (lf 3457297) (lf 864786790262095896)))) (node (node (node (node (lf 1335429) (lf 105559559241752) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 1004418178912763974) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810525) (lf 111057922768944) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 5033517067) (lf 864783495485456424) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 747672308155727880) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3195245)) (node (node (lf 10537312403) (lf 1135026961187078234) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 8560172032700990390284) (lf 1728707) (lf 1728707)) (lf 111225898279995991730552880) (lf 864791194952532022)) (node (node (lf 2214830105) (lf 122605479493652) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967755) (lf 8117315080136474017828) (lf 131405666967755) (lf 131405666967755)) (lf 1007727) (lf 8855220860888101011472))) (node (node (node (lf 4630585349) (lf 138546787581976) (lf 4630585349) (lf 4630585349)) (node (lf 1400997) (lf 990906273606893648) (lf 1400997) (lf 1400997)) (node (lf 1826911) (lf 8117504239017405317170) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 5301985295) (lf 837765194645454894) (lf 5301985295) (lf 5301985295)) (node (lf 532521) (lf 8117450172732132589576) (lf 532521) (lf 532521)) (lf 108807751488355205487820840) (lf 3539325)) (node (node (lf 6107127819) (lf 1004410478170505224) (lf 6107127819) (lf 6107127819)) (node (lf 14027382921) (lf 9003001976861882023948) (lf 14027382921) (lf 14027382921)) (lf 9224480056519836713138) (lf 107215269396544)) (node (node (lf 352291) (lf 1004396186532397094) (lf 352291) (lf 352291)) (node (lf 6510223377) (lf 8117450188125295378468) (lf 6510223377) (lf 6510223377)) (lf 1958111) (lf 8855419019271705673744))) (node (node (node (lf 1105927) (lf 8043645193033766928412) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 1098999263142862940) (lf 35737416622121) (lf 35737416622121)) (node (lf 843811) (lf 9002947964452679057476) (lf 843811) (lf 843811)) (lf 3359055)) (node (node (lf 82209907356971112272592904) (lf 837769594302578742) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550824107) (lf 666609713886167052) (lf 12550824107) (lf 12550824107)) (lf 7181262891) (lf 107212048367632)) (node (node (lf 10478164982626875768844) (lf 1004393985764278284) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6107553867) (lf 1044916484390125588) (lf 6107553867) (lf 6107553867)) (lf 70926621122665) (lf 13087211616)) (node (node (lf 127005338443943) (lf 107758515421232) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810643) (lf 9003056033251550101540) (lf 1810643) (lf 1810643)) (lf 17248952513) (lf 85769960259608))) (node (node (node (lf 22541666230281) (lf 1134992876326813724) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 9002641686692668473352) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876069) (lf 8560280156475442823248) (lf 1876069) (lf 1876069)) (lf 3244381)) (node (node (lf 5570207763) (lf 105559559422016) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 7231871351402665394188) (lf 516143) (lf 516143)) (lf 16175194287) (lf 10939727896)) (node (node (lf 86441664369572614215221262) (lf 122604942622732) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 7674755343157132083220) (lf 7315480589) (lf 7315480589)) (lf 9298289549712696230074) (lf 6198808649475800924176)) (node (node (lf 57727649128487) (lf 1004413780731969604) (lf 57727649128487) (lf 57727649128487)) (node (lf 1098999269451923604) (lf 9002893906963499352106) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3424537) (lf 1135002771930857496)))) (node (node (node (node (lf 1335431) (lf 113256140750872) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 108858899685446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8389369947) (lf 1098992666072973360) (lf 8389369947) (lf 8389369947)) (lf 3195179)) (node (node (lf 11476885643) (lf 92365419888680) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 747672312182259720) (lf 855784546461073558) (lf 855784546461073558)) (lf 7047274535) (lf 3506545)) (node (node (lf 5838675991) (lf 1135039055815114848) (lf 5838675991) (lf 5838675991)) (node (lf 1613957) (lf 7674755338759085572108) (lf 1613957) (lf 1613957)) (lf 1153054011731804368) (lf 1080963977066709046)) (node (node (lf 2214797329) (lf 122606552743972) (lf 2214797329) (lf 2214797329)) (node (lf 8191291231262545068174) (lf 882795691481890852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105595) (lf 8855274904083629555728))) (node (node (node (lf 2483200005) (lf 756690507358601244) (lf 2483200005) (lf 2483200005)) (node (lf 11409850508) (lf 114356457824336) (lf 11409850508) (lf 11409850508)) (node (lf 778319) (lf 7674737355146901635140) (lf 778319) (lf 778319)) (lf 3522881)) (node (node (lf 13892722831) (lf 864786792409727022) (lf 13892722831) (lf 13892722831)) (node (lf 991273) (lf 7674755336560062316552) (lf 991273) (lf 991273)) (lf 13282196226605860028456) (lf 3441023)) (node (node (lf 14698127515) (lf 945830694914506760) (lf 14698127515) (lf 14698127515)) (node (lf 1712325) (lf 6125057704176870785044) (lf 1712325) (lf 1712325)) (lf 16980549875) (lf 107215269593152)) (node (node (lf 1466531) (lf 1004411579695415334) (lf 1466531) (lf 1466531)) (node (lf 16174948559) (lf 7674755351953225105444) (lf 16174948559) (lf 16174948559)) (lf 2105473) (lf 1080943083460100112))) (node (node (node (lf 4764803079) (lf 927827291588378652) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 1099005860212703327) (lf 62126769446959) (lf 62126769446959)) (node (lf 1876163) (lf 9003056050843736145988) (lf 1876163) (lf 1876163)) (lf 3211601)) (node (node (lf 114908697059469) (lf 1080963974181027894) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227823600260169882) (lf 7453151215494289850380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 107214597963800)) (node (node (lf 10805813389) (lf 882782499154460684) (lf 10805813389) (lf 10805813389)) (node (lf 1053955576127045770) (lf 8560090972305744085012) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8389615731) (lf 138551552344184)) (node (node (lf 6715398561535624495238) (lf 115455096930352) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832787605) (lf 990883183661023270) (lf 14832787605) (lf 14832787605)) (lf 3195139) (lf 837761893560287256))) (node (node (node (lf 9740061028098951421958) (lf 783718702192640040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1089971177395601554) (lf 7674512142180183867400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7047258149) (lf 1098992666073202768) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 12013707411) (lf 1080969471739166784) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 8560054939110678544396) (lf 1564847) (lf 1564847)) (lf 16040911023) (lf 878307490923020316)) (node (node (lf 1564833) (lf 1004393986301149204) (lf 1564833) (lf 1564833)) (node (lf 7315628113) (lf 8117504222524730900500) (lf 7315628113) (lf 7315628113)) (lf 14020102025499227619420) (lf 8855139796094808195088)) (node (node (lf 3288670245) (lf 1004418178778546244) (lf 3288670245) (lf 3288670245)) (node (lf 51133398278171) (lf 1098976173398310960) (lf 51133398278171) (lf 51133398278171)) (lf 3522845) (lf 1080963973643681816))))) (node (node (node (node (node (lf 155653) (lf 981886979388424216) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 107759388057668) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510733373595) (lf 107759387836464) (lf 121510733373595) (lf 121510733373595)) (lf 3178789)) (node (node (lf 92918464454789) (lf 819747499211669544) (lf 92918464454789) (lf 92918464454789)) (node (lf 3422855189) (lf 6567779555349635563528) (lf 3422855189) (lf 3422855189)) (lf 7852564517) (lf 3162467)) (node (node (lf 14161240211) (lf 1080977168320561230) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 1044912086343614476) (lf 565315) (lf 565315)) (lf 70926084186217) (lf 92369916461096)) (node (node (lf 1826971) (lf 936830092729516052) (lf 1826971) (lf 1826971)) (node (lf 7315431437) (lf 1044916484659019796) (lf 7315431437) (lf 7315431437)) (lf 17249050869) (lf 7600815242275805528080))) (node (node (node (lf 1335443) (lf 119853210615832) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 990902975072010314) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725987057693) (lf 1099005860212703280) (lf 68725987057693) (lf 68725987057693)) (lf 3211569)) (node (node (lf 1946296333) (lf 92367030583336) (lf 1946296333) (lf 1946296333)) (node (lf 532535) (lf 74774038839304) (lf 532535) (lf 532535)) (lf 15638257831) (lf 3449251)) (node (node (lf 13745439023113) (lf 12818677855) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843527) (lf 8117504218126684389388) (lf 15503843527) (lf 15503843527)) (lf 16846332147) (lf 107214866939962)) (node (node (lf 6510092321) (lf 936838888822538276) (lf 6510092321) (lf 6510092321)) (node (lf 6510223439) (lf 1098968476816900132) (lf 6510223439) (lf 6510223439)) (lf 2056439) (lf 864770301345923088))) (node (node (node (lf 11074084997) (lf 8855220867485170778140) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 115455969452114) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12987084341976450695200) (lf 8117477227315245695044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293509)) (node (node (lf 13892968591) (lf 927837188803641390) (lf 13892968591) (lf 13892968591)) (node (lf 8120508441) (lf 9002947931467330224136) (lf 8120508441) (lf 8120508441)) (lf 132506789388457) (lf 878307490117713936)) (node (node (lf 14698373275) (lf 74774039224328) (lf 14698373275) (lf 14698373275)) (node (lf 15637979273) (lf 738671709997269012) (lf 15637979273) (lf 15637979273)) (lf 8121147447) (lf 1080977171206242382)) (node (node (lf 1026913085091496068) (lf 1044957720237375526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12470512453668972421186) (lf 8117504231320823922724) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658034801) (lf 819740897712504856))) (node (node (node (lf 13355835527) (lf 981870487116922908) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446929) (lf 630578717843881992) (lf 62126769446929) (lf 62126769446929)) (node (lf 1892515) (lf 8560226109981379395658) (lf 1892515) (lf 1892515)) (lf 3424599)) (node (node (lf 7674566190327676371080) (lf 102262635233338) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2072769) (lf 6567779557548658819084) (lf 2072769) (lf 2072769)) (lf 1957999) (lf 107215269134360)) (node (node (lf 8117288054694580748428) (lf 1004417075508805644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315529803) (lf 8117450179329202356244) (lf 7315529803) (lf 7315529803)) (lf 16980599019) (lf 837748699420622864)) (node (node (lf 1384489) (lf 1004411580500721714) (lf 1384489) (lf 1384489)) (node (lf 1810581) (lf 8560172046994641551398) (lf 1810581) (lf 1810581)) (lf 3260681) (lf 1134999473395925016)))) (node (node (node (node (lf 1106053) (lf 1135009369000722456) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 936857580520210502) (lf 7046766601) (lf 7046766601)) (node (lf 9224371956933029675162) (lf 108858899480624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245)) (node (node (lf 1006739467) (lf 7600923341861002149928) (lf 1006739467) (lf 1006739467)) (node (lf 958501) (lf 8560027915313891016712) (lf 958501) (lf 958501)) (lf 16443547813) (lf 3309929)) (node (node (lf 1677893651) (lf 8053850198) (lf 1677893651) (lf 1677893651)) (node (lf 1614019) (lf 7453367388276404027404) (lf 1614019) (lf 1614019)) (lf 62129454063665) (lf 95668451344430)) (node (node (lf 1826959) (lf 990873288258060308) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 6567788577942053109796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056891) (lf 9297915697060171284496))) (node (node (node (lf 872488965) (lf 138546787385368) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 122609103372362) (lf 12550758539) (lf 12550758539)) (node (lf 14832853149) (lf 8560172053591711318066) (lf 14832853149) (lf 14832853149)) (lf 3359035)) (node (node (lf 702640716170477700) (lf 1134999473396580392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362526745) (lf 9002812823478508863496) (lf 4362526745) (lf 4362526745)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 1269787) (lf 1004393985495842824) (lf 1269787) (lf 1269787)) (node (lf 15637995717) (lf 8560235083095773691916) (lf 15637995717) (lf 15637995717)) (lf 16577880243) (lf 981890282822516800)) (node (node (lf 105563922071696) (lf 122606553235492) (lf 105563922071696) (lf 105563922071696)) (node (lf 53331750412305) (lf 9002812838871671652388) (lf 53331750412305) (lf 53331750412305)) (lf 2023663) (lf 927820696129224720))) (node (node (node (lf 11074183301) (lf 819740902141902876) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 1044957723861254236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942181) (lf 8117504248913009967172) (lf 942181) (lf 942181)) (lf 3260743)) (node (node (lf 44531361882121) (lf 1080959576134516782) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909034) (lf 1044909887589253128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1925227) (lf 107212048171024)) (node (node (lf 10478164982626875818004) (lf 666609717040283660) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908873) (lf 801722100888240148) (lf 1908873) (lf 1908873)) (lf 16577781943) (lf 119859854639194)) (node (node (lf 88859811120682653817520134) (lf 1004423674591936554) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16309248211) (lf 990882085223497764) (lf 16309248211) (lf 16309248211)) (lf 8657838145) (lf 981870486713761816))) (node (node (node (lf 7305658333200028598407) (lf 85769960816668) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 8117197971152999383048) (lf 1466419) (lf 1466419)) (node (lf 1990851) (lf 1044946171472969802) (lf 1990851) (lf 1990851)) (lf 3473755)) (node (node (lf 936836693155217544) (lf 8855365002464456196160) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532543) (lf 738667311950757900) (lf 532543) (lf 532543)) (lf 16175194347) (lf 119859854393368)) (node (node (lf 221207) (lf 1044912086343999500) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 7674737328758622568468) (lf 5033730061) (lf 5033730061)) (lf 16846250203) (lf 1080943082922508304)) (node (node (lf 57727112241189) (lf 891820484734795844) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443482309) (lf 1044926380263669798) (lf 16443482309) (lf 16443482309)) (lf 3490065) (lf 95663954444312)))) (node (node (node (node (lf 1597573) (lf 1080969471201902616) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 990900776048754758) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510321755) (lf 990906273405468720) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 13624254603) (lf 9298023796645367906344) (lf 13624254603) (lf 13624254603)) (node (lf 3691405351) (lf 7231871349203642138632) (lf 3691405351) (lf 3691405351)) (lf 7449944167) (lf 3285391)) (node (node (lf 10537312389) (lf 9298239996915272777818) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 882782500026875916) (lf 1613893) (lf 1613893)) (lf 140753663541480) (lf 927848737836482614)) (node (node (lf 2214830097) (lf 1098959680724262932) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 8560036937906308562980) (lf 114912858300559) (lf 114912858300559)) (lf 1007711) (lf 783705508053106704))) (node (node (node (lf 1409392645) (lf 6862945485923151052828) (lf 1409392645) (lf 1409392645)) (node (lf 11476967565) (lf 1004423677142073424) (lf 11476967565) (lf 11476967565)) (node (lf 794719) (lf 9002947954557074407474) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 9731956875) (lf 8855274920576303972398) (lf 9731956875) (lf 9731956875)) (node (lf 532505) (lf 8560172030501967134728) (lf 532505) (lf 532505)) (lf 13282160193960349040680) (lf 3359103)) (node (node (lf 6107389979) (lf 891787499385962504) (lf 6107389979) (lf 6107389979)) (node (lf 1908935) (lf 1044912086612508684) (lf 1908935) (lf 1908935)) (lf 2007157) (lf 1080969474624847936)) (node (node (lf 1351843) (lf 122606686961702) (lf 1351843) (lf 1351843)) (node (lf 7583965201) (lf 8560172045895129923620) (lf 7583965201) (lf 7583965201)) (lf 1958079) (lf 1080943082923098128))) (node (node (node (lf 1006706695) (lf 864776896805077020) (lf 1006706695) (lf 1006706695)) (node (lf 26941189333009) (lf 1099000919389798492) (lf 26941189333009) (lf 26941189333009)) (node (lf 106994141370981130044981282) (lf 8560280149878373056580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408207)) (node (node (lf 82209907429036952849072140) (lf 8855301946572114755638) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12550824091) (lf 6567707499954620760076) (lf 12550824091) (lf 12550824091)) (lf 16040943819) (lf 1135014318145765392)) (node (node (lf 10537361557) (lf 1004396184787566604) (lf 10537361557) (lf 10537361557)) (node (lf 129207314800843) (lf 81371108605972) (lf 129207314800843) (lf 129207314800843)) (lf 8121131113) (lf 138549404860512)) (node (node (lf 100616656707719) (lf 122608700391472) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728709) (lf 1098968476817391652) (lf 1728709) (lf 1728709)) (lf 141304157569216) (lf 1134992876326060056))) (node (node (node (lf 79790579942186610048679940) (lf 7084333443002902364200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 133602945163411) (lf 6051198663690790535176) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315726437) (lf 990906274479308880) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 5570453523) (lf 981890279936835648) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 7674593209172499939340) (lf 1581247) (lf 1581247)) (lf 16040943823) (lf 8053612568)) (node (node (lf 1319067) (lf 1098955282677751820) (lf 1319067) (lf 1319067)) (node (lf 6241787973) (lf 8117477200926966628372) (lf 6241787973) (lf 6241787973)) (lf 2072701) (lf 6420169578360718196752)) (node (node (lf 2751782921) (lf 936856481008582724) (lf 2751782921) (lf 2751782921)) (node (lf 12618104422856248573974) (lf 882803388063301680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3375389) (lf 837769590141796376)))) (node (node (node (node (lf 1597575) (lf 1080977167783411736) (lf 1597575) (lf 1597575)) (node (lf 127554691580040) (lf 122608834936902) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241869853) (lf 1044956066809086000) (lf 6241869853) (lf 6241869853)) (lf 3244331)) (node (node (lf 13624369291) (lf 981877084186689576) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161190) (lf 882780298319101960) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6912794663) (lf 3539313)) (node (node (lf 5838921751) (lf 138546787582048) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511682) (lf 8117477196528920117260) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 140753663492304) (lf 107214598504502)) (node (node (lf 4362346521) (lf 882795693293994020) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092566125297806) (lf 936838887815643172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2105591) (lf 837748703581650960))) (node (node (node (lf 4630683653) (lf 9297915703657241051164) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 122609506025552) (lf 1433647) (lf 1433647)) (node (lf 1827035) (lf 8117459212916736180292) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 11745222795) (lf 8855301942174068244526) (lf 11745222795) (lf 11745222795)) (node (lf 991257) (lf 909801898767892488) (lf 991257) (lf 991257)) (lf 16175145191) (lf 878287698908119056)) (node (node (lf 12550627475) (lf 1004418174752014344) (lf 12550627475) (lf 12550627475)) (node (lf 15638077637) (lf 738671705970737172) (lf 15638077637) (lf 15638077637)) (lf 16980549861) (lf 1135012670153392192)) (node (node (lf 1351717) (lf 1004413778718703654) (lf 1351717) (lf 1351717)) (node (lf 14027448465) (lf 8117477209723059650596) (lf 14027448465) (lf 14027448465)) (lf 8658067577) (lf 9298239956233342550032))) (node (node (node (lf 4765048839) (lf 8855364982673246896156) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688721) (lf 134148204101727) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876131) (lf 1098986069003436100) (lf 1876131) (lf 1876131)) (lf 3162451)) (node (node (lf 88520417976457) (lf 1135007169977974838) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581243) (lf 7674512144379207122956) (lf 1581243) (lf 1581243)) (lf 15772246187) (lf 107214866432024)) (node (node (lf 10537312397) (lf 1004410478438940684) (lf 10537312397) (lf 10537312397)) (node (lf 1053962173196812426) (lf 801722104780570644) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8389615707) (lf 702640708586242064)) (node (node (lf 8486322024707362447522) (lf 122610311200816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14161584277) (lf 1044926379994775590) (lf 14161584277) (lf 14161584277)) (lf 3219847) (lf 864783491727163416))) (node (node (node (lf 9740061028098951421956) (lf 9297942731852075089960) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1089973376418857106) (lf 666607518889443336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852630117) (lf 1044956067077619804) (lf 7852630117) (lf 7852630117)) (lf 3473761)) (node (node (lf 14161191059) (lf 1135012667536113728) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 882782497342357516) (lf 1581121) (lf 1581121)) (lf 16040714415) (lf 107212853674012)) (node (node (lf 1826977) (lf 882786897200971796) (lf 1826977) (lf 1826977)) (node (lf 6241787917) (lf 8560226080294565445652) (lf 6241787917) (lf 6241787917)) (lf 14020102025499227553884) (lf 702640714760290320)) (node (node (lf 26940786647049) (lf 990899676537126980) (lf 26940786647049) (lf 26940786647049)) (node (lf 67626072694811) (lf 909834881834975280) (lf 67626072694811) (lf 67626072694811)) (lf 3359007) (lf 100063611633688))))) (node (node (node (node (node (lf 90119) (lf 102261024309272) (lf 90119) (lf 90119)) (node (lf 3288670217) (lf 122608700719172) (lf 3288670217) (lf 3288670217)) (node (lf 138003407790235) (lf 1098986069003108400) (lf 138003407790235) (lf 138003407790235)) (lf 3195173)) (node (node (lf 11342585993) (lf 837761896110571560) (lf 11342585993) (lf 11342585993)) (node (lf 7852154917) (lf 7231862342004387381256) (lf 7852154917) (lf 7852154917)) (lf 6778560549) (lf 3342691)) (node (node (lf 14161436819) (lf 1135020364117508174) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 76973062094860) (lf 581699) (lf 581699)) (lf 62129722695761) (lf 107213658980392)) (node (node (lf 1237135) (lf 1004417076045676564) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 9003056024455457079316) (lf 7315628045) (lf 7315628045)) (lf 17249050845) (lf 756683908678221840))) (node (node (node (lf 1597587) (lf 1135026961187029016) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1004423676739420234) (lf 12550791339) (lf 12550791339)) (node (lf 8389369885) (lf 134148204101680) (lf 8389369885) (lf 8389369885)) (lf 3244337)) (node (node (lf 9731940491) (lf 1134999473396383784) (lf 9731940491) (lf 9731940491)) (node (lf 450601) (lf 1098953083654111240) (lf 450601) (lf 450601)) (lf 16040911015) (lf 3187075)) (node (node (lf 18143619751945) (lf 1004379691844468744) (lf 18143619751945) (lf 18143619751945)) (node (lf 1035941177349128326) (lf 8560226075896518934540) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16443662547) (lf 927847087293972544)) (node (node (lf 10805813393) (lf 1004418176631062564) (lf 10805813393) (lf 10805813393)) (node (lf 7583965263) (lf 7674647265562168016932) (lf 7583965263) (lf 7583965263)) (lf 2056431) (lf 8043708236831480463376))) (node (node (node (lf 10000375941) (lf 783712105122873372) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 122609640243282) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095471648) (lf 8560199085085080240196) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3342661)) (node (node (lf 7600842263877932630150) (lf 1080959575597514798) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308769138040963096) (lf 8560280116893024223240) (lf 11511308769138040963096) (lf 11511308769138040963096)) (lf 15638241449) (lf 927831143100301328)) (node (node (lf 1286173) (lf 122604674187272) (lf 1286173) (lf 1286173)) (node (lf 1908945) (lf 9002749779680795328532) (lf 1908945) (lf 1908945)) (lf 7986896951) (lf 113262784872526)) (node (node (lf 1368103) (lf 122606687453222) (lf 1368103) (lf 1368103)) (node (lf 12470404365078690807826) (lf 8560226089090658467876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8658034785) (lf 837755296490422296))) (node (node (node (lf 11208417415) (lf 981870488727535644) (lf 11208417415) (lf 11208417415)) (node (lf 11215908654132681310224) (lf 7231754255613330292744) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1990891) (lf 936859780415881290) (lf 1990891) (lf 1990891)) (lf 3539287)) (node (node (lf 936828446616682632) (lf 1080966173204283450) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980123805) (lf 7231862344203410636812) (lf 16980123805) (lf 16980123805)) (lf 7584211023) (lf 113262784528408)) (node (node (lf 270363) (lf 1004418175020449804) (lf 270363) (lf 270363)) (node (lf 5436432397) (lf 8560172037099036901396) (lf 5436432397) (lf 5436432397)) (lf 16980599003) (lf 864770297587499024)) (node (node (lf 26940786663461) (lf 936846585403932722) (lf 26940786663461) (lf 26940786663461)) (node (lf 2007237) (lf 882796793678037030) (lf 2007237) (lf 2007237)) (lf 3293449) (lf 819750793317302296)))) (node (node (node (node (lf 1138821) (lf 927847081589604376) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 1004417079401119814) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224371956933029609626) (lf 1098987168514752560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 2885787659) (lf 864783493874843688) (lf 2885787659) (lf 2885787659)) (node (lf 958485) (lf 738665112927502344) (lf 958485) (lf 958485)) (lf 15369543845) (lf 3342697)) (node (node (lf 1946361877) (lf 138546787385430) (lf 1946361877) (lf 1946361877)) (node (lf 1630403) (lf 7674728317161321299980) (lf 1630403) (lf 1630403)) (lf 111225898279995991999184976) (lf 107214061633582)) (node (node (lf 8191210140627507527822) (lf 1004423673115541524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 7231871364596804927524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056863) (lf 7084333429808762830864))) (node (node (node (lf 1409359877) (lf 131949449314328) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 1098989367538212938) (lf 15772115115) (lf 15772115115)) (node (lf 139103053766813) (lf 9002893911361545863218) (lf 139103053766813) (lf 139103053766813)) (lf 3391803)) (node (node (lf 3154255887) (lf 819750797746552878) (lf 3154255887) (lf 3154255887)) (node (lf 8120705079) (lf 7453367386077380771848) (lf 8120705079) (lf 8120705079)) (lf 1908841) (lf 3416479)) (node (node (lf 3959660571) (lf 122604673695752) (lf 3959660571) (lf 3959660571)) (node (lf 13356277897) (lf 8560280119092047478796) (lf 13356277897) (lf 13356277897)) (lf 16846315699) (lf 981891934036115520)) (node (node (lf 303139) (lf 1098968476817285156) (lf 303139) (lf 303139)) (node (lf 62127843434513) (lf 7453367401470543560740) (lf 62127843434513) (lf 62127843434513)) (lf 2023647) (lf 79171280355344))) (node (node (node (lf 13221666949) (lf 7084387479601361141788) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 120953527591004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 8560226106682844512324) (lf 942183) (lf 942183)) (lf 3293511)) (node (node (lf 44533509398541) (lf 9298239972726016966702) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 9003056017858387312648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315742795) (lf 1080953530431176720)) (node (node (lf 10478164982626875817996) (lf 1004384090159480844) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1044949476048404616) (lf 882786895388868628) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 135805928259766) (lf 131954482479200)) (node (node (lf 100617059377319) (lf 122606955888682) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698569875) (lf 9003001990056021557284) (lf 14698569875) (lf 14698569875)) (lf 17249050865) (lf 85768349646872))) (node (node (node (lf 1122313) (lf 1134992876326617116) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 8559919828922833928200) (lf 3959873587) (lf 3959873587)) (node (lf 1990819) (lf 9003056054142271029322) (lf 1990819) (lf 1990819)) (lf 3490139)) (node (node (lf 1204243) (lf 927847084408291392) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 9002749775282748817420) (lf 516155) (lf 516155)) (lf 16175194343) (lf 13087014936)) (node (node (lf 221199) (lf 1044957718492545036) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 891794097328144404) (lf 7315628107) (lf 7315628107)) (lf 16846250171) (lf 79172890460176)) (node (node (lf 3288670247) (lf 1004411581708681284) (lf 3288670247) (lf 3288670247)) (node (lf 14832672917) (lf 7674728333653995716650) (lf 14832672917) (lf 14832672917)) (lf 3277077) (lf 1080959575597105176)))) (node (node (node (node (lf 1138823) (lf 105561169854488) (lf 1138823) (lf 1138823)) (node (lf 92919873962120) (lf 1004423676470984774) (lf 92919873962120) (lf 92919873962120)) (node (lf 68725987057755) (lf 1044949469739221040) (lf 68725987057755) (lf 68725987057755)) (lf 3326247)) (node (node (lf 11476787339) (lf 927833888658145320) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 8117315064743311228936) (lf 100617327796375) (lf 100617327796375)) (lf 7986815079) (lf 3457393)) (node (node (lf 85771907383428) (lf 1135026961187274842) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259480481796) (lf 9002893890470824935436) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507124957392) (lf 107214598225974)) (node (node (lf 4362346525) (lf 1099000914557960212) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 9002758795676143108132) (lf 113813078204559) (lf 113813078204559)) (lf 909407) (lf 9297942718657935556624))) (node (node (node (lf 2483134469) (lf 7084306414808068325404) (lf 2483134469) (lf 2483134469)) (node (lf 1400973) (lf 1044949469739343952) (lf 1400973) (lf 1400973)) (node (lf 778331) (lf 9003056040948131495986) (lf 778331) (lf 778331)) (lf 3375425)) (node (node (lf 9731956871) (lf 837765196256067630) (lf 9731956871) (lf 9731956871)) (node (lf 991297) (lf 882780301003620360) (lf 991297) (lf 991297)) (lf 13282196222757368004648) (lf 3383707)) (node (node (lf 10537361555) (lf 1004411577682149384) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 9003056020057410568204) (lf 1630345) (lf 1630345)) (lf 8389599349) (lf 1080971125838446656)) (node (node (lf 1368227) (lf 1004400584578973734) (lf 1368227) (lf 1368227)) (node (lf 62128917192721) (lf 882795694166409252) (lf 62128917192721) (lf 62128917192721)) (lf 1827007) (lf 79172891050000))) (node (node (node (lf 1543577607) (lf 8855301932278463594524) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688745) (lf 127550597431391) (lf 62125695688745) (lf 62125695688745)) (node (lf 1892581) (lf 990899677409542212) (lf 1892581) (lf 1892581)) (lf 3457359)) (node (node (lf 82209907429036952849072136) (lf 864791192066850870) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845856947) (lf 7231790286609372577804) (lf 16845856947) (lf 16845856947)) (lf 16040943787) (lf 107212852920344)) (node (node (lf 10537361549) (lf 122604942131212) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173398212802) (lf 1098959680723877908) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13872528070710259515496) (lf 131952335061104)) (node (node (lf 127005875314855) (lf 122608834625584) (lf 127005875314855) (lf 127005875314855)) (node (lf 2007251) (lf 882796790993518630) (lf 2007251) (lf 2007251)) (lf 3162371) (lf 783718697226534936))) (node (node (node (lf 9740061023700435124228) (lf 783718700582027304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837769598262853778) (lf 6567707497755597504520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852597349) (lf 9003002014245277368400) (lf 7852597349) (lf 7852597349)) (lf 3375457)) (node (node (lf 10134659219) (lf 1080969471202164800) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 8560036924712169029644) (lf 1564859) (lf 1564859)) (lf 16040943791) (lf 13087211544)) (node (node (lf 1319063) (lf 1099000914021089292) (lf 1319063) (lf 1319063)) (node (lf 7315529797) (lf 8560199058696801173524) (lf 7315529797) (lf 7315529797)) (lf 68727329366109) (lf 7084252365015470014480)) (node (node (lf 7046766631) (lf 1004417079266902084) (lf 7046766631) (lf 7046766631)) (node (lf 1794139) (lf 936846584397054000) (lf 1794139) (lf 1794139)) (lf 3391773) (lf 864791188308672536)))) (node (node (node (node (lf 1204363) (lf 113257751363608) (lf 1204363) (lf 1204363)) (node (lf 127554691563656) (lf 1098987168514957382) (lf 127554691563656) (lf 127554691563656)) (node (lf 68725718605853) (lf 120953527566384) (lf 68725718605853) (lf 68725718605853)) (lf 3326251)) (node (node (lf 13624500363) (lf 8855419032465845207080) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161174) (lf 936823494652854280) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040927463) (lf 3277173)) (node (node (lf 12282159251) (lf 1135039055815180400) (lf 12282159251) (lf 12282159251)) (node (lf 12027664488512300269574) (lf 8560199054298754662412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852679251) (lf 864793393975787578)) (node (node (lf 6509830169) (lf 1004410480049553444) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125265038) (lf 990882084149395492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105583) (lf 7600923328666862616592))) (node (node (node (lf 4630814725) (lf 6862972507520915324956) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 1098992666073096272) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827023) (lf 891820485607211076) (lf 1827023) (lf 1827023)) (lf 3178821)) (node (node (lf 13892706443) (lf 864786794020339758) (lf 13892706443) (lf 13892706443)) (node (lf 4362412057) (lf 8117504215927661133832) (lf 4362412057) (lf 4362412057)) (lf 132506789404841) (lf 819744752043212816)) (node (node (lf 14698111123) (lf 990866691188293640) (lf 14698111123) (lf 14698111123)) (node (lf 14027366537) (lf 7231862348601457147924) (lf 14027366537) (lf 14027366537)) (lf 138554908754148) (lf 1135014321366990912)) (node (node (lf 10773348921001831055364) (lf 1004417077253636134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 132505178595473) (lf 8560199067492894195748) (lf 132505178595473) (lf 132505178595473)) (lf 8658067569) (lf 1134986279257047056))) (node (node (node (lf 11208302727) (lf 927827293198991388) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 134155384815724) (lf 35737416572945) (lf 35737416572945)) (node (lf 1925351) (lf 936857581392625734) (lf 1925351) (lf 1925351)) (lf 3195219)) (node (node (lf 114908697043081) (lf 7600923351756606799930) (lf 114908697043081) (lf 114908697043081)) (node (lf 1532061) (lf 8559955859918876213260) (lf 1532061) (lf 1532061)) (lf 1126030764498567338) (lf 105557411520536)) (node (node (lf 121506572181645) (lf 891789698409218060) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 7305793440084505690132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389615675) (lf 756683904919994384)) (node (node (lf 8486285992611741450374) (lf 14966161456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443400341) (lf 91266713255974) (lf 16443400341) (lf 16443400341)) (lf 3285391) (lf 92365419511832))) (node (node (node (lf 92918464454791) (lf 7084369471799921393704) (lf 92918464454791) (lf 92918464454791)) (node (lf 417829) (lf 9002677715489687502856) (lf 417829) (lf 417829)) (node (lf 7315693637) (lf 1099005860212736104) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 12013723795) (lf 113256140816462) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705503264) (lf 909804095509233676) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 8855513644349823500462) (lf 783718705078321192)) (node (node (lf 1269911) (lf 1004410478975811604) (lf 1269911) (lf 1269911)) (node (lf 7315529741) (lf 936830093601931284) (lf 7315529741) (lf 7315529741)) (lf 14020102025498824900700) (lf 6420223621556246741008)) (node (node (lf 57727649128485) (lf 1004423676336767044) (lf 57727649128485) (lf 57727649128485)) (node (lf 104576584825608357357895706) (lf 936856480001851440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440927) (lf 1135007169977434136))))))
set_option maxRecDepth 524288 in
private def p19016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e2e985188d0310dc668417b82f63272337c3070d1518f623d8ca2844b06cc11242238366088a06bc1a101ad111e21a8446863b0c1c18e4323860e0c8a0e6c1b1039907260d881c8839706c40e5424385e6090a166c2ef05990916179824487930c2c1e4431f860e0c7a190c30706410f1618583c4878f0c2c1e343ff886e0ffa1c6c43b071917fe31e85fe8c7718f431d46338c7a18ca0b9c68102e517e634085f88cb31a0432c46358d0219ba2f6c6810bd9183631a860c8bd318d42f446978d321a5a32bc6990cad199635286648d2b1abc356466b8d5e19aa317c6af0c5d180e35b86028bb71adc2ed46698d6e19a2329c6b70ca518b635b862c8d0f1a5434f46298d2a18a2339c6a10ce5189e35086268cb71aa432d46258d52189222ac6a708a9175e35385d68cbb1a9c32e45998d721662342c6bb0b31180e35a859888ab1a1422a46018d0e11520b9c60102e517fe30181728bfb17fc0b945db8bfa05ca005c5db0015175e2eb800a8bef066421a84470cf21abc2fb812f029a1ab42af857b0cee1adc3168289059d0b2e17782ca859f0bbc16742d185de0b421fac43907e90e3e21d838e87970c2c1e54445886a1112220c4350881110e21a8442993310f464c4d19841e346267bc1a319ed024e269809299f306ac67c4ce186223382674c53119d133361888ccc997f0bbc65f4cd586223352665c43d1995326e17d8c9a85ff10bc17f424b85f6092a128c2fb04a107160da81c4874310fc1d04409887a10221afc31106bd0d66188835886af0c441ab48d78376235a1cdc43f07350e6621f8398873f10fc1cf429d85f20a72150c2f905410a8e17c82a285b70bdc16d41dd836e07720f1c1b703c509de0dd827684f706ec13d43d186260f420edc1b703b50a6e17c829a853f0be414f4279837609e213ec1bb04f908c60dc8230864f0c3c193435b86220d6a1aec31106b9104621e8410881b10f4206440b887a102a207c43d081d030618780c09a5f12346794051836a014265cc1bb197117ce244853e849b1a942f941e183b60784253824c9a5b00f418b4d2b8912132c694c4610a7d349e2798514818301ac2558326817b030405e8028862f0c1418b4d25825e0532691c1990d0605342fdc63d0bf5112621a84489a4313bc27684709a3f19ec351c6a50d45347625284ca96470dac1c28b2280e71c1c37b80730da5346e2e78cbd095211c268cc04500be022268bc4d1011e115411186870c3f18d430f401d802a00740444d1580320222254c4a9094e16e2689c25d117d32f62e78cbc9a23126402d84b700f219d634685e78cea179a687c1b7094a0772686c5bd1a1714dc2bd4d09834e02ac074424f85f6093a683c479096d13ee12584f789f613dc2384d018366023c1124b1d963a3404588836b1661340658e8d0106d22c52682c479062d340e0da829f03c534061b78b1d96422c741c08b0c99ff013408b4af7841607c457b4a9b95362a940f98acc99fb16fc2bd4bd797ae07e4601452585ee149429482da8c8b0dc41b68c56812706cc0498224891f19d43224051891e01440e24cfb891a14fa2f8c6350be133e605c80e899ef10d42e483b7088d33d6187843f064d03b6049822281cf03b40bc80e699e706d402681c499e3095c130878e99df33bc242848118b933be5db847d17712e3e0fe81f1171d33b65cd81eb17ad33ae6758c51090631ea675c47d08fe314a674c10707a1339e2f1864099cb00cc0168b0e99c700a46468275053d338604a83588c431adc310414b886a111c0a58cdf8cf2337635785f68ac715942b1847099b706ac05c80ea99b32e745ec81eb153d335e26a84fe83bf06dc0ef4cd5812a0d6a667cc1906d6304258dcb1b18a2333c6214b1b96360db41b58b289637319c1c28b1a95772ac4561836b15750c0e17a830299a712242654cd182620ffa667c37306d62c3a666c09506b9332e2b483cd081933265588ac3070a29aa663ccc718a20e0c5944cc787020e1c5874cc5964a31d41c28c4c998718e433fc6810cfd33060d580ea997f158409a82ce997b13b42dc4cbb887a0bdc2b885b8997314c4083827a996f02e465ac1ab01c532ce0f58cb1835e32be03b8cad8c0e178e35485e2995713cc28c4ca981be02b2653c205035d32962ec863e994707fc0d74ca1833205cc22285fd0d6e19da2f7c6950bdd327e2788518993b05e40bb824f0b5a0a8264dc4f3049d32662b3840c992f0c4464b451d8c9e045a28bc5170b3e147264bc4dd013e0d6a327c0f901ee063a30bc2fb049906fe0dd81be873b10fc1ce45e18bc2185a324c6750c9d17662ec86488cc7192435386888c331a9c30c462b8bc218aa2efc5df0cc51a2e24c83208bbb17743454c95896e113c29c464b8bba192a308c6a90c21092617d824899271844354861a8c1f1a9c307461d8d421872648c49b096d323e33e85eb8d3217aa646c121023e00a2645c43d017602dc01483cf081a102c26c835a85ff159c09d840c81af02bc12c80d685db0bb417f48d781f609ea03fc07f010a00a243fc87f056e0a94159888490ff21fc46b82a7112521fe15582bb10fd1fde6448c8b057a0aac3fb4c8b9912235c154881699130adc15282b50ff906fe07d852904f506be0d781be990f06dc230827303c5321615a82b70ded320e0318067031d320612d82650f29) (ReplayFast.packedGroup 6 0x3961ea898b07f20cec4c380a3031a05f421e843f06560d0c4c0892b01ca1e9a1b8ca4d1c9a0dc419d837d1445393652683831c99393e21f849b093226f40608a0a9c9b0dc44f94e4b887e126c24c89ef937203044f74a21887e27240608a20949b289c1f48a4c9c9310fc24d849914b3270c0608a16949b0db44ff4a39887e03044e1833300b22502514c38312fd280e29480fb04f925be21e843f19c11a6e4b78a030d3629624b7ca39145225bc1bf8a58945310f421f8ce114520d8c1f08a4c8bfb19942fe4cf580c233d23d3c0cd07161e9a1e8c43d087e0d641ab801f08ce0f42723c43d087e027c26e835e9c8b14a413e4e438b1210c234dc69b06d628a240ec3b11039209621e8e3c8f9b1f347218825084a209a721c419083e20b251cc33b14711a6e21e843f19c225bc1c28a588a271a6c2894cad995a01f2720c23f039538fe07d8cfe9c7b0c4c6744e3b92c203044a94dd5836e06d410c47cd8f9a37543e74e398416381a71bc05d039529de53b8287051229d253bca7705222a1271ac567081138ce19d85169c6313741ae4d7f88ea387c6bf81ae9c5f082c5d243218932016c1904e2d893212da715cce700f138a62f086469c4f190c18b4e258c1e072a711c011003e02b2710c23f04d1387e24c85070969387624c84b49c37097413287ea9c330324056461f99ce0c5a269c033062e339c03b409389a6187c0494e1785f20bd43fb4e13805a384a70ac05b00f1384e06580769c23119c29f4e0f80b604a403c4e0d84f209dc2308e0b8032078a6b7c03f1ade06ba704c4dd013e08c2703c5090969381626884549c07177c3264cad995a06ba3d5c7b5074a1eaa700c017015937fe24c831c9bfb10046664d11825234426fdc52904f10c8e24c805b064537e624c8d069bef01146fac48d03890bee17c82fb1be7017c0ed4dc989d23722651c3bf194537c6177855f0c0537be0dc81b7049536062978d808afb157c2be4ded8a7614f427b4deb8c2e093c11581d308e1360e0598d829bd316742d685149b63105c2ae85c1033236c46ba4de7834602c46db84489bcb05142b8840c9b6717046d94de3816a02dc01442cf825e157c1674de1882a0d4c1d28c629bbf10940a746b3884e1aca6eecc23159a07f45e84ddb84022e82671cce30afd37661a3821e9baf066409884191a7b34f42224633825e06646ba855f0c65375620b87d4988b15746764105963a1914622838518d504060828101031d21a62108423082a21a26e9cdd30f6e0e943d64dd387660ea44814d898f4a0eb447749078f7e0eb44834c87990e3622482c9051231374627e80c5073d193e0ac864e9aab15846aa4905874a24126e7cdcf0f6e0ec43dd4dcf87660ed448c4c95884e13842df8199076235d464a8cec9b9b02940ca83b31aea372e64780d49b7736ec09f82769b5313f46d442a38492061c1514dbb997236ec13c4dc984ba14426e3c25d108d3716087826f1b37157c09782cf1b3605326e1c421084e21b26e0c4e119d936fe1d98dbd8b8217da6ddc52f081936e608f829a9b6f0e346dac6570cf936ce2228db199c615ea6d7c0b1015e2312676c5c119d936b667184469b570c4c188840a9b5303141274da78032045a6d2c13f031d368e2af855d11c536861818d9f8b3a167c6ca4d9d8bf6053a6cdc5f90c611ace097855f0d66053a64ac67d0b2632522fbc4250bed0466177862d0bb60b3c08c8d9984da0a7a6cbc181081d364e0e7824b049216b46c94d95839e093c6c9c1870541345e0628d169b2306040754cc3834a330a667cccf17fd19ae33586789adf35bc18b4d8f8b9e32aa6c6c06f069d362e0d380ab010e038a09cc137027200a26c4c29704f5195633586549b0f0db46024d8586a6360e275838c9b0314b42dc4d7f8bba181a6bec349043935ee2e78d798992349a6bbc4c50a2935d62128d738b82111a168c12f0abe0b4264dc1cf0542061c64d4d71825e053c66e8679088535be30686469adb323c2244d6b8ac20d4c1ff4085810a02a40734d69991a0a826b3c0b3071d35962b884109ac702a405380289a8b09640578d449ac3011c0564d4585da351406a4d5f8172357611386168c6b13842df8427026215741a9857d0c6a0ffa359c57d0bf717ec3594d5b810e039a6acc3a31aaf132428b4d55826a0ffa6a9c0b91a11354602f81de86730ce40754ced99da111a6a7c4a503bd3536098841f0aba0ffa31ac6350d61352e0a28571081d35260cc84469a83350431c867f0891351e2e582ec9a8b17b431c4d438172185a6a0c5cd05d934fe02281c49a7b337c0a74d3b8172346a661c5cd05da330c2234d39825e053a69bc37715f934d60a78cdf088d1a7631d869c9a670114662469b8cfe1a6a698c0b9044e346e27986169a2f13f430b4d0589d6090a678c5df0c8533b62be8ce38d2a19e2668c1f91741187e30f8600998f0134662c48b038932f63018676996706a41814ca389e20e7a650c017011132761e08516992b1a5c2884c8b89e6092a319c2d10c661a0a083c1070a6209f25c7c57b08fa15f235dc1b71a351ae605a8c8a8d6f06cc68b46b585f2338a357c43519411ab623b8c9483c306dc0f044fb85f613ea0a5c19902951aa60188cb28d4f2e3c67646a5998e3312322c3730c891a860198d048d3f159465e469984c633c2076c4d301d9)) (q (ReplayFast.packedGroup 6 0x1541a4893302662752088c10d07ce10f421f84af022203944ae836519c227ca088c10d00ae0f9c4cf8071079200ec6bf405787ce12bc14a83c9021a0f5c1af807113f603cc02b8933005e04a470785e50bde044411c895d02920f8c4ff43c9821a0d7c1e483d100ae24cc10589d487a3079402843c9821a0f9c4cf81ff07ce2752086c4af122a0f241e883f507be01c423c835f00aa12bc14a8057007a03cc18b86470c8217c42f485dd1c1e12dc49383e3021a052415e811087a30d7c104820d07a2080c1fa83df08f212bc4a880e5006a03cc18b86470be20fe415c811087f310f40a38e4312a205244d443f587be0f5c4b384af01ca00d40388479062e191c2f4835f07ea080c10689a700ae24f21fac0351c1e24f41458057134d0f7e257891507be0f261e483f907ea26b21fcc479007a0c5c323860d035e26b21fac1ff13bd0f7e1e4807108f20d7c2578295007a0c5c32385e90092123402b81c503ca383c4a343c986be0f24101820d0412266c1e8c057125d0f26038847900aa12bc1e48295007a0c5c32386410bd2177425a8e1f0a1227647078349125d0f2623c8055095e0f24348803d062e19042ee84b50a120a2c4cd43c987a20e041e443d188f235ba1e4c3f113510d7e257835f01ca0a5434889531332011c1f589c9050e25544db435f938e0f244e083d1137212bc1af8479062e18fc1ef89c307c6272428f83f506d626f21fac071060e015472389b309c6271a1efc3d1137210f421f8369137a33844e3838712a50f4619d83e1138626fc1b189bd12de254c1bf89c6879310f41898ce9136e0f5c14489c886bf00f401f8295133106fe1d38896824f0c84092c6490c1504364a08091805e383a038c07108ee288423c812480e301c451084af012206fc147829480e30f9c093843f06be0304086830500e224b435086410bba015471c89b486bf04341828071125a1a8432085dd00aa049c71c89d6837f10fc4954133806211ec71c868f0c1a2872093c43f131504961f3810d887e27ba046c031143901c619b80710692283a038c33713ae14342d083a3095e16cc28d89bb021a01c422f843d00ae268c0ff812501ca1a444ac83df07e20d7c49b8a1714160fe444f81d7037e09fc0464125866e04344dd80570516268a086c337021a268c1468a20821b26ec0388457041e34fa038c4af19ea26ec04889a300e20a52048c4af05160a34086869080ab12bc249849b093201544968cf501221a444b2810d87d62882048c49b0932015449689bb0516255c038c057051e288202bc20f1bed015624c849b095e0244510805501ca0a54348895912ae011c14389550119015624c849b012228844918e4b0066248424b844b089e10cc21e8289062e18fc32386430cba17c42f48687011a209449b805501e60f2408883cb028e04c402b84b10a7215d420f84311c91015624d849901222884144808d104a24dc4918e4b0066112c18b863f0cba113c08683cb024e126424d89231c960244510829112ae043402a8921024a10cc24b844f0066112c18b863f0cba0a240468825126e0f241fa86670bfe199432085dd092a1144229813307fa175c34280710aa6148c28284ba811b10fc4b040558066112c18b863f0932126c228845300aa175c046823912b1024624c849b1246392c0198921092e112c227845108a610cc21f83eb0f4e0f8c1eb83171c9224dc31f80f30cba0f241e583f907f6393c72385fd024e04941fa86670bfe01542eb809107a117f624d849907ae24dc1f18e49089e0fac3d380f31246392c019844b062e18fc32e83cb07f60f2432385e90be2248424b84330222106402b84b11055015e03e8079032a015c02a85fd07e9248e24c849b12462596257828d051e2592491c3e71441248621f8923018224824b2c29512ad25864f280c1136d24de21f89c10182284a496c43f126e03044964959887e38ea4a7c047129d255e21f898092ab03ec4a7c15d022d24561f586908d2717a43284691932603944a7843d087e1a441b2898706760dac4bf435f887a10fc04a835e8d2333844c1429584720a5407283e5129d138e0d984751c090a56072869b0b52168421f8965122a15d42c58d2f046608e40f282e112aa25cc4ab8a0309a211d4284895909c61a44349860f0bba0a544a980c1041e258449384991c710a5624d823f052a072248ac96501ca24541f589ca939f08cc30b49cb939608e44bb49cb93d615dc4e7498f84f60b6a48ac0e50d3616cc2d08515139624544c789eb847225aa48ac43d13d624524c7c9cb131e27ae28489cf847225ca4e5c23912ad263e20a891a92cb039411c894e922f0cec4b2430b882a245a072c0e50616263c1f089ca931f03941858387131d272e1c2897e861703941f2830a899b03241e143d1939603044d9430b87d228a2072c69b1326039423c83e9140d039634d80e513260f445238e47139e148c21e843f06ae13341f48a0700720c2c31f8316861706cc1854523887e126c24c898a88ab007c08b430b8616186422a8d010a46147c16489eb1406297a354c0590d5128a61c2838713fd18f607d811686e300dc31e40e581ca0f941b84a1d88f6329a4c5ca1d0182271a4c0c49b093224ae4cc80c113450dc6072898307c20db44bf40e586e2263c4c180e51452263a3d3c43f093612644bd80c11301) (q (ReplayFast.packedGroup 6 0xdcc375c36d16d1141606d80e1014e07042da85b30b5a141464689c11a051ad6221810f109d0f3e0cf88fd11ea138437543c9879e1042138c2710a1a142456142719582142c566408596fa16d42d385b30b3e16b42508347098e0cd4073808501d62d6c0538ce3036e24dc67a82710fee141414f86b504ea09b408383f909aa104465880e70b3e24dc05580a3175623b44cc82bd19461f246538423079126665c8884f133223d2138c5ad068e039c0758ce3036e2df419a8cf51a02141414f82711ac534062cf89370fed33d61888a8119d302ec1cd4ce3868e2ef4073485b874e216a658cbab133d1e9e24c87a697570adc5d54caf80b632b60188cb0994f06940cc819f0f9127064e08d62970b135c1184853816e2a044a38be9043e087442981c1170a09c46f14c71834e02ac071494782ee251a036c0b7024201b25d5c2b50887110c41748538b6a16b424f8d030439213e5d588588887205c12d87f08793110c33b86790c5a337442783c910a52dce5b98b7f06d62d8a429cc7111e9213e4278cbf10a5328e414881304b61fb2649c5050d69323e64286e58e760af43724275837611c413a8d6281d705dc0754c87821e366a42ac81303262152638c5c702a2375c0878810988b070c2484be9837206d411d48ed91da0ec41d388ea977b08e410b4bab908e096c43848e3826204bc4714a8188c62a025c2c5b50b4e16cc2cf8b84972f0b6c1754b9589aa0d6a5c8c91911f2096c4644b8d8a5233ea3c2c3b3074a1e125c2c4a903c5127e24f84a70439110640c881110021084220866b0c912df61e08d5696b705d46c84b5989aa335207ec0fd022d2d0e39983a50e51146e1f183d30a351cb60dc81bb0e5a260c38f4b3b874a110a546c177151924ce05d808712651abe20c81310d5d14ce216853295db104c1f942a3837206dc0dd82a295d306dc0da821695cf132410f4adf83460eb42244a9b88c2119c27f45fb8bf6343254cc29f053a04840ef40eb830e03aa546c18701d12a0623484fe94ef011c08b4a4d836e06ec14e4a47893e132a27cc031195e02321fcc4f907f114ce1e68532938b275c33c86950b92138421089c50aaa15fa298c1bb062614c42384a299b4205ee0e7817a944306e40db89268aa7081c2a944418b82108422046558c9219543324a1d83fe079c54c4a1394262f1c0f38be8942707fc0f98b90941f082c0f881fd17291e7e1d2879e9417171c2244a03803e006406349a3884236b4686424d821e066c4d1812b819604aa0b6c19b021e02944d1412b821e17f4212867b0cf2093466e812b02da05224fdc40f13ef0f4c20849eb8b8e14dc4f549ef8846029459249eb884a338c2fe49e59a46111a4ecc1cf043127560cf819b0f0d259e2e388a88927124c4ea89d917a5125624a8bcb16820a245d346938d2601da0b3c16712cd277e59385551655276614482911755178e4ec820b03fe2a22005c0770bc6002a4eccbc703fa2b024ebc5c9089127562498b429397108c69a49c780b624f649e8e1c938b17242878448938700c465649c18206063a076c23f01d926fe018808d00b632ba4dec10f134526ee71286049373323c06949b7893a38da4dacc6d166a0db462c42d582060b524d9c6250c0e06ba0b3c1bd14ee29fc1428aac82a719a4324415182a2059c0a949ad807606ba4d3cadf0a122b824d1c4250bfa337c0a941ef841207bc5ca47998f321d8e15e82ab0ec51e663cc82a90edd236e46d82bd05561fea46dc8db055220ba4cfc815057a23ea4cdc2bd0fd526662e48dd6913322641d288a293270b1440a498b840e07bc5404987976e2bb41b68bc0924324845db837915d923b647b83a511d9260e0a282da925b24b45e08bb706d22f324c0c06b03bd25fe54081f31519259e53b8a9085ab0b5413e49658a1231424b0c9610a1a142c5c2496196fe14245be4959952203445e5495797960a0c5d34955972e2cec1448b8c8ccf38a433341cb9926072a4a9c9550a16254a4aacbd10a1a2f224a9c509178d254624d84b4928f061c071493d8cea01da49bc1ab060524ce1de80ea925f082c54d492d925a2ecc1b78bae925b0dac1c08bbc9257347c224492781720922287c67d0d2e143a491c923175e0dcc5734923870a0dac574492186ee0dfc573491582ea060407146b998ba31c41b68b388613060435c40938612024a44fc4f71bd51ad623686b48f4f11d471c46eb882e3112374c3ad1bcd1a860338c868d2306646ef4685834235121fac1a307e90f2620c83c88ccf11e4696466581663612324c1351ad517fe2e983028a0b048428245fd833235d22f8c3050d4103b60d980ec8bdf02ec65142ff887a0bfa1afc35f1389154e0fd8209151914e604784d10445128624f84a10b710e3e2238db5071d14ce09d840c8a470a2c1478a908a3716b42d385331a410196032818e8a0b075415044b7840e08346ed44b1834e02dc0c744978936072a24ac495050a0a4461a449597020a1c5ac4493892630dc1488b5a89270a1c1428b8688a7085469944519b0209f2227c43f0176063a1fec6e90dd611c21fdc1a5033a20aa1fcc4f508e10fd612e80af076e372c67b43df8b3e169c2c543d1887a36921e4c131026505260cc814c826706640a7410d832e34e202bc3e7021a015c50341118a5214fa02bc10d07ce015c4cf811113ee) (ReplayFast.packedGroup 6 0x180625381de8bf72f241b58bba8b9717dc55185cb150517de2fb8cd1171517de10281eb17b9178655182031505172e10281ed1525166612b87ea8b1b23dc12b88ba8ab7228c12d88768a2313d46668ce8883311fc67743c986ca0ddc5fe41498792329c42a4131826210640a444d7960a155458444cf8b96144220fc1a5081f17346a043c9994e06740cb87ce871f02e46c5426f827e0f22126c3b1120909162108446829713541c98356825704bc04dc3b30255025e2da85b309ae08c404d8097031d04b6215858a8257068c0a54105963a0414322838707063122049c3a50d91021604982e9010904663328db51675021604982e30bf6021412681191902206467182450abe35642de82b71026068c4d1411984de0af40cd809305c617ec27880850b4e139467a83b3025604b46d781190b8210841a88db7088d09be04982e31a69093616f8092823333d41d9840f0255024e04982e5012617ec04284c90a2e0e8c08c8c8119c609340ca82e1048a04bc15b88130b8e052e05289ca823317ec26485170746021427885ad1a6a09bc15e819b19ea35146d78435021e029421187f7056a2384097814b0266163408c85f484df0b84049424d8f9209643e14245900209643f4417384de05cc31882ce825b1eb4462825911dd04ae47e87be812717ec2788085012604ac096882b0ed61f3c40d87ed1186065421d82f305ba20b43e785a70b3e13942d68807025e157c12287f9060604640ba81770d560a7c6868107082610343e642458abe16f42a2826f0b3218bc167412d812604ac0968245057a066c436810f0b4e167c2d682a90606236416e817502ee239414f826d020e366c209841f081a2442122c2bd123904b60958085057a1eda095c0930bf604ac0968245049a0ecc2e0859f09e2169c27285ad071e1f2c29b8adf0dd219e41a882ab0d2a0c0c3e282dd02ea05dc3e3829f0abe041c2bd84110f990e3e2e0859f0b4e13942d685fd0cee194c29b85f71b620e3c058838d06a20aac18182dd02ea05dc40287f5053e041c208438f85ba200a126c3b31ae10916096859f0bf613c42d384e50b5a20cc41085c715be1ba433b8351055618b418187ff05ba05d40bb880d053e09b40838cbf0822209a096c5fb09e202143ae876f0ee21da42e383a50bee0b743b2412b857a04ac04985fb09e236bc12283b3049a211c17984f1049a217c2e085a709ca1ba41a8835310ce04b408d8862825b067c2e084490cee10d409685da848b13c40428873120e0b74474819f014a344a095c2bd033e167c04980850b5a1df43cc830305ba05dc6cc899881270214640809319f602146408d85012702142fd84f1190207942728ca70256171c4578819056e203c3e487eb0dc61b7c05883ad084a14dc4f585f70bfa0e3c33d86770cf21a8c31086530d2a0e342bd855b05561ad4267849908ea180404985e1048a232602e81cc915f17ec278808519020af4095412d825a27ea095cca719c6351447e82b51b1204ac4de45fb810a17ec1718d228bf702142cf85ad115e368418182dd05ca06440bb829f04da321c4648cb11722171c2fd8d33019e1f4440485f71061232646482bd1b8e21c2464c2bd1192043c6d288e7134e247a6d2c25d0b920edc45b85f711a1321e6438cb10eba1d943b88b910a6e157c2128db2990f321c15e877c990f0af44ccc79d0f7e26646434da1810a348a457c0850fcf1e6445782bd05561f9a457ccb1055222ba4d3c9a71b353646270857c90331fcc12c8818918702c405788c299eb33d43db4d85857a33d2480c3a91201282e0d18a0a8af31a542bc4d7587621e8a6b8c2e30fa635ae2e085f711eb0b74405440f833e170415a8421117e23bc22386770ca6199447a813b085a103a6a2c85904b2211a69ac085190126e64dc844691fb234412c88fc8bf7171c69987d1101220c409784250abe17ec3484d3384ba0edc3e187e90bee1fca457c8db04ba22ba697c0fb14ed348e54082bd1755347e7118a769a27108c6b84d0184b61dd2651c34d042d320664087a5057a1d9a640c2b5056e1dba48cc25d10812326464825d12312e165c28c8104ca328a5c2cb850f6933ee40982590fd933d6464825911f1338e40b82590fe1320647b8259118d2a065408c8111f609644664c819902344a540ca810f751f9e3fd825d0fcd32c641787f104ba1dba5d5cbab1c361d9c12d87609947097445d4bab902a1db412c87ee97231fb4414825d0ed52e163c8825b0f412a0664087a48043004c01080ac93af0c0c0bb82a0938b003470049c19c4609f24d3c919123e109443849998f6e1efc212877c90a7149c67d4085810e0212427c0b304891ad665387c9103214dc21285570b2236ca04dc09b170914162858c7c86170c2c6e1891c8617370c185444387ae10321e7cccb199902160428b7d0b3e24dc6584085810a0f3c07384418472087a1e7c08516fa16d42d3859f0b5a0e8c1de8937093e087c10e8cd70a0a02ac6388915128e02dc4298d0305d2041c2088bab079e0af46518441101d0f3e5c883cf088514161de8b7d093e335c042821d1baa087c2cf893715020cec1d185a709ca16b43fb8bab0a0a24544a3829f1c7e1ad415e8ca30fd6203c65389d7138a19dc40c865305c21994083841110211ad65c886b5117e23bc65389d7134e02cc33b8653071a)))) (q (q (ReplayFast.packedGroup 6 0xde41c28bc884a30b044c941b1905e0afc47d41a188be1164265419d88ca117426540f383720942078cd210a29039618a86a506f20dd4598408b833a06843b5405580aa022c4b7896b06fe2942045ca2714a20d9402aca35067627fc07289a9068e0a5401e869b00aa11e418283170c7e022c02b8a55088603cc5138e47139a138c528408b867627fc21e843f01e2022c1ac856881e30cec4ff80e513520d1c14a803d01e20c140d885d71472017450b432f81961632072c3450d3611ec23980e5065e28d428689dc865f0d14239869b065e16544ff843f067e0f0c4a080c9082213e21a2c595068227fa197c59513fe0cbc23d83410d350cbe280859513fe0d14072869b067a28d41978941006210440d7860b0bce01dc06889dc865f16544ff8501068a163c072c0e50b2a27fc4b78a2700aa12d4344868f0bb218340d7808d000225041978a170cde0e2c19d8a34868b11cc2ca89ff068a15b44a0459581ca10f421f8ce10ad3289c079c36b14a103964b580f3128215a44ff80e507ce0a4452a458f868a1a6a072c34501c915a64b5838514a103ce0798a55090a25ac2b4856d83fa27722b4c411006e06bc30585e700ee032c4ee40f381e625aa208c43f00b2016c52c40f394a20e141f389fe81e303cc078841088e71a6c0ff89dc8887148428f841193d2209452043ed81e6147c1e541cb8396088a1e6c9bb035d0ee62e98514872f10940cc8db282e305dc1814143833234f209fc143027d053e020886280c336742bd402b829e00ac1f3806082d70604221414f805610d421c8437121210ac2168861121e0fb420985350b2a05c40b5858f0af61ac42fc814f06f20dfc502406180c20e5a1cec787076a228a1cbc39713f901861ba8060827f04fc014432387320e6c2d38d9682eb05146b2402b82ea0ee40158323087610dc21c843507461d2c48488ff0e920e742d383f9079a230c208818107350e7621c8435121a208c21d88ff02ea0e8c1ce817908e50c762b4856d08e105d60298437086a10e448483550e920c74188802b0746208c486847302ea05e466583f908e20c941cf4473887210d416188f3058a226c42a85ff0f5e0ed4485443381760e7a18ec323077211cc20088c506820c744fc837714890c7619183b908e6100446188c5069a0d044708433063923864f6865b12690c7621d8439063a0c7c225800100b623a449848c5918610ec21c8a19148623841a18a01090623a443980011189238652188c3143210ec21c894300b621cc462ce03063d230e1958337066a250c5008a430cb700cc326c48311d112462708a0487730e8c25783b90a0e10e421a8517121511ce21b8439086a2422025c04b012a02b2219ce0310e50ee621984730cbe192c45783b888e70c8c43983d5148910ce502832308ee10cc47488730066197c4a2864b115e0cdc50d443386ea29141e98a4e80570c6401543b98656286a015c459064610ec21a802b086628141bf836512b627c46fe89f910e6197c32d84911402122c4ce84730c9a0ee2248c323005610cc502837f12b611641b289f11bfa27e404a887302c6197c32d843b086a12bc28384910772012470c4473819202540b188c3015910ce01589fd00c30dec502402b805601821cbc377149d01861bb8375149d014e21d8439086a23fa015c37900c20c8c22e845b08b211cc21988c511c223a4439802b006600f432f864b115e0ddc1b08991143624944a28a2b02be014c04a8cd5005203dc1cb48e1882611641bb836111c123161bb897080c30c8c1bb8473118a00fc47488e680a710ec21c805300c20c7c50d48e786ea239a462c8c514ad239e1bc836111cd23a618b8cf110e5239e22c88e1949e25c45158dfd1489231624589aa872f01046668397012a10140c780dd0159230e023829112f921ce28f843708720f12431c0950051193628589d286470c8c4318a0886470d0452d8873132a0f5452483230c9a177c43c48af887610e46ff489999e221e621b843901e60f1a191c43906860cac4a48323143d21d602d831e90e7218c1f48a0890c70ddc52e44c58c1a0232059c0b30989217e69f84571aa121560d58932904f027c71848219906078a331cb8316d20da45bc46098cc63872134c37103fe18243138268903326cc134480d8226045405e48078166341203ec5c903460edc224407b80fa000403d477f8efe21e43c4825911211f3e3e7820303ee2e2a3bfc80704ca096c3bf480790ea09743c14251836e0942402c1a1099d0bb60d082ec898b13ac6c184c50485200e26c83568ff3169c2cd85148feb169c2cd8518898b196431144bf897e13142b1405780ae1a6a2c6c05b0a1211d4105893c8ab716342ad46a181fe1a8235ac4870d691fa62758d668a6715a429944ab895626023e7cbdd03d22e823e3cb1b0f8e0ddc1bf836516191f2e1a685168f8f1f1c1b3837918911f1e58a8361164107b650981ec8f8b017c30047c386fa0e0c5ff41bf91320ec40df41ed973a305c0f68bd88dc70f0407344a7858220aa0eec4a703b916362c6825304c2231a2e5c6e30b95156e2ad888e8f5b1f843ee825b0fad143e2e4850f088d1da6552820517451a761d38902899f351c34e84ce8dc7283c50e897e8dbf080454946c995760d841bb8abc8d6b11fc23c8bd08c8b0d841bb8bc08c5f11ec240848718b1) (ReplayFast.packedGroup 6 0x28a400e86dd025e1be42af8195028e11b4013845b002a09f408b81c50dee14fc2de853702ce01840658285174904761d0817305ba047409786dc82e710d421d8742823b0b7417881950df21b740b9846d08b611a4231811d07f91a0637681750db91926172815281271b3417186bd0c92024c16e8dbd0d81024e1d080928c930b9436a402382a60b8c01145938b261d4c2e487588b2717142e3874e8a1f0dac6314023804600540568698885b2f3c1418ba8871b0c441898e3486a7157c26d42ff96662b2c0658c2082a71ccc36283a10e520ea418883130346054c20983530e5e05d439082ff0e7e1704223867919ba0e340528d3885ff0bfc2e786b71b1d0e3621686fa86a70e84394815308261b140d183a901620e3422383530ced0e362e3873a86a70e8439483530ca619a41c686490b261c8434082df0df5054e36281a307421ca41d482ff004600542878699015a1ac439781530d6f0d1c6934153882a0e8439485bb088e0b7c33b81530e41143e36283a9004600541888de10e5e1ac437d80ad13dd0bfe39b86c507421ca427383af01620c3418783110e660f0c0d185c90d6e0bfc39f84e108421f1c28780a3095e36344dc42ff87421ca418982ff05c21cbc390841502691ade011830d002a0c4405687c6874313f41878311018a0e8235ac4f107311ac609d8daa8d330c3418881048d233914083810319311a0e49189868cdf33c41e5466d97720a2c5b5466b8b8e026a32bc3bf0a2d18ee150859d126d136e212819919d90b6626d82d9046107be0fd81ee8c5f1c0c37f825b0e0118963eb825d0ebd186e2438d6e8c2318445db8361178118461bb8365175d163e6d48b950b1d183622c8e108c171dec12c88448b1f325c125422384460aa42c745d78c5e1ad45db8475176916562ca850d12c91656627850b18b1163e1528814892f21ec12e878a84471fec15a88d4800f08fc2688497000e088a076c0ed17dd15fe1bf8af28823104459a84110afe2c9a2bec3770af915fe2088377162515f61b28c468adb1004218426f84de10c22b0c3a911d50b3623382cc8a931a642a4825504a61e8a2a4c79304be22f22a3c3a9112d13ee05d80b506b513962798084899f12ac68b80c089670ccc28b424f8172093a1ffc3b51b910a165fd828516ad0fee1de8432845f08bc2b782da859b08ac27d42af8c2e3542135c2cd070a0dfc6158347059a0e145fa8c2d070a0dfc1668c2b06620d24614832f1551072630d862504d504ce0f98509093611d4099823f0c3618442ee8625039212cc1578e20865f00b419743df89b2100c1ae438f8806200a166c33b06fe0e1c1f08c328597176419042898a6e15fa0b4c205137d04ce11f8538821b04cc417810d0596043417281690172093c0868133105e0b3414487e285971dbc13282ca859b0984165c2e5102d04ce08682e502661f8c0868d8f102e097c1e0876e826735ec086c133102e04343b7825f0fc6099441782cd030e163c0b486f70de6092c11582a50ffa0a846cf854b0a9a0b2a168c1cf04390b360b4858f049d043608687d3059a0e8c6a942cd906620ac2108133102e0fec2e084470cee19e4316869502d202e430b82211abe202c2af82cd050615ea144c1cf0fed04364198133102e20ac21281690172185c11085c11abe133c40582d10c6218b42fc86ab021a0dfc2be413385121dbc1c78833105605a405c8617044206ac6af880b05c61f4c21285fd05a204bc1d1863101d217e40518132871f0f7c33b862d02d20a243b780b90c2e088441982d111e90a26419882b0b82068c16e880b0abe0e3c33b86790c5a337434a82e30fa6109409782cf029a0a242bd438f905605a41c783df85c61f4a1c7c833084a17f467b83a30d1620ba165cd7708e105a6415838f10660b2c279882f09fa207c1d583df1ae2205a09ac3530ac204d432483ff0cda05a432b838c871f0e3c3e982cb05ce0f7c40b438f83320b2c279882f09fa207c1d585c90846111c341863b05ca351c40b42cb871e20cc2ca82ca871f13cc41784fd103e0eac1c787d309ca1dbc1328d6b102d13961c787d309e620bc27e881f075613943f1856d1b7a202a272c4f3105e13f440f83ab071e1f4c26789270bfa19e434a8cdd0cee172421d84e5047a1bd40e787fd0a8e202c16e8c89102d151e31684250abe04bc1688df10afa2e3c34885470a921ada267c221044e18cc405438f89e620bc27e881f0756172417182df102e202c1fd82610b2a157c22387e30cee19e4316869519fa32241418d9304420b32165c4f3105e20ac16587d305ce205c13282610ede0e3c3f142cb89fa207c279882f075617240cc84470cee18b4279882f0b5a0b9440b82610fee1f8c0e78d93053a0884113826d101604bc16543df905613f440f84f3105e0eac27283fb1986133c279882f09c20f7c419459590560f7c210883287bf104c37b86f31bda0f7a2c7c1cf191115b616e881704c2097c4178d310edd15a62b48829074e206a2b4c3a51039144e2a582a087ff111c33583fe89f30a245d244e38b7e3642265c5d3126d11ce12e84e90b9201f41db85128887110c59c8b1706ee2caa232c37d06f62c52221c44306f20e1463d444398ba0dfc629441188220de41c28c78882331641bf8c4e871716b43e282a081cb0ddc072434588fe11e42418c7e860b)) (q (ReplayFast.packedGroup 6 0x25ca12fc0bb077a0ce41cf419d84b2097c43b406981f6253a00dc19d00d20bb400d419d833a006c0dd81b70b3a174c14e887e854b0e1c602419d80d2006c1dd8d56804316fc27083fe8037008400d8dd5095e0a9200dc01b036a06dc009870501120672010c021056e0af437042f185c602b2177cbf718360a1c5ce42ed8776327a0dcc1a301a901a603481b907520ecc3a041b98d8e01a41d286ca822f108c178402185c6008206bcb57169a0a1c59e406980420b8c03480d70d96107c36140d781ae045c20f82e90ea9045e174873c81af009408b80d7086a17041768727037213ac29c42ed8842330a06bc025036a06dc39887410b861a1417680a30c7218dc2f686590c42035c6c187e9100e01bc01683510a8a0bbc0f58cd9067a1a0a2a2c1530c2a1d442f382bd1c29045e01281170e621d042e1843b09d60bb431b854505be1c8a2a2cdf10a8a1d4208bc41f022d01a601282e300d209643938731087613ac16f82e90e3e1cf42af85c10a730094179872b0e72150c65e8a0a80d31b0c15b86d080cb01a403244bb8b92352225cc1c70952129402b444b818600a20e4c1c90a71105e275884e82eb33540ba40738aba105c301867700e50b3625d844b0971005600a82cc829f00540a7431d802a0c72078c01501e104fe00a813e8bd700544064139802a04e225fc015097d176e00a8d6884eb005413a43f9802a0fe228dc0150a35174600a8de28b27005444f44f7802a13da2bcc0151ac5159e00a8d208ac7005435d4559802a158a27cc01519190c2600a830880ff005403f4029802a00a2238c01508e1061627c8b988307060c0c242e780820b9a151c2a30c5d03961d180e4825b159c096431188de0c420d2c5d31955022e0d2808a8a93083c42f45118056261227ec02b13e9139e015893889b700ac51b446d805628ca234c02b13cd118e01589a488b700ac4b14445805628ea207c02b14610fd60158a3e879700ac50640bd802a08f401280bc875f06644f243ab862a1b221cbc51108650c462a58c9282db0ecc0b642ef941e17da156c093171607d454142a5804a1d4436884730ead0a8e012825304ae1cd20dcc5590aba157c396419d833a172a012c2ef036e06e4493802481e70924062c59f02f20c0a012c02505de031418883c2804b0bbc1cb8025144203cc1d783ad06221b3a012c2ef004a06dc0dc8a211bde09242d6859f02f20a8c18186c3054a1afa012c2ef055a37bc2d682a3037206dc12481790b3e00941818712804b0ab401281178dc20ac439c402588de06ec01281b508ba004c17182e5022e14fc24a42ad872e068c17783ab062237bc2d682a30e360ab437843af818a06dc0dc8c8b0e890eae132840e872f0bbc6f785ad05461c641558750862306dc0dc8c8a81e70bbc062831101e61b2a188c2ef018a0edc1d7874081e70eac36340c5818a13f4079402180422fa2177c2ef0e160ad436c430f8846330a177c2ef0e120aac38642ef837606dc0b8c29d053616740b84131828a04c20f4c15f032f02546b041678332065c0ca87a0826306ec0dc857105b504762a4877e82332bfc5fe83851825034e2418316812707a436f40738b821112013c6b91646312c1b98b1680470e94013401d868e1a2a00ac2ef0ea60bbc1cb86d3003a1d1c1d68c85002a1c3c37b819b026204743a6816702310076011801d0b25008e17786f7072e1b4c0cd807308922b7c03e83a300461d1a039cc850dca0bbc1cb86d3026219f42f5845b0e8e059c1d98073014a024a039c2ef072e1b4c64280150e1e02bc37b819b061e0c4406980d507ea01cc04283ca88b719dc32982ef190a005438783970da604c408e874d075a1992011c0230eb10e5e1cb813087fb02141cc4397991e0c4e2e8893685df04c415b82e50dc904c6098875b057a1be2098c3110626323c1cb86f705c61d4c37e85c1033e109408784450cf233740988d2505dd0e5e29b82bd0dde0b8c36b83970abe157418883130d010f2e1cc83bb0eb10e862bc8678871b08ec16e8230861b05d421842f1814a0fd2177c72502ea1d320c2c1850b710b9e0b18ca882e71704357400980120f2a0b3c413084210543ad838d0e99054e24e88c8826b07bc3e74027882a195200ec4f106220c3c00e4023861e0c4435a401d87760e6200ac3a1004604d400a87290df61cfc00e8737004e1c842af84e1074e136c3994027826a008c00a873f003a1cdc1d087290df60c4418981750c6a1cba00ec023003a04d400a86fb0e6634ec110873f004e18cc6988720804f008c09a801507422d0a00ac015004e045c23682dd08b60c34189853f02ce1bf43ad87250dee064c0a9871d15da37120a9ca2902a5059e16e82bd0dae1be436e855f0a6e0e5c377415385720af4383413585ca1ccc1d08729074a008c37d842305c21c840a98d8f0269054e1d08729074a008c37d8423003a0b8439083c1026b1cdc27385c9026a1cbc08ec42b0719008e00e80b918e20d24684401d803a054c01182e30dad024e17386fc80470af417186fc803b054c011809308260e840ca864905ba04740b9801d0e2a1c4421d80b1021e0bbc097814d0bea176c08d8716803b11b422d8a29003a14fc0b382bd00e5059e22d8015038a051c013811708da09f40b341738552047604983a1023a02c4373411d85ba024c209811d0db6) (q (ReplayFast.packedGroup 6 0x1be610481fb178d170e2e18b508def0a3c5a846f585222d42379c2b30de31af4377c2b5057a224a374c22705d5025e1cd83991ba205e40c38096830b2d441488c1a81af061406b43678dd21bbc1b38b068ddf0dfc1b28afe8dd32c04608837318310d9e1b38c128dab00fc36a4667870a308a1efc2f90ccd0ac61588d87160d0ac61b582b085f72e541ef829c85630dcc57e4251856222a20d8c1b10fc20bec44841b184a206c236fc56911da0afc0df46d99ba2325a36ac03700762b5a158c88305621f8224bc5d519750a8e35782a284c71b5424b42578db2095c13187968db31ef412a88ce8c6720ec45288ad0c66222236ac6d504ae098c3ca46d5919a09543dd4497892e22a201acafd006a2d3a17dc2c31151078617d805f1be602e40f046d3887a176a366c0111a291ade1a487ca802b116400a45938b261abe510801a8b7b099440242898b7a0a2232bc2c50f4918860078ca08bdf01ac00d86ae8997301c5cd8291169d0f061c08c1480d70f0436f85b300d61b4c075829e8987305455f81fd1789129e14f8a4d09f1128e25386e2877f1adc0db829a86bf08ec374823084bf097c5838d371601097e12f8bff04eb0e1460c425f86fe0de4602406b86be2df42f786df09e2195c1df85b304be12ac36a806b094609d436c425f854205dc12f44178c42194c20b8d8304420d4426f435f8dbe1b6464e84cb014e06ec05484f901562df417c863d0782130c3fa85b3038a0a84377827306be14fc36646ef8dbe2df464e86d9014e06ec05484f9078216cc15084c3038a1fd4055863d09960be4175835f0a521b3615986cc8ddb0b0c41b4275898609d2375c01703bd1ba6169823a8dcf325c11d46e585820afc40f44a7894e0afc16288f88dc7223c45282c30fbd1b3635e8285056a1b322edca4d0bb5008e408880110261fac011880e8dbf2df436f46e184662e5a36fc4cb10fd1b7617082308db7040c0c746d98da61b8a36bc26b16b91b561158d3a8da70d3464e4141803e05044c746d191020aac45246af8ace1aba34fc69f14d20dac538469f870a0db455e44478d3e2a845ed81eb173d0e862e083a1088d12fe25f829c8d9f2afc0948b7a830b042c0c2409383f6024a365c09d06b11b0603381de87571b0455d83ab06ca2aba34fc69f152e079c545433989560d3a0bfce17067102860bf80a109f115ce21086ca8807100c2b946cd911a0e9444746cb884e20e2159c2b905660aec40b46c985ee063a363c6a715391b1622f83268d8711ec0188205138d1b061d58ab68d7f0b1415f88588a4314845e544a7894e204a35ec7dd056e1f8a35dc7e5057a22b22d7c47908ea3012142c2850b5e0a345c046b983361de235bc43d053d1ad615488d88d6306a42ff46af89be11c234ec69d042d1a7e0fe81f1172519262508cd28833120c243841917a915ae16d856b0c911a7625284b08d37091c10b46858b4a1a1234cc55517e11a1626f843c8b0f20a4087886a8ae315c44c1413d827a063c07f82da887f161c21f46838b3a0a7a0edc06703b5161e14c821c8b07160c2c3468181c2036c0c74667887a0a72332c5a505ae0a7a137c26f0209196644a87e5058622b232ac1090051193e0cf87668c9315bc2384639962e155458945878b0e0a7231bc6eb16f118d656b8ae106d62b6a21ec54d0a9611c20aac3b102a9056626c829c82ab0ecc3d54123887a05640aa81228c5f0d1c0734603992e1f1a2fbc431063a27da2f6ce17031e13e425842858b5e2d02091c123031d03a60d580e881f703ec0144185850a06122f0c28b051e2e922e1c28b173913ae27586e88b7302740c745b7827e1032204c31d081116ce2ce85ad0a3116be145828f179516a63c882530f410a1614882848b433794704443f887e09ea2c5c1071a9638f22b1c29d0b160bdc175455d999e0f261e48c1306c2301225cc1bd097207f40ff8ace80cf019c031818e8a8b0834048453988ee324228ec4831a59131602184b689732e946128205154d01961ad835909b2103202ac05500c912de02a851c88a3015422844b180aa2082254c0550961128602a84a0887f01546c0443d80aa193a080c05502010ffe02a869e86bf01542b1433980aa12a214ec0550b71063e02a818e852b12dc2a985e080c304bc2af8060831b093434e41898c0e177470e417d8cce054a038c1fd0c35015e0068da680ab16840be8303031216bc02a829f0fed015602a833900ae122c2db85b30b5206342d08071097208440e2800d0022077c6ae8e4480e305f40c485a1060616bc15087f680ab05f40c485af00aa071c15085a106061fda02ac33900ae0a7402a8295051e0f9424585b3031a01c44bd42958672015c24585b3031a2724038c211094a071400689cf03bd015e19c85b3031a1a6c14a828f07fe015c1af8071047208cc4bb89e30c2e297c197854912950ffe19c869b052a0a3c1ff8239046625dc4e889e30266297a1ffc29d07c6015219cc339053a01541f183ff13620a3c4bc43ff85160a344cb4339853a0f9402a42ed89160844679429d853a0ce41b4836f05da0cec503433986720cec1764339867228b21d4c4c50d1d0ce61c0836f13e50bb6176837b06de288a176ca2d06c628f214ec43d087e338414e82ed06f60e1c48b42ed853a25cc1be833b14790a7614e8a07070e257214ec3810706) (ReplayFast.packedGroup 6 0x6360c689048307300462a850918ad02761c9809d080e060a34ec69d043d106620c8cee8dd302741ad4407880e0d72373c85b10d51b961a286e518b611f462c46e588ea11dc62e46db98462b340f88bec8d972b14544828715551b1620286ca86db0db41b98c468c9f005c36242cb859617c20edc1db16262cd41c08b2e83b7076c62c838318f9076e1c3838518a9066e17a8915196e076a0c3c579128d022e045864e8213022c36d819b0f4102fe0c38109017d11760c9845c8dbf057468f46db8116193c40946c786ea30120f3c6c70d4e2a1c0f38a948dab29f41c28a608da30e041b58b748d9b2adc557837314cd1b265758b2b05222b72327c1a30c9d1a964698dbd11b90abe15782ea8d0b06240d7420185f20802341c6f9182e080c5ce465787d20a12292c52505d5195627986008c6f2b1459580cb183515ce0bf81e2827304e432a45618ae6158441e441d883a21a4437841b10c9158621188a6827f10c409f85f68a7f14fc31b8560800f07cc003453983ee14e22aec9c50ab91076211841c8c430ae437740158d5e005207dc1bb01f510fe2ce843e80e710dc03945ed836e17b222ac3370c41045600784548227045408980288c6f03440678a6c8c430cd410f40a181420a7a2ffc3b31ae90246017809119ce034a115c19f045514e62aa85388a9711842a58a988433328c10c42cb859618fa256c465076632021fcc05f0529024e14a8d1d01250c9621e847107f213040eb8325095917ae1e181550509167e0eb82a08b330d246ec441d884e1072186c30d05d5159e1328918845f08bc17545619542033458143b59182360c478439b876a0ec41d987bc817b08a405e414f817e053c1cd455d8036388c0a74087810e017a12bc53704ae21f4455825d0f19107620e891284931d8c12487b6812f382404b4547801a331225cc4b917a638bc54842498efa1efc6de879c817b02f4124453f982a2c940658abe81ef29dc68f80f701f21a020f0c0cb15dd05560aa81e08a771f0c57e8375160114862f18b9d182e081454f44ff8c362e720f0c1e10f520e9c3d543b58f720ed448d444b89fe0a7205fc0bf089513fe0bf84fe84f700e45754103820609ea1b6c36d070a31b2289c2c10fa50f464cd88be858b1b9447782c507a113362e3892b0b8e155a15fc01104f90a9e15f82a6898b0d1c12f40c78ace146200cc019018e094224ac493043a1bcc2ff817703da37a4150449389921bcc26485d303da0d1c2d989d688df04a45a743a987523872050c187014105e60bc85eb02c911962378465102511be15e82b511f1119615b882a88bb06543b5422b834606643ae41ed83da08aa228c53b0a7a11c215fc451057e195a228c76705821dba1e8c6e5101d0c16182828d05062a12182caad04fe2a4217cc1fb040e2a22178c38515390ac60248cc4855f15c421842ad8f0a151c3c340c3873e030c6a74201973a080454f4093855a024c4c542a78ebe1e2c161878285472a64687426187121332115c22b0fc60aac3ec422b857a0ac20f7c283173107b615c82bb054d055e35280e581ca055a0f0c3b51201056e0ad83b30f3d056e2b087a082af119462b837f162104de115843c826b14845d3410192420c1202fc34d00bd03a618e840c81bb056c0ab818e80bf0d0c02f40d985f209446dc40818b5a1a1202fc0e900be020403580df01ba036437982f5126e08e42cf8101066e0e7c1718237098a07840f781bf0e1207b2080c0e904720bd406c80dd01be01ac1718237098a078409a88db0da20ec42e1408988ae34a2040c0e90082188417886f280bf0224074805f01be0be406c80dd0156131404082370472040409b811f04a21a0c49b413785ca01ac2bc81b708ba06ec237853f092a18dc249850d0e05040607480a701b2037403582f900820a8c2bc84f904a20a6c14f85ad0a9a0aba06bc27d15361142044c05f01d20be406f808101ba036405584c50de60b940538041047202242bc84f902020f4409b83f30c1a0d742ae408988ba06ec237853f01ad017e07480410112017c00d862109f21b34289829b04fa0b7c4e242538f5a09843f782531029094607f86da83db07b4128426184c2166231bc49303fe07cc4aa46358c6a1f7a2c5c58b07e518d63e086258fb636f43f245d78c6a18dc1b9838516c10e2e374823a84f305641ab413785f213e41e8818f026e10c2081c10301fe1b2413c40e9869203a2153c2a70ff90ac615c82a911090a961588afd054a3002158c2b107020e0c58342b1983e0e14581411985620462074c34307161bcc07480b50dfe1bec37e86f3071633e437d80e9016a1c121c5c6fb0de618841c58453066e1b7a1c5c62104be1bcc1c586fb0d6e1a941f285d71a32163c31282628baf104410485d7060a1b5438282fd047a1c1c40c430597620c1457546df8e0a3744373455b83fe186a1c5c343069a097c19b870b151a1adc36f86ff1ba210cc2ad838b0762088a36fc6b70e021b7a385c6b704be0e7410484108c4b0af415d86250fc11c264a9870785162582382c23b09ba0e32380c6fb192e1c14074870109f51c1637d8c970c420d6c380c4591a7e08ea0acc4d502b11bfe05d80e88dfb34fc22c835a806b00d401e803915a51bee1a187c6873b0e741d983b10f1117861f58c1a8733178459e828d16ad03161cd80c50731))))) (q (q (q (ReplayFast.packedGroup 6 0x25240af897506860e14504415f87ea057c19f8a0882bf0fd41b58a2f012a0e041738a52824b00fc21d843903fa016c0d78125063d01de1fa89e10702294c024847f012a057c05680c901c201dc50f839108ba1b1422f8055064d01de019843b0872016c18f86510bd2081c03b415f8066057c00383d3149221e42efc5df1c4d15fe1bc857e817b34ac2c280bc89270cd406184928d3712bc0f9423f959208fc5504693922a1b822dfc5bf0d651a16190805b0d251a06003855516a50de63408379070a2faa340caf906ee2bd2014ce170051063e70b818e8ccf385c34e46499c2e1b02225ce170895035e70b80d681bb385c06e41599c2e056217dce1705f509e670b82788b07385c2c1414f9c2e053a091ce17024518de70b868080cf385c03340559c2e015225bce17096d12c670b84b0889f385c22744a99c2e12a21ffce1707fd17f670b8d02853b385c14e426584ca0edc20f45b1998a00342d84551835617521d0c5510741172e21281990bfa337c69c426b850209aa127c28d000d006670b80d7003e006206cc4f71a8502f670b86490b0234aa05cc00f017901fe05c86af1b26073c06c8229049e01fc12340bd803e02f225fcde9097d14362648de8897f385c2e784bf0a29128670b84a102fe08720f9c1e500be07ca178c2ab10e107e60f2805e83e707e417881f3070a14320f9c1f90b9607940f9820b03e201445f241f383f2172c0f2863703e6014454a46378b9607940288ab485e30bc40fc85cb0c6e07cc11c8a628c6f172c11c8a6e85e307e42e5823915ed07e62e581f905e208e458242f183f20bc40f285cb00a2199c5eb41f985e2172c0fc863704722bc231bc2f103ca172c0288bd703f20e145ef42f18b960bc411c8a6485e3172c0f28aa500a20bc20c5c18b18ce0da463a40c389e237440614609842234722c9cc27051e2d52151c4a5054516362aa820d1c5915f627283b8819b2c1c0668c188a1f0f8c0ab44e981960344594425785ca095a25ac06b0fc112ce36d878888bb0e4466a443f80b612740f88e4086e718dc06680d1161109861308b41005e2a221b6c4070252175a121c4e904850d961f08b2f06f60cec59342f785ee0dac1b9836506da10fc62d83f105162d9a21fc2f706d60db41b9843f05222d9a21fc3e506c90dce1f0836585ee0d941b5836f06e50db617b836506d60dbc1b6837398e60cec62a436d85ee0dac1f08bb505ee0dac1b9823916250bde21f8b1f05ee0db221fc2f7188e0e0463483e516ee08e45df83e3052231ba17bc2f70676319217bc57d06f60f84634413d85ee04f20c5c3770a1d04260c5869e8117022c08442f5833211720a7c5ad087d024e0f280928143293405040418082053a039c5c100e503de17a80f682df05bc04d43a58dce0ec41d2885c86c30ddc1ba836118d511ee05c85928753045407d4261806200ec53d40d5834635b406a41698dba08ea003c00717022e240b4837716d5001e1a48a7f06622dc42598b8902d22dac0038b57006614242c682610c1105a61a08169068629fa0b4cb5702d2034425a4169970e0ea4571868502d211ea342c32b16e112d619d8b8087532e1c5c4832f16e20dfc1948b80800f001c53f8b8916ae0ea457184b5170e145c1978b71070a1a6a25ac34117120ea4571838516d50ea61d4847b84722d1a1d4c47b16d60d040038a7f0a022e1c28b83a906522dc223dcb8906ee2e0423d84b3868e2e1a23dc007096a29fa003c34d08f62dc435a800688f70d342594007800e2d1c5b5834d170e14045ab803f08f607fc342460988f2082c3048320896b14041d4833116e1001e5ab805f03ca083c5a48b89069a2e1c24d84750a1212d434486190c1e001c5a5823515c60dfc1c28b81067e2daa35ac33f0a2d1a6e1948b6a8b6b09fc13545b19a9e12522d5c2bd0d69168e376883a8ac7215c2b3877685eb0f940ae83eb0b5616d42d185b105ea158a20dc15d032d091e11482470b5a1a6c0e085da882b105420d88a68b730cec1f941b189460ec40d8425180d61fdc37983df039e2a6a014c1b704a20a5c2dc8028858308f40ef415b9ba6056c16082ac8dfb07f4656426b97f61bfc61b870504d62eb45fd86ff186e1bf42ad8c2e8dfb1bfc61b826b175a1bf419f8aad07520ca461846fd8dfa2fec61a80d10e051c162848c388dfb1bf46178705155a0d2461a837718711c161358bad0dfe30dc37e8c2f02d230c461c8377066230d237ec6fd0e070d0c55646fd84d62eb437f8c3702d21bf237fcbfb069a2ab437f826b175a07f42438347066a30d4618870181a232ba1d4c47b040a0ea20c4c47b031226b237fc341185d09ae11c8c3904d62c2a2a3c2110a8e353a37ec32b18610b2e6118aa505963032368cc1d15420b2c60543d187a206e615b82b50fe1035606a81b90211198e33186d116ca0dbc5b043f983ca0fe2350c5d31a4d063e0a285710d42063a37dccb91bca36ea37cc05f01cd17162e285c912cd171645185c5114915fe5f0857f17cd08962688224845b08ec11682ea839712740e546ef98a2310c1b78c4c8a1f0e0428746db80d61d7c15e878a8d9b084410a84948a1b24bc36d450596120e1460343078a1a141211fc509158d002e183805b0015072e11f805d039511f623e84751849073624d81cc8d3f056427d45fb8bf62ec2203c69f0d99) (ReplayFast.packedGroup 6 0x87c0d882e50de506c61a08295043e0cec0358205037e02ec66081b0840b0cec1a0829507ce087c5ad832b07aa0fa41f08065040a0cca032c40d0816169c04a843300c9081620a820511410cce5bd828f18ed061e14685b4823f047c0c3425380d612d43f287c104a632543ef40979ba2025a16bc2d7080505e60c08178864f2b745b1838516fd0b9e05c858e82c30e1453940b3833a148c53a402385ce0c841998d7d06660cec193806b05ce143416f83330776075c19086b1193632041e885991a32071c11982390386119404587f907460ba4011835102c2107c059825991de0af4407416189ca096428a85bb089219dc33c86530d2a360c1da88ef11be10842af8d0a80471ac42f78105023214cc0b0825906da008a199cd5705cd0ca615e88ee864f1ac43fb432189920b9e35886f285ab0d1c2d9424f877613c43454125824a16a43c34219982e083454f40c78be612242e780c683d72f7c55281eb17450816210889c83c3005436941dd87020ddc5e241bb86ee186c5d140cd89d203320d4c1e117490676145824e82bf062c37741278a82133207fc5671a01037e14c821680330064093852905aa06ec06f815f0c6e03fc090857882bf1614093801901be08e40af8053053224dc10c86f282bf16142c480190b02049c06f823907ce14f429481bb09ee021c07585ad00d60a840bf815f19a60214024415f843e0ce206fc3e70b1204140ab82e1003214a416a8589020e09f400f83bd00c9006617085890d220f9c06f80190476209c08240198a520b8413e801107ce037c0938589091a08cc0e28d93003204ec10e834902ad04ee1a38156803306ec2948585091a0b8413e8011038a04ec17282e9024e16040bf829908e2014c27a81ad003104ee36680f0824f0b846fd40f78fa60adc3e440df85c214a417489c080ef2f241458b7e804b08f401284f6800b00146f840538b0a160414e4049809230643638c1e809301245ff837b180101261bb83c0807b03ec253403989e6152c0ee849480572c9c2848b28800b00ac19a802b000a0d1c1e5402b800a00ac1e58039067627b201cc0050056286402980771342081430d402b80560cac19884fc8057014c01c833109b600ac2888049007900ae029833109b601dc23183d90055014e0028053126a0cc42734053800a0cdc1a483ca809322642f8402b88f200cc18b863f0cba00ac21b84390ab6276c1e380ef129d0016002805313b6012452283491276057c2ec86890f4e0d1c5214077847200aa029c3d70071012601c8005007b0f5c2074005807a001401c804907d625f2024c8790cbe192c00284fd02be0b9a002c0050c7e17640244005886e10e402983c7078a0014226831680a7197c3258049915e01240af80df068e139a024c349069a136a015c049005601dc1c28383149d00ae0938077087210d4015886100a60ef405287ae80570674093802b086e10e421a890900a610bc1dd890f0922242a015c19d024e03dc4fe841300ee00ac2cb8437087210d4484805302760e1c1dd83bd02ca242c3d781a90b7a23ca0cec33b024f00f427e40f787d600e206fc8af02be250a03bc03d12b60cfc024c3e3007100f61f38039824e0cec06f832100720e4401e80490702106c1b48a2a80930c8401c839101be00f40ce8a4e807b0c8401c803d00ee0c9c4c68381132100e606f8321007201dc21b843512b628144fe857706de27c404a80f70ce210a40a38197015a01244be40f78bb2049c01e815f066227b201ec03d07ea24c201ec0f701be0c841948a4f127e00f44c6819d86d6106c512403d8642049c03b803d066628540ce834b14950fd61a481268653049c1c08349128903de190839081bf0c8406f843b064200e4194895b140a27f44be80f707b227e207bc0770aee049c21b843510e619843398429028e03da194c3290066049c03b8381066228540af8ca501a50ca64c88127007225c402380db00de0ca45228c7101f90ca632d8076864f0fd41948327024d10ee1478076864f0e0419343298652049a1fac15f194a1472194c33114350c9e1988a1481bf049c193839101be0ca21c8c039067f25c41c08968865324fc1c08944864f049c01c895b01be24c2024c04905222672190c32706420f944be8077052208e44ce432787ca049c1a4812700ee0c9c326833f06620ca219fc077064e193419f83d313110cfe28e83d30c7e17640af893a86530f4c5084327806600f449443218072256c1f2894d007200f403b81270662257c0ce834712d9049e03b803908b6049c23182910a220a1c0348468824f00e411c845a807300e4222838509fa0e1c1f0846c811b049c046403980720cec1a38331069228144f68a0112620cbc4e9403986420cc403b8039070a067450d4321868e0e1452b42e7869224c20cec0d3194a22ba092c19d111e095445d407794ba0b9c1fa80770666252203bc3f505ce0ca45048077070a25d203bc3f505ce0c8451783291412049403b89ae86430b9c1fa836b06522822173c2e7143d0c7e23a81f31c0d0b9e173894906920fd2173c125135e0b9c11c897485cf0fd41c28a09067a296c19789e0824b04944f0415f887610e443a412587ea0b9c504815f090204941988a1e85cf057c018848107ea0cf452d820505ce18140d742e787ea0cf452d843b0bb20c841948a1e82bf)) (q (ReplayFast.packedGroup 6 0x1e1c212878c83cf0bd411586b8832f0cec6ab4147828e15740cb8c9702aa01e40f38d930fed079e5c28bab08461b3a0f0c7c90a261f020ddc199057a1f820a4c271019600aa07fc56301fe182a09fcdd1010a10ca09bc603047503166e883fc80cf131c26084c900920cd41a0834d095e04dc57482e500ce03145ad82750bee01a42c5406795d2025409f885519b6335c0338cd4827f0b9468f80ad03820a146e7839b057a067429b895917aa142c3b640c5818a0b9457489c51a3e05540af813f038217aa033c2e507f62d6c0548cc119c2019c184413795d205240b484650fee17241d884490cee194c0dd813707a211cc12d8c8107f62d6c05480a7062211c411b81e106a2360c12c41e182be137c2b285f6826f365409b8d92837702141238d9280930d3403c81e1028601240758b5b089e06ac0a8c16907621192024c34100920f8c1a0825f04720d0419a81e1009201e40a181bb04be37441a68163138a353c0a8839c83770d04024807904be07941a083c903d208e40dd84ca83c30d04024807906820d340f080e70792338466a842b0079078603c815500f20d041e4825f16b2132428c85d302b505460f3837703d5050e26484928187132425580c281bf119c13982308127364c11481e080cf02ac22f845908d617dc01ec0ab010e029c2188355080a08dc233845901b211ac22f8239082602a4051806b012605642dd83390baa0b7430680df042e199c03385ed09f200f414f80db04da01ac0a88143045d05461d28284828701ac0978143049a0b3c318862d0bf21aac0a884e30b0d093648e82bd105908be142806b0ad20af412688e481bf117c04386490705024e11c845900d6021c04980ab046e119c06c859d126e037c0cc82bd04a5037e2ce893708ce117c11c80ab010e153c06f822e8707176c10b81ec86cb0d9459a437f830e255a113c195014a089a1b7c4c909ca12fa1b6c36b05d20dac171836d08421b8a1b6c36b05c619621b5c56106d60b94251436b88461f041b4c2bd033105be2e0816f1b990d8e013828f0bad0d863b4820b03fe2a3a1abc5a1104d05760ae823a8697151433a8e1c81871324061418b86c2062a06cc6af01b10cfe23b858c867301ac2a8432389161822179c8710efa21b467b86770cd221446aa886684a3119c128419b8356066a04ec15901390bbe0fe8700807f061c01f8aee833f2cd41b281da8333229419188a90762067c41d82ef115a0bcc44483231152157c0cc83248647067c41d82f3111204bc17788ad0b8201ac04d878a85e70b7417942ef85c222240cf883b025e0c8c2e288a90762108c17783ae86470b9444985cd00d61e2c0cf883b05c204ac444419f85e60ba445682dd1112157c01188a906461f8c0cf832588423702191c32307661e2a191c06b076222a2122c5c104890bce44982b50fc50bbe3f1810f107509ee02b8047075109de19d807882370cec08d422789c216fa110c0870ab907be147828d168905a64cf82b5056e20ba010c77910d60084421413b8fa60ad442c404f87fe05a2023c3e50026013c02382a4809b061c0f78ba48027013c023801300870f940ab4013809a010c1a385530276004c379413b8746011c026823b0442004c17182e505ba18cc15e8634802704ec0268043009e011c009800f042e087c0e784c9098e021411d8227068e06a2113c23b05b20e341ef81690ba906a626e87c6827707b40268043008e087c3178799008601340f6821f008e003410b84a503c608ec113801104ee0134021804703520fc40278047027506a60c38305019606a401fc28315c900de13d803f006e2c3a13dc27b17610a0627984ef09e21bac5ca42758356336c6ad80eb16b624dc5de859d053e12c2102c3570c9e0d62039c3a300e5028604080a0817f148430d407980f2306c1f382f280f301e45ce80bf07d21bd20c2c3410a4102fe03c8b9d0a6a06145ff853505de01a413a8b0080f314d4191820516a20a0405f8c17009a122c5ff8a9f038a0bb40f2807917b10c8e1f486f6860f08e412f42f387c62ffc60a838118310a061a182f316a22ffc183828085e717841a18bff00be079419184fe8503170c18a821880f3178402c803301a618fc323860f0bd201e41548c1702a60cd4604421987ca012205fc21916a20a041478c1b003202fa10cc4af153e2ffc2f886410bba190c34382190bc2155435682f307ca3052191cbff051e2d441f28c15070608e4580428185022fda183c20504722c0460c838507ce2ffa179c57718310a1e0438d1884831a645f9417b97460a1c5fc4173830e10b2088c019022100960128616817f2d4414785c30502306c5c68bf680ff05ec03f4073817e046c0d883e707d201cc1a08dcf0b260dfc26b411b83620d0c0734073836201cc1a180e705c612b205fc3410a2d01ce1a080730a2e0f541f08de507d206c4195834306360c64073801b02aa0c8c6e88355012e08ec08d839f030202fc66586fb064a071208dc08500a101ce28b8339083a0f840d8832b0686039c29f8dcf02aa0e6c6e883070ef61db417a87b30f621ed43c9811b0a860bcc0b9824100e50ce60d8832b0a2e0d0c07381551ba20b945d58b85056a17fa0d8c34303610a561bd8363182506c61a0833b0a2e0d0411c821f03620cec1f38341052a0e7432b4205851e306a0d8c2390682) (q (ReplayFast.packedGroup 6 0x16e421585990b0608e40a58085023103ce00587f681df048408f409d813a1ba2071cb5505162e8a005c0f3068e0cec04380c905ca24dc171859d01ee08e44a3833101f60a7c13d8b8d0dca002c047805b80b604a45a78b6916ce2d7c1978ad680b7134c02d812916de0e1456c400b810e03dc11c8947126e167407d829f05ba06ac07180b5122a113c19d82e5171a0d1c171827b06c60d6c233827d01de0cc43728293046603cc17e80c90016023e016808f051e1b52047c16115a100b655c828f14f1002e03d85e50bd218a432382c701fe18e4120802d011e06cc0058b5f051e310207fc033062d03ee07d808701ee08e465b81ab01c624540da89370b360b8c172833b033612c40e0845f0ba213ec13740fb810e03dc11c8947068e087431d81ec81ef021c17282e305ba0e8c0798347043e0da431a40f3868e07cc0f281ab010e24dc1fc859d0472251c48a8cb703360a7c324845708c20b7415f81c481db029c05a8cb50459037e0d38c71015606040b240dd86c2377203ac2f71369018e18e85b680bb2bac5e483871789011e1f48002808b07940018051000607e40c24015808e03ea001c003066a145c03c8595002a313c0228b0f00ba313c23a8c5080bb01740f2823d00f2018c5d8823318a22fbc0e4813301962f841078ab080c7079411e837104d2181c17e85dd12a22f840e7822280bb000c03c83370376082c558404584722ec407f8bb100f2313c1048015051a09fc6298c2b0a52235c2ca89d903750056022801508aa000a022c0790b2a005402e807900c6011455880cb04722c3a031c2e305ca03cc3de877b0f6a36f416e879a80bb005403c859501e608e458780451562032c3d182b5175500560018079095607cc02e400380f2000c00a8063189e145c2ca81bb041607fc34d8ab10a922ec2031c01500c603cc001807904c600e462982570239018e1a68495002a000c6a78063002e00342d982a31a1e0a5c07980dd08b2122c03a835e81bb125400a80031a9e018c00b800d0b660a8c6878297094a03cc00d80dd08e201d42a381a881bb005400180f301be331411d807581ba02b200ac015000601145d8828b051a2d8c1f58c52808b01e42a48215047208cc5f08c51189e2c3c0998bee802b079461d8ab100b6011400a86150bce049200ac34f008a08445f08ab1187601e421f8014808b03dc5d8401584662fba001c003002a01141a78cc716c60a3c01c8c52808b00540018079008a03b4662807481db01e4104834d189d01d628b805d8b2a06ea00ac0031ba208f461d807903ca0174108821517c200545588059136e185430985e70c3a189c03a823519aa03b203ac079161e33940658075056a099a092c0790472384c587405d987608f40018c4f0932079403c834f041e2f844db860f0d120c7c628400397623144240812503ca044411e8c3b00f208dc5f784d1024e2ac409d821317c2127402e81cb00060f3209dc0f300f2313c2ca81890dbe2d8a093cbb100de0a2c10f8b63007201a40c341259762017c07bc0f7069d04466e8813681e704940888bb1019201e40438ab1043e03cc2408c50824b01e40888bb100be2ac40fe806b0376165403c86f9015604445d8805f156207f41b58c4d024a12141f18c52824b01e40888bb100be2ac406480f38dfa016c0794111810e08e407340ff85162d8a07bc039051a314a079c335187503ae15b881e81ab0a3c1418b4c818f1424630404d873201a402640c581e6092a05ec0f7057a04ea058c6d906ad019e162888c80cb011c25b405380ca02f2024c0b1075a035201cc3e306820d1c01c805302ae019c19a80c70092031430681be818b37440628085073e06042f9860d079d031e01c80531a55008621084270041014e244803907ae019c00d834d06820d1c26484bd02ae014c0d282e30d16093c02489c50c022d641d5815f03161024156841d03e22f8a029c3210912019c01c83d700a627141a683470fea16cc0638111046e346c0c082db0451031e25e84c903be1252029c9c5097a132400d834d06820d1c27884ed09e618040248cd5024a057c2048869055a08e4223403980ce006c1a683470912014c26485cf0222146401c80c680a70b94033833506820d1c0db805302be0554062804880a7019c0b58341068e06dc0ab84c100360cd4244814700a611c4666852719320604075839e80a70d1c033816b05d214d425784d500922a0407f8b8500a6059c2568126828f06dc0b582e906820d1c0ab80670092051c07f416b80ce006c24481b7098215641a0834702ae0cd46e8815502be338464b8b5902d6185a0dbc067066a0d041a381a102ae06dc6e881bf82aa33540af41b7868e047402440eb810a012205ec39719c1019e1a6834701ce02f419a834700ce04fc024406787c60d1c1a08335069a019c03580eb02be33841eb8b5b00c903ae2b488ed0586063205ec06b0179019e035834d066a0d041a3848900ce347452381a107c60fec0ab8cd503160eac035815f04721a9c0df4067869a0d1c66d84891ab603ac5ad81ab0606044411c859d053e199a027c04f0422129411781e3045606dc21e82e9068e019c0d4c1a9047508be02781d50fed013e1748d4f002e08bc03589c50a8e0b54027422f9a3a08ae17284c70de5025e16e809681db310c0768be08453014c17541eb8ee6) (ReplayFast.packedGroup 6 0xe420c83f70bbe0fb202cc51700020e1402ac3410005011628b8487062a1f2c0008cc9070a01141bc80cd0d5101160158037018604da01bc037005700ac28b40378a2e0d0428b8335022100ae015834d099216c2019c1e10d7e168a015c1a509921bca000c07b006e00045358033008a0c5403c815707c62cac4ef805a800301541078079006600046ab802b02d2236c41782e502e22e344ef405580f200cc593820900a900ce2298039165600cc56e804514d601e4103809100ed00ce1768045069a29ac019800115ea07d402c8e2b069a011401c8b2b14d600cc069400180da2b74040808f07c601fc00089df02520854535408f80be04a45354077866a2c6202ac0790a2e00ac0dd403780da1b22000c00100722c9c03b8045006e0a1c57a849b03ee341c344860f066e2c641548152806f000403b8aeb008a00e4593820308f20c5401b81af0c0e17746fc808e800301dc1a68b27008a2cac241807700aa2bac1438af503ee14e4344868d0c1e123c18b82a900020732047c33716310206022831502ad01fe03686c900f7011418a850e80ef29ac0948add00db011418a804280b701142418033062e19042ee8b27041600ac1664045961e0fa45878add07ce2c3c02d8045068629ac1a0832b16322cac593847713be344202dc02f068629aa02ac28d165500f6264821c804b0ddc322837502022f340f48b44803307040e181cf012500560058087002a00640128239151100960438019002a02ac012803c80a706c4001403d80162b140de829114f634bc3654025802a002c03c8019010e06c401c80030ab62b0200cc11b0032009401e83e50016021c5ad801502be0cd40058052807b005405580a901f9009600c80250016021c08d82010072002c001807708fe032401e404f8c36000a01ec335007a04a45a08caf16d900f600580c900f6270c2f48b411796191c28e40198016046c001801900f200944a98087017d009611c80148033009403580190376002c08d8003002a021c03c81fd0472178c5a085fb1792068401c81dd199a2f2c6fe83f70a3a2f0c31f865d07d9009603580190376002c08d800300660054055808700f207f411c800b000601ac2f185fb1792068401c847f03ba33341ed83f71a5e2f0c09a8ba701ea19bc18b4019802a02ac0548019007a13040128087001618f413a403d810e110200cc015010e006401c84408033005400c823908a9006600c800b0236005403c8003014e021c09f812916fe2dcc012838106b60c4c01e86ce804b01ac0b440198016046c67581e5000600cc064861f00f5005604380e700170d1c0278055036a009404381c1002a002c0558c71128e02d405b81130271002e0058015810e00542d2859d0942015410e81c30a5a0a640a7847b1c15002e02a823900aa00542d280190016021c3494055810e087c02740258016021c1a38025043e1bca012c239009e021c0058347122a00542d2859d00320874250821f004a0a641e983d901be1b82012c52b0a9d005602a83e30032002c03585d5010e00944a38015053e03ca00ac08700b631c408480b5004a24544a384a9002a009419d836280b7015400c800b00b60f4c186405b80aa006421883bd004a2fa4005833b00d6325c1c782eb07c60d1c2ea82fb00b602e40278c4504a2036202dc01900d6002c2ea8cbb02b20094043894700b62a6c150814080ab009419d810500aa021c0368c71016a0202036c06d00fe013c19d84c7188901fe0368055004a0064005808700d61224246823b071603b417582d9104e013c10d85d500b7016c65d406d80fe209c04f806d08c201540438019001601ac047847b0462127c24b408f80fe027c036800b10fe01540438025128e0efc15081d905a608c203fc06d004a08ec005801905d601fc2b886fb00aa021c4a3859f038a003c040c3bd06b501fe0368025047601541ae800f038a002c00c82eb010e251c03585d5094219943fb406d80aa00945f48087122a0064005847100da149c07488270a4901b602a802517d211c404389150032002c19d8ccb104e0bac2b5853104f60fca02dc39308950156012833b020a0064035800b00d9009603f846701c2036c00c80ab00160bac11b8459004a11ac2b7813d0af2015411c806b00b601b62ea815880ab002c00c82eb010e10c41578145031e040c02a806c80ff08dc005801901560bac043807f08620abc0a281310c6e03bc65c83bd02e901fe11b800b003202ac175807f010e051409885710c6e03bc37d407f8472333402dc0ab01b60384032833b0cc60a2c49640198032013e00586f28033021c574805b009e002c3fb80ef00320a7a02dc04f00720ef4035800b02d20e8c23282e9017a108c25d86770fee01fc1e8859d010e169425085ad15d20794027833b0192087410f81c7018211441f18417030608fc11c80330da2076c34280c6809f002c04382e901e61bcc57483bd01ee1674096804f038608cc02d8081022a0d62027c0f701e6002c379807f0676021c10f804f042d016e07b82e10b3a04b4079806b001605a41d1846505d202f421184bb0cee194c1de86f300fe0f440438ae901de0acc19d80c9038608e4119808106a208141ac8d83003e035c14d804f0dca023c02d80eb81d6203a07bc00b010e1bcc57480f301de01fc19d829f05c20ba413d86f3020e)))) (q (q (ReplayFast.packedGroup 6 0x2332026c00900a5012e00488b48093002446340438012211201ec009106100ee00488ce806f002448f403580e609da019c443051e0c9a018c239002a00be016828f169e0e14569402d873200b400a82390a0900b61a0802d002a001c5d2803b184a0cac19d8343181e01e425c8d7e805b3094003834300a22a9c0f28239005e0cec03c8101002a11f428389c70656303a015c009105a13844144027869e008e0048036803f00240b4401d872a03ba005c341001608e4021400b8682010c11b801d00260d0400583e502be02540ae80aa80170f9400e83410072106419a801f0016008c0fd861a80472adc1778c3e80170d04085800b176d007e00e8341003e0d0401c841906ee0cd41a0837b15660bbc61e401f86ee0dec5d9401d8682086200bc0df07d20f941524015803a005c1f483eb184e0f9460f8015154a05ec03483490a75007600a8aa5068608e412f801506922a9200ac017003a0fa400a401d803e06c400f8ba30062007403780dd18460cec1958079019a303434283a70d85007e0048ba3003a308c00f825f066200dc60683890119007e06f8016803b005c00e801f01be131200fc017067a0fbc196807907ba307c1be8295160e012c058815c803b005c00a8239067a0fbc583807906fa307a00bcb55002e2a9400e820d184600e41478c26803b038c00b8aa5002a00741a08c22803b2d5400b8aa5025200bc1958c0d1c2a17a4347833f07ce309a00bc34301c60d24183401580de0c1c0048c0506620d1c1658389006d003e0ce81ef17a9002600b800f0012007c00e820d002a04140cc8555004d007600f801d002e003c004850100460cf417b83651846081c06580e08047003c1a38074803f003c00b86b7003a0cec203401d802e003c004801d034a01741b3401d81fa00ac00480e6802f03f435b8009092a0a0400b801d0d6e002424a8281002e039c030401780120ee43794015868238ca007c00f0692145c1a6800f802a003c00480390562013200ac00f001201741a3802b034a03ea007c009002a003c02e4015892a03f428b83a30146002401180bd002a14541dc85bb094600cc0648049061e019a00ac0090ca9003e35086f280131adc57382390012132435081110fed00260758d5700120cec08c4009801e16ec0048014801f008c35b84c9007a2b9c00487f91aae03f428a8b95002e15cc04c800f1bd2027413c80a90052070c2648515018602e466540099aae03f435b8ae7007a13246f487f905fa174c1728cb306060ee40bf8177172a005c00f85730bfa33fc1498331171a0cec26480eb0d6e00240f285010b5e00d407882cd0d1a1a3c247862b062e0b1c237802c81e31a042aa8aa70696303a013c3e3004d03ae264857d09ca14542dd80eb002b0d4407e83d1017e1194275801481d7065c08283e3020a0f941b14015802a03aa004c11500120e140898d5709920cec6018ab50afa032c05f4009804603f4264811505ee325c0898ae70382046c1b28b1314de067c58280f10afa11fc57d82eb08620abc2b682c907ee2e3459680ff166e147c31f86190cba0024112411b812a02aa08ac11315ce132408a8239166904562648c2302262b3406584c9184615f405f41138692355a04ec1590139040e29781028223367c6bc4085810a0172084c3b10649040e26c82d6820301bc1b940118a9a004400f81c503ae176a067c19d0cda0a3c59f4077866e0d246e84061868e00aa02ec06100ba095403b82b90fe101c6172806d010e0b0c038405d80c201dc15c805c80ef0aec030c6f300c2066417182bd0f8101860cc86f305ca0b7435d8061057a1f7a030c1990a6e04042e382bd084a01dc3ed8625019e018207ec3bb01f904060c9819500ed03f60a1851681f7128c1d980c8804b18442fd401b85e2212a005c00b0049006600d801880c7006c031404980160122074c01b01d10086005802081ef002c0f340f5801607aa079c00b05e503c600d836e8143006c05040ef8016280a076c01b02f1039e005815a81c3002c259408b8016022a06fc00b0dbd036e00584ac81b3002c3f340d78016348a069c00b0491010600d80408193002c153404b8016012a063c00b0739030e00d80f0817f002c64040bd8016271205dc00b150102e600d851a816f002c4ea40b58016388a056c00b1b9d02ae00580ac8153002c0d640a780161db204fc00b0f01024e00587648123002c3ba408f80161e5a043c00b0f1d0206005879080ff002c3b8407b80161e1a03bc00b0ebd01c6005876080db002c3ca406b80161daa02ec00b0edd016e005878c80b3002c3df405580161d72029c00b0f25011e0058766806f002c1e1401b8016006a00ac2b50651002e01b8015010e002c0358cc1017601162b482bd031900de00a806b02a100ae0158037008e017428b8045008f00dc023805500a60e0401587cb0986186a02ac0790a2e355c63a836d03fa0d34561404780a600dc01581dd179100de28b805500f200dc03887cb00b20f9453d403780b200ac28b8b41008e0c5402d8037007208ec3e38e0905a60dfa02dc05900562d04023806b03d20c543e382390bf501663e5851700b2016c0158bc9008b011402a405980b2016e11c816300b601e40d8800305f2186a02dc5b30216098428b803903622f2c00185fb00da100402d8bc280db33341ff843080b7) (ReplayFast.packedGroup 5 0x23a002c00500da01341d884e113d60adc04882e3010d00161e882e3002e211c00d801900860edc0d180310cee00dc28485030042001416e883e800b17042af83a100090086018867d0d2e008201bc0310cfa1a5c29b80210cf21a5433d86a30b82155c2c8857a806301f4021401b8036010a00cc04304ca210200bc1a30766029412285cb0cf21a540b780170032025416e88b6803313842128288802f014c02582b705ba01a2009c2e5119500461a080310731002e005801901be0b8c1f2801707d2055c1a480130c7a0fac1728011002e05cc10f8037007e0c1406580f4806f004400583f880331bcc00880030016087a008c0170022002c045807900be0172008c2ed002e0f941f48239020a055c04983d907d60044001803705760aac15e804700821aec3ff803d003209743f9404185ca1bcc03f809c806f007417280410de5007601b805910660974154805511a2006446e401180ae0bb41d182390006004c2ba8011003a043402a807f00320b7403b401d8aea000c15d82bd0a6e011c17f87cd1bca18d40e181d300c500462ba8cff01f20d441d182390006042c02e801d038601940c880a90146004416e80e9012e0af429b87cd05fe011a04bc575061602ac471814d0bea337433486791a9a35cc488409387ca005c17180930de6027411c80ed00320744091409385c6002c045c0790de501fe16887f680eb1b5c56a406b851e09aa02ac2b906d1011e023807f05ca02fa023c06b00ea0ec402a8097008d0156045805505ba36f4049409785fa02fa045c07500d60ba403f82e301160b7c04980838abe042203cc003043901de051810d00ee0aa4352884c80ef16ac415405f84660312020c09500321fda016c0d50059009611e80a28007000c012834906860d3420880e5011a0f8c2aa84428007017c0208025069200041a18003066e0d341c28c5f00ee08ec04b813680ef01e420881570f8e0794001820f05ce15fc05183e507c60a4c05d817d12c10106012834906861f1c0128349008208ec1078079009f0b9c04e40418692325c03c807701390096020834906860d3411c86830472013c01240418692017c0418337008a010405a82e301b500960d880031792009405c81dc817708e40008337069a0d1418a8411064e110c1c2851d18be19042ee828703e6387205cc1630441002e1a68347001502c601a82a48037138400a40098012006a010c009004102b600481ba8157002407940a780120c8a051c00901b1027600480d6808b002402240998012031a04ac0090175023600480ac80eb0024053406f80122022034c0091179019e004882880c300243e840538012)) (q (ReplayFast.packedGroup 4 0xc402880278182009a015c02f002900262678031004d000600080d302920294004401f805600640e380bf003e00fc05782430c4619fc03e8464805f08e401a802e80570064379802b0fed006603c8018800b017c0024041847a017201fc23d013900f611e8e0c807708f4042403794520012018cd17000900ae0e7800480430f8c058401b87c20f5418c833b063601cc031841d066500660f980178de20b8c01080170de2006c00c80b705ba20d42af810901590086378801b05c620e200cc0190d75006e00c801b0042222c097805b015a229c2e4809a80430b74378401b815a1bc400b80990036089c16e816d110d006e05684e100f60d4c16e809e8033005c1728620802f1af417186bd015a011c3ef83b705ba0b9431a401385ca011c0098067007a0ecc16e82e300de36f40304013808e097400a802b09c2045c17187d4800b06e400b8013010e01a42e4800505d20b84420812b0041005e0dc88bb00270b740098018800b005c002401980321fb2009c0310026006600c801b000900c617180210062157c07b80370212210a01bc0210062020c11380808063013402482e31b7e010a010c8b71166006415b88b0800b0014468401b85ca0f4200bc019002e001446082650075006600282e505c6212416e88b9025e19ac00bc00500e2) (q (ReplayFast.packedGroup 3 0x7c0048001002603dc10f823305ba001c0e081c304720b940448b8d10a60af4010801d004a0754050835107ce0f8c0ab806307460c2c04b8da3002d001e004801f05ca087c16e8001002600540ea81c10472003401582bd0076009c003801b811a00ca003c363072a001c14c810700520fcc18081030539001e0358007050601d200bc2bd01ee0a3c0878db310d9005601e80250059003600f800900020b9401a802503ae075400d4001803e0b94004821f04720b7401b82330062009c022803500460002004c015003e0b9400b83f9046601446fa8089001a0b040044015807e010400a802f073100fe00b83f90466) (ReplayFast.packedGroup 2 0x200e400580030002001c053800500260af4000823906820d1c00d400780020d0400780cf068e0ddc142400380020d340058007000608e400080a700020d041a3804f0f8d001e00080390002000c0598347050a034405f4003800200e400840018016007c17180030032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19016 : (runProg 6 (evenMask 217) (s19016,get4 s19016 0) p19016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s19016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4991 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z984 28),Z6559,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2326,(R Z7527 u88 88),Z2326,Z2326⟩,Z3465⟩,⟨⟨(R u100 Z174 100),(R Z5243 u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6748,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R u49 Z2548 49),Z3763⟩,⟨⟨(R u65 Z447 65),(R Z5832 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1648 94),(R Z6952 u88 88),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2859,Z4210⟩,⟨⟨(R u79 Z748 79),Z6136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1941 38),Z7157,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u94 Z3210 94),Z4772⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5035 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z6600,Z1023,Z1023⟩,⟨(R u38 Z2362 38),(R Z7563 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3536⟩,⟨⟨Z244,Z5306,Z244,Z244⟩,⟨(R Z1392 u92 92),(R Z6802 u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2622 113),Z3854⟩,⟨⟨(R u79 Z555 79),Z5890,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),(R Z7014 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2921 49),Z4472⟩,⟨⟨(R u15 Z766 15),Z6199,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2029,(R Z7212 u88 88),Z2029,Z2029⟩,(R u127 Z3251 127),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z6660,Z1139,Z1139⟩,⟨(R Z2475 u44 44),Z7740,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3633⟩,⟨⟨(R u79 Z343 79),Z5463,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1412 28),Z6866,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u100 Z2683 100),Z4004⟩,⟨⟨(R u79 Z658 79),Z6016,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7046,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3018,(R Z4634 u112 112)⟩,⟨⟨(R u86 Z902 86),Z6272,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z2075 100),(R Z7270 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u63 Z3267 63),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5179 u107 107) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z6713,Z1200,Z1200⟩,⟨(R u113 Z2531 113),(R Z7792 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3701⟩,⟨⟨Z394,(R Z5661 u124 124),Z394,Z394⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6899 u118 118),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u38 Z2767 38),(R Z4078 u76 76)⟩,⟨⟨(R u94 Z716 94),Z6068,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1925 38),Z7129,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z3140 63),(R Z4736 u76 76)⟩,⟨⟨Z967,(R Z6399 u88 88),Z967,Z967⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7355,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3328,(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4999 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z988 28),Z6567,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2342,(R Z7532 u88 88),Z2342,Z2342⟩,Z3491⟩,⟨⟨(R Z188 u76 76),(R Z5256 u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1298 26),Z6757,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2569 113),Z3793⟩,⟨⟨Z455,(R (R Z5853 u107 107) u112 112),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6958 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2872,Z4318⟩,⟨⟨(R u79 Z753 79),Z6147,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z7172 u118 118),Z1977,Z1977⟩,(R u94 Z3222 94),Z4781⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5051 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),Z6620,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2371 u42 42),Z7588,(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3585⟩,⟨⟨(R u86 Z285 86),(R Z5310 u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z6808,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R u113 Z2635 113),Z3868⟩,⟨⟨(R u28 Z579 28),Z5959,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u100 Z1845 100),(R Z7020 u118 118),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2947 113),Z4524⟩,⟨⟨(R u79 Z787 79),Z6220,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2034 38),Z7223,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3255 127),(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5101,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1176 u88 88),Z6671,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2479 u44 44),(R Z7746 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3642⟩,⟨⟨Z353,(R (R Z5504 u112 112) u124 124),Z353,Z353⟩,⟨Z1447,(R Z6879 u118 118),Z1447,Z1447⟩,(R u100 Z2692 100),Z4020⟩,⟨⟨Z689,Z6027,Z689,Z689⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7067,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u63 Z3036 63),(R (R Z4678 u107 107) u112 112)⟩,⟨⟨Z939,Z6292,Z939,Z939⟩,⟨(R Z2107 u42 42),(R Z7276 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3272 63),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5186,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1204 u22 22),Z6723,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u113 Z2535 113),Z7812,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3733⟩,⟨⟨(R Z403 u88 88),(R Z5707 u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6909,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u63 Z2815 63),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z728 15),Z6087,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),(R Z7135 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3162 127),(R Z4743 u76 76)⟩,⟨⟨(R u28 Z972 28),Z6436,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7380,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3359,(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5007 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z6579,Z1000,Z1000⟩,⟨Z2347,(R Z7539 u88 88),Z2347,Z2347⟩,Z3500⟩,⟨⟨(R u1 Z206 1),Z5265,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1308 26),Z6763,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2593 u118 118),Z3810⟩,⟨⟨(R Z481 u42 42),(R (R Z5864 u112 112) u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6997,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2883,Z4424⟩,⟨⟨Z758,(R Z6163 u118 118),Z758,Z758⟩,⟨Z2004,Z7181,Z2004,Z2004⟩,(R u63 Z3237 63),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5055 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,Z6631,Z1075,Z1075⟩,⟨(R (R Z2398 u102 102) u112 112),Z7604,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3595⟩,⟨⟨(R u15 Z309 15),Z5443,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1404 28),Z6841,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2656,Z3878⟩,⟨⟨(R u15 Z622 15),Z5991,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7032 u118 118),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u113 Z2958 113),(R Z4538 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6232,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2044 38),Z7250,(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3259 127),(R Z4891 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5136 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R Z6696 u118 118),Z1181,Z1181⟩,⟨(R u49 Z2516 49),(R Z7752 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3651⟩,⟨⟨Z372,(R Z5508 u124 124),Z372,Z372⟩,⟨(R Z1471 u30 30),(R Z6883 u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u49 Z2707 49),(R Z4042 u124 124)⟩,⟨⟨(R Z696 u30 30),Z6036,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,(R Z7088 u88 88),Z1871,Z1871⟩,Z3073,(R (R Z4714 u112 112) u124 124)⟩,⟨⟨Z949,Z6348,Z949,Z949⟩,⟨(R Z2135 u107 107),(R Z7290 u118 118),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3294 127),(R Z4918 u76 76)⟩⟩,⟨⟨⟨Z149,(R Z5190 u124 124),Z149,Z149⟩,⟨Z1273,(R Z6729 u118 118),Z1273,Z1273⟩,⟨(R u113 Z2540 113),(R Z7817 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3742⟩,⟨⟨(R u1 Z414 1),Z5731,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6918 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2840 127),(R Z4110 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z6095 u118 118),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1933 38),Z7144,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3166 127),(R Z4750 u76 76)⟩,⟨⟨Z976,Z6539,Z976,Z976⟩,⟨(R u106 Z2181 106),Z7450,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3420,(R (R Z4964 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5011 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6591,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2352,(R (R Z7550 u88 88) u118 118),Z2352,Z2352⟩,Z3517⟩,⟨⟨(R u65 Z233 65),Z5289,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z6776,Z1382,Z1382⟩,(R u49 Z2597 49),Z3830⟩,⟨⟨Z512,(R (R Z5869 u112 112) u124 124),Z512,Z512⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7002,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R (R Z2909 u88 88) u118 118),(R Z4454 u112 112)⟩,⟨⟨(R u15 Z762 15),Z6172,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2024,(R Z7202 u88 88),Z2024,Z2024⟩,(R u63 Z3247 63),(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5069 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z6644,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7632 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3618⟩,⟨⟨(R u79 Z334 79),Z5453,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z6847,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,(R Z2672 u36 36),Z3882⟩,⟨⟨(R u79 Z646 79),Z6003,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1854 100),(R Z7036 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2986 u42 42),(R Z4546 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6256,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2055 u36 36),Z7256,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3263 127),(R Z4900 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5146 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,(R Z6704 u118 118),Z1190,Z1190⟩,⟨(R u113 Z2526 113),(R Z7766 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3686⟩,⟨⟨Z380,(R (R Z5648 u112 112) u124 124),Z380,Z380⟩,⟨(R u94 Z1482 94),Z6892,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u113 Z2743 113),(R Z4062 u76 76)⟩,⟨⟨(R u94 Z709 94),Z6052,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1919 u102 102),Z7100,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3124,(R Z4724 u124 124)⟩,⟨⟨Z961,(R Z6376 u88 88),Z961,Z961⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7313 u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3318,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5219,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1283 u90 90),Z6738,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2544 49),(R Z7830 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3759⟩,⟨⟨(R u65 Z437 65),(R (R Z5748 u112 112) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6930 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2849 127),(R Z4120 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6104,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1937 38),(R Z7150 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3198,(R Z4764 u112 112)⟩,⟨⟨Z980,Z6547,Z980,Z980⟩,⟨Z2300,(R (R Z7499 u88 88) u118 118),Z2300,Z2300⟩,Z3456,(R (R Z4987 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4994 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z985 28),Z6560,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2329,(R Z7528 u88 88),Z2329,Z2329⟩,Z3467⟩,⟨⟨(R u100 Z177 100),Z5244,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z6750 u88 88),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,(R u49 Z2549 49),Z3764⟩,⟨⟨(R u65 Z449 65),(R (R Z5833 u112 112) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6955 u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z2866,Z4242⟩,⟨⟨(R u79 Z749 79),Z6140,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1942 38),(R Z7168 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u94 Z3213 94),Z4773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),Z6604,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2363 38),(R (R Z7564 u88 88) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3542⟩,⟨⟨Z247,(R Z5307 u112 112),Z247,Z247⟩,⟨Z1393,(R Z6803 u88 88),Z1393,Z1393⟩,(R u113 Z2623 113),Z3860⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5918,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1789 u36 36),Z7015,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2932 49),(R Z4498 u112 112)⟩,⟨⟨(R u15 Z767 15),Z6200,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2030,(R (R Z7213 u88 88) u118 118),Z2030,Z2030⟩,(R u127 Z3252 127),Z4856⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5098 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z6663,Z1154,Z1154⟩,⟨(R Z2476 u44 44),Z7741,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3637⟩,⟨⟨(R u79 Z344 79),(R Z5484 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1413 28),(R Z6867 u118 118),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u100 Z2685 100),Z4006⟩,⟨⟨(R u79 Z659 79),Z6019,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7050,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z3024 63),(R Z4636 u112 112)⟩,⟨⟨(R u86 Z903 86),Z6280,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7272,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u63 Z3268 63),(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5181 u107 107) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z6715,Z1201,Z1201⟩,⟨(R u113 Z2532 113),Z7799,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3703⟩,⟨⟨(R Z400 u88 88),(R Z5700 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6900,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R Z2775 u22 22),(R Z4079 u76 76)⟩,⟨⟨(R u94 Z717 94),Z6075,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1926 38),Z7130,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3151 127),(R Z4738 u76 76)⟩,⟨⟨Z969,(R Z6400 u88 88),Z969,Z969⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7358,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3352,(R (R Z4935 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5000 u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z6572,Z989,Z989⟩,⟨Z2343,(R Z7535 u88 88),Z2343,Z2343⟩,Z3495⟩,⟨⟨Z194,Z5257,Z194,Z194⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6760,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R u113 Z2571 113),Z3794⟩,⟨⟨Z459,(R (R Z5857 u107 107) u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6970,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2875,Z4326⟩,⟨⟨(R u79 Z754 79),Z6148,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,(R Z7174 u88 88),Z1978,Z1978⟩,(R Z3224 u118 118),(R Z4782 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5052 u76 76) u112 112) u124 124),Z35,Z35⟩,⟨(R u86 Z1053 86),(R Z6623 u118 118),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2380 106),Z7590,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3587⟩,⟨⟨(R u86 Z287 86),Z5311,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6811,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u113 Z2636 113),Z3873⟩,⟨⟨(R Z587 u44 44),Z5960,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7021,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2952 113),(R Z4530 u107 107)⟩,⟨⟨(R u79 Z792 79),(R Z6227 u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,Z7224,Z2038,Z2038⟩,(R u127 Z3256 127),Z4880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5124,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),Z6691,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2509 49),Z7747,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3644⟩,⟨⟨Z365,(R Z5505 u112 112),Z365,Z365⟩,⟨(R Z1468 u30 30),Z6880,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R Z2695 u124 124),(R Z4034 u112 112)⟩,⟨⟨Z693,Z6028,Z693,Z693⟩,⟨(R u100 Z1863 100),Z7081,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u127 Z3057 127),(R (R Z4680 u107 107) u112 112)⟩,⟨⟨Z940,Z6316,Z940,Z940⟩,⟨(R Z2108 u42 42),Z7277,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3273 63),(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5187 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1205 u22 22),Z6724,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2536 113),(R Z7813 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3735⟩,⟨⟨(R Z404 u88 88),(R Z5728 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6910,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,(R u63 Z2826 63),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u15 Z730 15),Z6088,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),Z7136,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3163 127),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z973,(R Z6444 u118 118),Z973,Z973⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7381 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3395,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5008 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z6580,Z1006,Z1006⟩,⟨Z2348,(R (R Z7544 u88 88) u118 118),Z2348,Z2348⟩,Z3501⟩,⟨⟨(R u1 Z213 1),(R Z5266 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z6765 u88 88),Z1341,Z1341⟩,Z2594,Z3811⟩,⟨⟨(R u106 Z492 106),(R Z5865 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2884,Z4426⟩,⟨⟨(R u15 Z759 15),(R Z6164 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2006,Z7184,Z2006,Z2006⟩,(R u63 Z3238 63),Z4810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5056 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z6639,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2401,Z7614,Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u15 Z320 15),(R Z5450 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z6844,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,Z2669,Z3879⟩,⟨⟨(R u15 Z633 15),Z5992,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1851 100),Z7033,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2961,(R Z4540 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6236,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2045 38),Z7253,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3260 127),Z4895⟩⟩,⟨⟨⟨Z88,Z5143,Z88,Z88⟩,⟨Z1187,Z6699,Z1187,Z1187⟩,⟨(R u49 Z2517 49),Z7753,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3680⟩,⟨⟨Z375,(R Z5596 u124 124),Z375,Z375⟩,⟨(R u94 Z1478 94),(R Z6887 u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u49 Z2719 49),(R Z4044 u124 124)⟩,⟨⟨(R Z697 u30 30),Z6040,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1873 38),(R Z7092 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3082,(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z950,(R Z6363 u88 88),Z950,Z950⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7291,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u127 Z3299 127),(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨Z158,(R Z5192 u124 124),Z158,Z158⟩,⟨Z1274,Z6730,Z1274,Z1274⟩,⟨Z2541,Z7827,Z2541,Z2541⟩,Z3745⟩,⟨⟨(R u1 Z415 1),(R (R Z5739 u107 107) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6922,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2841 127),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u15 Z741 15),(R Z6096 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),Z7145,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3175,Z4751⟩,⟨⟨Z977,Z6540,Z977,Z977⟩,⟨(R u106 Z2187 106),Z7452,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3434,(R Z4965 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5032 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1019 u88 88),(R Z6595 u118 118),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z2356 38),(R Z7551 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3519⟩,⟨⟨(R u65 Z237 65),(R (R Z5299 u107 107) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R Z6777 u118 118),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2598 49),Z3831⟩,⟨⟨(R u15 Z519 15),(R Z5870 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z7009,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R Z2910 u88 88),Z4458⟩,⟨⟨(R u15 Z763 15),(R Z6180 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2025,(R Z7205 u88 88),Z2025,Z2025⟩,(R u127 Z3248 127),Z4846⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5071 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z6647 u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7734,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3619⟩,⟨⟨(R u79 Z335 79),(R Z5460 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z6856,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R Z2673 u36 36),Z3883⟩,⟨⟨(R u79 Z648 79),Z6007,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7037,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u106 Z2997 106),(R Z4548 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6260,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z2062 100),Z7265,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3264,(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5168 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,Z6707,Z1191,Z1191⟩,⟨(R u113 Z2528 113),Z7767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3690⟩,⟨⟨Z383,(R Z5650 u124 124),Z383,Z383⟩,⟨Z1499,Z6893,Z1499,Z1499⟩,(R u113 Z2744 113),(R Z4072 u76 76)⟩,⟨⟨(R u94 Z711 94),Z6063,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1920 u102 102),Z7104,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3125 63),(R Z4732 u124 124)⟩,⟨⟨Z964,(R Z6379 u88 88),Z964,Z964⟩,⟨(R u106 Z2169 106),(R Z7316 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3319,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5220 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1285 u90 90),Z6741,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2545 49),(R Z7832 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3760⟩,⟨⟨(R u65 Z440 65),(R Z5750 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6943,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2850 127),Z4148⟩,⟨⟨(R u79 Z745 79),Z6108,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1938 38),Z7154,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R Z3200 u30 30),Z4765⟩,⟨⟨(R u28 Z981 28),Z6548,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2302,(R Z7500 u88 88),Z2302,Z2302⟩,Z3458,(R Z4988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4997 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z6563 u118 118),Z986,Z986⟩,⟨Z2330,(R (R Z7529 u88 88) u118 118),Z2330,Z2330⟩,Z3488⟩,⟨⟨Z179,(R Z5245 u124 124),Z179,Z179⟩,⟨(R u26 Z1296 26),Z6751,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2550 49),Z3765⟩,⟨⟨(R u65 Z450 65),(R Z5835 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6956 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2870,(R Z4246 u124 124)⟩,⟨⟨(R u79 Z750 79),Z6143,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1943 38),(R Z7170 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u94 Z3216 94),Z4776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5047 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),Z6615,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2364,(R Z7565 u88 88),Z2364,Z2364⟩,Z3546⟩,⟨⟨(R u38 Z262 38),(R (R Z5308 u112 112) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R (R Z6804 u88 88) u118 118),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R u113 Z2624 113),Z3861⟩,⟨⟨Z567,(R Z5947 u118 118),Z567,Z567⟩,⟨(R u100 Z1797 100),Z7018,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2943 113),(R Z4508 u124 124)⟩,⟨⟨(R u15 Z768 15),Z6207,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z2032 38),(R Z7214 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3253 127),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R Z6667 u118 118),Z1155,Z1155⟩,⟨(R Z2477 u44 44),Z7744,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3639⟩,⟨⟨(R u79 Z346 79),(R Z5486 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1414 28),Z6868,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2686,Z4008⟩,⟨⟨(R u79 Z660 79),(R Z6023 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1860 100),(R Z7051 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u63 Z3025 63),Z4638⟩,⟨⟨(R Z914 u90 90),Z6284,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2104 u42 42),Z7274,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3269 63),(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5183 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,(R Z6717 u88 88),Z1202,Z1202⟩,⟨(R u113 Z2533 113),Z7800,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3719⟩,⟨⟨Z401,(R (R Z5703 u112 112) u124 124),Z401,Z401⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6904,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2806,(R Z4080 u76 76)⟩,⟨⟨Z719,Z6076,Z719,Z719⟩,⟨(R u38 Z1927 38),Z7133,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3152 127),(R Z4739 u76 76)⟩,⟨⟨Z970,Z6416,Z970,Z970⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7359,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3355,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5001 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z990 28),Z6575,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2344,(R (R Z7537 u88 88) u118 118),Z2344,Z2344⟩,Z3496⟩,⟨⟨(R u1 Z195 1),Z5260,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u26 Z1303 26) 28),Z6761,(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,(R u113 Z2576 113),Z3799⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6993,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2878,(R Z4362 u124 124)⟩,⟨⟨(R u79 Z755 79),Z6155,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,Z7175,Z2001,Z2001⟩,(R u63 Z3232 63),Z4783⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5053 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R Z6624 u118 118),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2381 106),Z7594,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3589⟩,⟨⟨(R Z295 u102 102),(R Z5312 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u28 Z1400 28),Z6817,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2645,Z3874⟩,⟨⟨Z618,Z5968,Z618,Z618⟩,⟨(R u100 Z1847 100),Z7024,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2953 113),Z4534⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6228 u118 118),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2039,Z7226,Z2039,Z2039⟩,(R u127 Z3257 127),(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5125 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1179 u88 88),Z6692,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2511 49),Z7750,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3647⟩,⟨⟨Z366,(R Z5506 u124 124),Z366,Z366⟩,⟨(R Z1469 u30 30),(R Z6881 u118 118),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2700,(R Z4036 u112 112)⟩,⟨⟨(R Z694 u30 30),Z6031,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7082 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u127 Z3062 127),(R Z4704 u124 124)⟩,⟨⟨Z941,Z6336,Z941,Z941⟩,⟨(R u106 Z2115 106),(R Z7288 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3274 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5188 u112 112) u124 124),Z139,Z139⟩,⟨Z1235,Z6727,Z1235,Z1235⟩,⟨(R u113 Z2537 113),(R Z7815 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3738⟩,⟨⟨(R Z405 u88 88),Z5729,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6915 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2834 127),(R Z4104 u76 76)⟩,⟨⟨(R u15 Z731 15),Z6091,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),Z7138,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3164 127),(R Z4748 u76 76)⟩,⟨⟨Z974,Z6535,Z974,Z974⟩,⟨(R u106 Z2179 106),(R Z7395 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3397,(R (R Z4962 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5009 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1012,Z6587,Z1012,Z1012⟩,⟨(R u38 Z2350 38),(R Z7548 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3505⟩,⟨⟨(R u65 Z227 65),Z5267,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1343 28),Z6769,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u49 Z2595 49),Z3823⟩,⟨⟨(R u106 Z503 106),Z5867,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1712,(R Z6999 u118 118),Z1712,Z1712⟩,(R (R Z2907 u88 88) u118 118),Z4440⟩,⟨⟨(R u15 Z760 15),Z6167,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,Z7185,Z2007,Z2007⟩,(R u63 Z3239 63),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5061,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1108 86),Z6640,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7617,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3613⟩,⟨⟨(R u79 Z328 79),Z5451,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z6845,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,(R Z2670 u36 36),Z3880⟩,⟨⟨(R u15 Z634 15),Z5995,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7034 u118 118),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2965,Z4542⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6240 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2046 38),Z7254,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3261 127),(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5144 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1188,Z6700,Z1188,Z1188⟩,⟨(R u49 Z2524 49),Z7763,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩,⟨⟨Z377,Z5605,Z377,Z377⟩,⟨(R u94 Z1479 94),Z6888,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2738 113),Z4048⟩,⟨⟨(R u94 Z703 94),Z6044,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1911,(R (R Z7093 u88 88) u118 118),Z1911,Z1911⟩,(R u28 Z3086 28),(R Z4718 u112 112)⟩,⟨⟨Z951,(R Z6364 u88 88),Z951,Z951⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7292 u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R (R Z3316 u112 112) u124 124),(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z162,Z5211,Z162,Z162⟩,⟨Z1277,Z6731,Z1277,Z1277⟩,⟨(R u49 Z2542 49),(R Z7828 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3756⟩,⟨⟨(R u1 Z426 1),(R Z5745 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6925,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2846 127),(R (R Z4115 u76 76) u124 124)⟩,⟨⟨(R u79 Z742 79),Z6099,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1935 38),Z7148,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3177,Z4753⟩,⟨⟨(R u28 Z978 28),Z6543,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2214 u44 44),(R Z7491 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3451,(R Z4979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5033 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z6596 u118 118),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u38 Z2357 38),(R Z7561 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3521⟩,⟨⟨(R u65 Z238 65),(R Z5303 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1389 u92 92),(R Z6796 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2610 49),Z3832⟩,⟨⟨(R u15 Z531 15),(R (R Z5871 u112 112) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1786 u36 36),Z7012,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2911 u88 88) u118 118),(R Z4464 u124 124)⟩,⟨⟨(R u15 Z764 15),Z6195,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2027,(R Z7208 u88 88),Z2027,Z2027⟩,(R u127 Z3249 127),(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z6648 u118 118),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3620⟩,⟨⟨(R u79 Z340 79),Z5461,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z6861 u118 118),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R u100 Z2679 100),Z3980⟩,⟨⟨(R u79 Z656 79),Z6008,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1856 100),(R Z7039 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u106 Z3008 106),Z4550⟩,⟨⟨Z864,Z6264,Z864,Z864⟩,⟨(R u100 Z2063 100),Z7268,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3265 63),Z4902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5169,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R Z6711 u118 118),Z1192,Z1192⟩,⟨(R u113 Z2529 113),(R Z7768 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3697⟩,⟨⟨Z390,(R Z5652 u124 124),Z390,Z390⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6894,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R u113 Z2745 113),(R Z4076 u76 76)⟩,⟨⟨(R u94 Z714 94),Z6064,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1922 u102 102),(R Z7105 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3127 63),(R Z4733 u76 76)⟩,⟨⟨Z965,(R Z6388 u88 88),Z965,Z965⟩,⟨(R u106 Z2171 106),(R Z7317 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3320,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5221,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1286 u90 90),(R Z6746 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2546 49),(R Z7849 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3761⟩,⟨⟨(R u65 Z441 65),(R Z5752 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R Z6949 u88 88),Z1606,Z1606⟩,(R u127 Z2852 127),(R Z4184 u124 124)⟩,⟨⟨(R u79 Z746 79),Z6131,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1939 38),Z7155,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R Z3201 u30 30),(R Z4766 u124 124)⟩,⟨⟨Z982,Z6555,Z982,Z982⟩,⟨Z2314,(R Z7523 u88 88),Z2314,Z2314⟩,Z3460,(R (R Z4989 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4998 u76 76) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z987 28),(R Z6564 u118 118),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2341,(R Z7530 u88 88),Z2341,Z2341⟩,Z3489⟩,⟨⟨(R u100 Z186 100),(R Z5254 u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1297 26),Z6754,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2551 49),Z3774⟩,⟨⟨(R u65 Z452 65),(R Z5837 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6957 u88 88) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2871,(R Z4248 u124 124)⟩,⟨⟨(R u79 Z751 79),Z6144,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),Z7171,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u94 Z3219 94),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5050 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1051 86),Z6616,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2368 38),(R (R Z7566 u88 88) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3547⟩,⟨⟨(R u86 Z276 86),(R Z5309 u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z6805 u88 88),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R u113 Z2633 113),Z3866⟩,⟨⟨Z576,Z5956,Z576,Z576⟩,⟨(R Z1817 u107 107),Z7019,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u113 Z2946 113),Z4522⟩,⟨⟨(R u79 Z786 79),Z6212,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2033 38),Z7220,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3254 127),Z4878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5100 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R Z6668 u118 118),Z1168,Z1168⟩,⟨Z2478,Z7745,Z2478,Z2478⟩,Z3641⟩,⟨⟨Z349,(R Z5503 u112 112),Z349,Z349⟩,⟨(R u28 Z1419 28),Z6878,(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u100 Z2689 100),Z4018⟩,⟨⟨Z671,(R Z6024 u118 118),Z671,Z671⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7052,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u63 Z3031 63),(R Z4644 u124 124)⟩,⟨⟨Z917,(R Z6288 u118 118),Z917,Z917⟩,⟨(R Z2105 u42 42),Z7275,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3270 63),(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5185 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1203 u22 22),Z6721,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u113 Z2534 113),(R Z7801 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3724⟩,⟨⟨(R Z402 u88 88),(R Z5705 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u94 Z1542 94),Z6907,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u63 Z2814 63),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z726 15),Z6080,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1928 38),Z7134,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3153 127),(R Z4740 u76 76)⟩,⟨⟨Z971,Z6423,Z971,Z971⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7360 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3357,(R Z4953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5004 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z6576,Z999,Z999⟩,⟨Z2345,(R Z7538 u88 88),Z2345,Z2345⟩,Z3498⟩,⟨⟨(R u1 Z200 1),(R Z5264 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z6762 u118 118),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,(R u113 Z2577 113),Z3800⟩,⟨⟨(R u26 Z471 26),(R (R Z5859 u107 107) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2880,(R Z4364 u124 124)⟩,⟨⟨(R u79 Z757 79),Z6156,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,Z7178,Z2002,Z2002⟩,(R u63 Z3235 63),Z4802⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5054 u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z6627,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2384,Z7596,Z2384,Z2384⟩,Z3591⟩,⟨⟨(R u15 Z308 15),(R Z5441 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1401 28),Z6840,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2647,Z3875⟩,⟨⟨(R u15 Z621 15),(R Z5976 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1848 100),Z7031,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2956 113),Z4536⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6231,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2040,Z7249,Z2040,Z2040⟩,(R u127 Z3258 127),(R (R Z4890 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5127,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1180 u88 88),(R Z6695 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2515 49),Z7751,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3649⟩,⟨⟨Z369,Z5507,Z369,Z369⟩,⟨(R Z1470 u30 30),Z6882,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u49 Z2706 49),Z4038⟩,⟨⟨(R Z695 u30 30),Z6032,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1867 100),(R Z7085 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z3068 u107 107) u124 124),(R Z4712 u112 112)⟩,⟨⟨Z948,(R Z6344 u118 118),Z948,Z948⟩,⟨(R u106 Z2116 106),Z7289,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3292 127),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5189 u112 112),Z141,Z141⟩,⟨(R u26 Z1236 26),Z6728,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2538 113),Z7816,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3739⟩,⟨⟨Z406,(R Z5730 u124 124),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6916,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2837 127),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u15 Z732 15),Z6092,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R Z7143 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3165 127),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u28 Z975 28),Z6536,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u106 Z2180 106),Z7446,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3417,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5010 u76 76) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6588,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2351,(R Z7549 u88 88),Z2351,Z2351⟩,Z3506⟩,⟨⟨(R u65 Z232 65),(R Z5288 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,Z6775,Z1381,Z1381⟩,(R u49 Z2596 49),Z3829⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5868 u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7000,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R (R Z2908 u88 88) u118 118),(R Z4448 u107 107)⟩,⟨⟨(R u15 Z761 15),Z6168,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z7187,Z2016,Z2016⟩,(R u63 Z3244 63),Z4812⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z6643,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3614⟩,⟨⟨(R u79 Z331 79),(R Z5452 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z6846 u118 118),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R Z2671 u36 36),Z3881⟩,⟨⟨(R u79 Z645 79),Z5996,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7035,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u26 Z2978 26),Z4544⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6244,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2050,(R Z7255 u118 118),Z2050,Z2050⟩,(R u127 Z3262 127),(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5145,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1189,(R Z6703 u118 118),Z1189,Z1189⟩,⟨(R u113 Z2525 113),(R Z7764 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3684⟩,⟨⟨Z378,(R Z5606 u124 124),Z378,Z378⟩,⟨(R u94 Z1480 94),Z6891,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2739 113),(R Z4052 u76 76)⟩,⟨⟨(R u94 Z705 94),(R Z6048 u88 88),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1918 u102 102),(R Z7094 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z3092 u44 44),(R Z4722 u124 124)⟩,⟨⟨Z952,(R Z6368 u88 88),Z952,Z952⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7310 u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3317,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5218 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1282 u90 90),Z6735,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2543 49),Z7829,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3758⟩,⟨⟨(R u65 Z434 65),(R Z5747 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6929,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2847 127),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z743 79),Z6100,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1936 38),Z7149,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3194,Z4757⟩,⟨⟨(R u28 Z979 28),Z6544,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2295,(R Z7494 u88 88),Z2295,Z2295⟩,Z3452,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5034 u76 76) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6599,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2358,(R (R Z7562 u88 88) u118 118),Z2358,Z2358⟩,Z3525⟩,⟨⟨(R u65 Z239 65),Z5304,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1390 u92 92),(R Z6799 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2621 113),Z3847⟩,⟨⟨(R u79 Z550 79),(R Z5872 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1787 u36 36),Z7013,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2920 49),Z4470⟩,⟨⟨(R u15 Z765 15),Z6196,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2028,(R Z7211 u88 88),Z2028,Z2028⟩,(R u127 Z3250 127),Z4851⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5090,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,Z6651,Z1130,Z1130⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7739 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3632⟩,⟨⟨(R u79 Z341 79),(R Z5462 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1411 28),Z6865,(R u28 Z1411 28),(R u28 Z1411 28)⟩,Z2680,Z3998⟩,⟨⟨(R u79 Z657 79),Z6015,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1857 100),Z7043,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z3013 u90 90) u124 124),Z4552⟩,⟨⟨(R Z887 u22 22),Z6268,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2066,Z7269,Z2066,Z2066⟩,(R u63 Z3266 63),(R Z4903 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5170 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R Z6712 u118 118),Z1199,Z1199⟩,⟨(R u113 Z2530 113),(R Z7780 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3699⟩,⟨⟨Z392,Z5655,Z392,Z392⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6898,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R Z2750 u118 118),(R Z4077 u76 76)⟩,⟨⟨Z715,Z6067,Z715,Z715⟩,⟨Z1923,Z7128,Z1923,Z1923⟩,(R u63 Z3128 63),(R Z4734 u76 76)⟩,⟨⟨Z966,(R (R Z6396 u88 88) u118 118),Z966,Z966⟩,⟨(R u106 Z2172 106),(R (R Z7318 u88 88) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3324,(R (R Z4933 u76 76) u112 112)⟩⟩,⟨⟨⟨Z173,Z5236,Z173,Z173⟩,⟨(R u28 (R u26 Z1290 26) 28),Z6747,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u49 Z2547 49),(R Z7852 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3762⟩,⟨⟨(R u65 Z446 65),(R (R Z5824 u107 107) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u30 30),(R Z6951 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2855,Z4194⟩,⟨⟨(R u79 Z747 79),Z6132,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1940 38),(R Z7156 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R Z3203 u30 30),Z4769⟩,⟨⟨Z983,Z6556,Z983,Z983⟩,⟨Z2319,(R Z7524 u88 88),Z2319,Z2319⟩,Z3463,(R Z4990 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19016 ok19016)
