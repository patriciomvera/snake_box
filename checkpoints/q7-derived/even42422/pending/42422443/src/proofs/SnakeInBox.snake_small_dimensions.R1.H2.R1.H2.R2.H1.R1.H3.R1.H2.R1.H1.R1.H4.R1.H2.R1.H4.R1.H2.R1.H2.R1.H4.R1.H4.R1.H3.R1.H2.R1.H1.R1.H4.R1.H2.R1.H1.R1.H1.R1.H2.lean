import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s20848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 1098976173398679602) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045589) (lf 936849882931986480) (lf 64327672045589) (lf 64327672045589)) (lf 141303956283577)) (node (node (lf 2885787659) (lf 136349911810076) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 1098953083654111240) (lf 33538124898341) (lf 33538124898341)) (node (lf 139103322218715) (lf 990906274479308880) (lf 139103322218715) (lf 139103322218715)) (lf 2105593)) (node (node (lf 79724190736521) (lf 117660227125306) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 8560027921910960783380) (lf 100617327796375) (lf 100617327796375)) (lf 16040927463) (lf 3522871)) (node (node (lf 10268893333) (lf 738665112055087112) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 909817291930681380) (lf 1663051) (lf 1663051)) (lf 62129454063665) (lf 3457393))) (node (node (node (lf 1409359877) (lf 7895981166252251250712) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 990902975072010314) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 14430134471) (lf 108858899480624) (lf 14430134471) (lf 14430134471)) (lf 16846250203)) (node (node (lf 24740957921293) (lf 7600878308063751618604) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 9003001974662858768392) (lf 95119232770189) (lf 95119232770189)) (lf 1827035) (lf 3326221)) (node (node (lf 5570453523) (lf 138552693194836) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949019) (lf 1044916484390125588) (lf 67623924949019) (lf 67623924949019)) (lf 16175145189) (lf 3342661)) (node (node (lf 10537361547) (lf 801717705861644300) (lf 10537361547) (lf 10537361547)) (node (lf 131405666967755) (lf 765703200144965670) (lf 131405666967755) (lf 131405666967755)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (node (lf 15637733541) (lf 127550597431391) (lf 15637733541) (lf 15637733541)) (node (lf 16711852185) (lf 1099005860212703280) (lf 16711852185) (lf 16711852185)) (lf 141304224719069)) (node (node (lf 3154255887) (lf 9298122878036193493036) (lf 3154255887) (lf 3154255887)) (node (lf 96218677297294) (lf 765688905688498188) (lf 96218677297294) (lf 96218677297294)) (lf 942181) (lf 3473695)) (node (node (lf 10182981046450943836164) (lf 119860995244116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1507488) (lf 990873289130475540) (lf 1507488) (lf 1507488)) (lf 62129722712109) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 945837291984273428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1513271052884099088) (lf 7674737338654227218470) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139104664576213) (lf 8855121781696298680336))) (node (node (node (lf 13745036271621) (lf 9150359765465805717532) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380184383498) (lf 7748371176069194350600) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8191345281055680184474) (lf 990900775847247932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 9346855575561) (lf 131953073193006) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 828739304498331660) (lf 102816619585683) (lf 102816619585683)) (lf 7047258149) (lf 3309867)) (node (node (lf 5838921751) (lf 8265096221399022469198) (lf 5838921751) (lf 5838921751)) (node (lf 1468229559387742214) (lf 1044925280483147812) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040943823) (lf 3514795)) (node (node (lf 221207) (lf 936842187357421610) (lf 221207) (lf 221207)) (node (lf 120410819158163) (lf 1044928579018129450) (lf 120410819158163) (lf 120410819158163)) (lf 16577880279) (lf 102264245534736)))) (node (node (node (node (lf 155655) (lf 8855391997673941401616) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 114355585286204) (lf 6509830161) (lf 6509830161)) (node (lf 14295916693) (lf 1098979471933243440) (lf 14295916693) (lf 14295916693)) (lf 9445854497302812360888)) (node (node (lf 5033385995) (lf 95669054717996) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723179) (lf 891787497708158984) (lf 59927477723179) (lf 59927477723179)) (node (lf 139103322218653) (lf 9003002015344788996178) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 114909770817677) (lf 1687630) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107986675685179542) (lf 9002758786880050085908) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16577781927) (lf 3391803)) (node (node (lf 10268876937) (lf 891787499385962504) (lf 10268876937) (lf 10268876937)) (node (lf 129207314800843) (lf 936838889694953508) (lf 129207314800843) (lf 129207314800843)) (lf 140753663541480) (lf 3178869))) (node (node (node (lf 106501) (lf 6715398552731947221016) (lf 106501) (lf 106501)) (node (lf 125355869642884) (lf 945870277333106768) (lf 125355869642884) (lf 125355869642884)) (node (lf 9076798001593970114710) (lf 990906273405468720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084845)) (node (node (lf 95117487743115) (lf 113261241024556) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 7674512144379207122956) (lf 1433647) (lf 1433647)) (lf 12987084341976450695248) (lf 3195157)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 909808493555843092) (lf 102816351084699) (lf 102816351084699)) (lf 7449976939) (lf 3260743)) (node (node (lf 14698111123) (lf 936825694683004940) (lf 14698111123) (lf 14698111123)) (node (lf 8781650092566125297862) (lf 891803990382477350) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880275) (lf 3359103))) (node (node (node (lf 9597689991) (lf 113259898847256) (lf 9597689991) (lf 9597689991)) (node (lf 12416491657) (lf 630578718649188360) (lf 12416491657) (lf 12416491657)) (node (lf 1117015867253227672) (lf 945853783786094642) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105000128732)) (node (node (lf 5301985295) (lf 9298167914032467279916) (lf 5301985295) (lf 5301985295)) (node (lf 26941189365777) (lf 765688909715030028) (lf 26941189365777) (lf 26941189365777)) (lf 1594336947366314084) (lf 3195173)) (node (node (lf 117108525670533) (lf 123159664394326) (lf 117108525670533) (lf 117108525670533)) (node (lf 17181376672) (lf 1098959680724369428) (lf 17181376672) (lf 17181376672)) (lf 13429734148749317144620) (lf 3359063)) (node (node (lf 88521223348365) (lf 1098959680724262932) (lf 88521223348365) (lf 88521223348365)) (node (lf 16175079633) (lf 1098969576329019430) (lf 16175079633) (lf 16175079633)) (lf 1135043461982863588) (lf 8855139796094808195088))) (node (node (node (lf 1188963496839159812) (lf 102265050841116) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 102815948431499) (lf 747672308961034248) (lf 102815948431499) (lf 102815948431499)) (node (lf 1810525) (lf 1044949469739221052) (lf 1810525) (lf 1810525)) (lf 1153058960071049438)) (node (node (lf 18143082815497) (lf 9150666020136072118318) (lf 18143082815497) (lf 18143082815497)) (node (lf 133053390700723) (lf 76973062193164) (lf 133053390700723) (lf 133053390700723)) (lf 958565) (lf 3178801)) (node (node (lf 14429642899) (lf 9150593980134220103758) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442438) (lf 8560090981101837107236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040714415) (lf 3309923)) (node (node (lf 778255) (lf 114354578513968) (lf 778255) (lf 778255)) (node (lf 1089990970954121427) (lf 936842188229836842) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2039929) (lf 119856431841296)))) (node (node (node (node (lf 1138821) (lf 9150593946049359642640) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 936857580520210502) (lf 15100813469) (lf 15100813469)) (node (lf 16443482325) (lf 115454224334896) (lf 16443482325) (lf 16443482325)) (lf 8255332411)) (node (node (lf 11476770955) (lf 1409068) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 74774038937608) (lf 59926672416805) (lf 59926672416805)) (node (lf 1135030266232520860) (lf 1098999263142969436) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293443)) (node (node (lf 936836693155233928) (lf 1835104) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1515703) (lf 801722100888240148) (lf 1515703) (lf 1515703)) (lf 66528037642343) (lf 3326269)) (node (node (lf 1946378259) (lf 990866691188293640) (lf 1946378259) (lf 1946378259)) (node (lf 128656686538890) (lf 9002956954059747770404) (lf 128656686538890) (lf 128656686538890)) (lf 140753663492304) (lf 3375481))) (node (node (node (lf 9463472261) (lf 8855220865286147522584) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164140550) (lf 114356457824336) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16711950551) (lf 990907372917112880) (lf 16711950551) (lf 16711950551)) (lf 68727329366109)) (node (node (lf 95118293082253) (lf 136350985551916) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 738667308729532428) (lf 61026049777679) (lf 61026049777679)) (lf 12987084341976450596896) (lf 3424537)) (node (node (lf 14161240211) (lf 8265123232001670463546) (lf 14161240211) (lf 14161240211)) (node (lf 137451504222362) (lf 9002902902068126203924) (lf 137451504222362) (lf 137451504222362)) (lf 8255266859) (lf 3195211)) (node (node (lf 1286173) (lf 76973062479884) (lf 1286173) (lf 1286173)) (node (lf 8781650092016033906830) (lf 91266713255974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224480056519836713138) (lf 3539327))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (node (lf 101166211170440) (lf 666607515668217864) (lf 101166211170440) (lf 101166211170440)) (node (lf 67626072629275) (lf 9003056040948131495986) (lf 67626072629275) (lf 67626072629275)) (lf 1007711)) (node (node (lf 13892722831) (lf 102266258800686) (lf 13892722831) (lf 13892722831)) (node (lf 1369121227842879504) (lf 936825693676109836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1925351) (lf 3326245)) (node (node (lf 954846693886673028) (lf 123159932829786) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 178127595274244) (lf 765702100633337892) (lf 178127595274244) (lf 178127595274244)) (lf 7584211023) (lf 3244381)) (node (node (lf 720662262378037388) (lf 936838888822538276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12470512453668972429395) (lf 936842186350526506) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1135043461982748884) (lf 7600833256674315042832))) (node (node (node (lf 1122439) (lf 119857237147676) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438154) (lf 765686710691774472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68725718605853) (lf 1044956066809086012) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 44532435656713) (lf 116560447045686) (lf 44532435656713) (lf 44532435656713)) (node (lf 1499191) (lf 8560226075896518934540) (lf 1499191) (lf 1499191)) (lf 15638241445) (lf 3162419)) (node (node (lf 7896026202252887867526) (lf 8265123247394833252438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1908935) (lf 891802890870947876) (lf 1908935) (lf 1908935)) (lf 62129856946257) (lf 3228009)) (node (node (lf 1319055) (lf 127550328660016) (lf 1319055) (lf 1319055)) (node (lf 1089990970954113170) (lf 891810587452260400) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 13872528070710259515496) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 94568200896536) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 108858899685446) (lf 1351717) (lf 1351717)) (node (lf 1098999269653364884) (lf 134148203708464) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599019)) (node (node (lf 11476885643) (lf 123156845821996) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 8117513223126915891208) (lf 33538124849165) (lf 33538124849165)) (lf 778331) (lf 3260681)) (node (node (lf 1812111379) (lf 123159127523406) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 909808493555744788) (lf 2039993) (lf 2039993)) (lf 1621361844068098150) (lf 3195205)) (node (node (lf 3959644179) (lf 666609717040283660) (lf 3959644179) (lf 3959644179)) (node (lf 44535523139655) (lf 1044925280752042020) (lf 44535523139655) (lf 44535523139655)) (lf 7852679251) (lf 3539321))) (node (node (node (lf 11074117765) (lf 113259898847256) (lf 11074117765) (lf 11074117765)) (node (lf 12282290311) (lf 1098993765584617535) (lf 12282290311) (lf 12282290311)) (node (lf 16711868569) (lf 1044956066809086000) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658419804)) (node (node (lf 774698310208405636) (lf 7896161321232462676012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 747674507984289804) (lf 96218744414351) (lf 96218744414351)) (lf 141302345474257) (lf 3490077)) (node (node (lf 46731190542357) (lf 131955220676686) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064000028) (lf 9002947938064399990804) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 16846250187) (lf 3490127)) (node (node (lf 51129237020685) (lf 81370236190740) (lf 51129237020685) (lf 51129237020685)) (node (lf 62127843434513) (lf 9002839861568947552294) (lf 62127843434513) (lf 62127843434513)) (lf 112434676557187077582389332) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 8043744270026546003992) (lf 13356032135) (lf 13356032135)) (node (lf 127555698196616) (lf 738665108900970504) (lf 127555698196616) (lf 127555698196616)) (node (lf 121510733373595) (lf 936849884811231288) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 13892706439) (lf 123156980039726) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660481040) (lf 76973062094860) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1876069) (lf 3260711)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (node (lf 47834057990151) (lf 891802890870849572) (lf 47834057990151) (lf 47834057990151)) (lf 16175194347) (lf 3408225)) (node (node (lf 990878240020267148) (lf 90167202013220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12470512453668972421138) (lf 1098971775351783466) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 7986667575) (lf 95667175669776))) (node (node (node (lf 1187977) (lf 116558702215196) (lf 1187977) (lf 1187977)) (node (lf 26941055131685) (lf 936823494652854280) (lf 26941055131685) (lf 26941055131685)) (node (lf 68725718556701) (lf 134148204101692) (lf 68725718556701) (lf 68725718556701)) (lf 17249050873)) (node (node (lf 82209907429028706310520840) (lf 138550679928886) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93696104730989123407855638) (lf 9003056020057410568204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986815079) (lf 3326259)) (node (node (lf 31337759285257) (lf 9150666047623862812768) (lf 31337759285257) (lf 31337759285257)) (node (lf 1712265) (lf 1044925280483246116) (lf 1712265) (lf 1712265)) (lf 70926084186193) (lf 3244397)) (node (node (lf 1237135) (lf 134148203995184) (lf 1237135) (lf 1237135)) (node (lf 5704933397) (lf 1044932977064558640) (lf 5704933397) (lf 5704933397)) (lf 13872528070710125199416) (lf 117657408552976))))) (node (node (node (node (node (lf 90117) (lf 138548129792016) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 891813887665029176) (lf 6509830173) (lf 6509830173)) (node (lf 7852433429) (lf 945857082320945200) (lf 7852433429) (lf 7852433429)) (lf 16712114409)) (node (node (lf 5033271307) (lf 138548935098396) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 7748434226463977652232) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709890977949) (lf 9003002014245277368400) (lf 123709890977949) (lf 123709890977949)) (lf 2105585)) (node (node (lf 114908697059469) (lf 119859250413626) (lf 114908697059469) (lf 114908697059469)) (node (lf 828762948696850582) (lf 738671709997269012) (lf 828762948696850582) (lf 828762948696850582)) (lf 16577798375) (lf 3211577)) (node (node (lf 10268893321) (lf 747672311309844488) (lf 10268893321) (lf 10268893321)) (node (lf 1486246157188972619) (lf 7748569349845961801764) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 111225898279995991999184944) (lf 3482023))) (node (node (node (lf 2483101701) (lf 8043555118842196099096) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 1044946171204460618) (lf 11611185285) (lf 11611185285)) (node (lf 16577650899) (lf 1098987168514752560) (lf 16577650899) (lf 16577650899)) (lf 16846250171)) (node (node (lf 9887652990688889487364) (lf 7896026213243641315372) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611226276) (lf 1044909887589253128) (lf 11611226276) (lf 11611226276)) (lf 1827031) (lf 3457297)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 81371108605972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908965) (lf 3162439)) (node (node (lf 12550643867) (lf 76972189777932) (lf 12550643867) (lf 12550643867)) (node (lf 114912858300559) (lf 765703203366191142) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 1099005860212703327) (lf 12416508041) (lf 12416508041)) (node (lf 2040033) (lf 134148204101680) (lf 2040033) (lf 2040033)) (lf 1153060609606975708)) (node (node (lf 5301739535) (lf 9150566939844758159404) (lf 5301739535) (lf 5301739535)) (node (lf 130853629149350) (lf 6789167508031340363788) (lf 130853629149350) (lf 130853629149350)) (lf 876647) (lf 3490079)) (node (node (lf 10182981046451145187332) (lf 123159530176596) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2097336) (lf 9003001981259928535060) (lf 2097336) (lf 2097336)) (lf 68727060930661) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 990873288258060308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15101206735) (lf 8117459196424061763622) (lf 15101206735) (lf 15101206735)) (lf 139104933028069) (lf 6420169578360718196752))) (node (node (node (lf 1188959098322862084) (lf 9297933718055750565916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 8560027915313891016712) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956933029675162) (lf 108858899480636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 26939175854093) (lf 136351119769646) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 891789696731414540) (lf 133603213631667) (lf 133603213631667)) (lf 7852630117) (lf 3326251)) (node (node (lf 12282175639) (lf 8043744299713359953998) (lf 12282175639) (lf 12282175639)) (node (lf 12027736550504854511622) (lf 90167201628196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040943791) (lf 3539297)) (node (node (lf 778267) (lf 945849386612178986) (lf 778267) (lf 778267)) (node (lf 133604958691475) (lf 93465736609834) (lf 133604958691475) (lf 133604958691475)) (lf 16577880247) (lf 1179664)))) (node (node (node (node (lf 155659) (lf 8855401004873196158992) (lf 155659) (lf 155659)) (node (lf 10805813401) (lf 120952655151164) (lf 10805813401) (lf 10805813401)) (node (lf 134705007206611) (lf 108856349261872) (lf 134705007206611) (lf 134705007206611)) (lf 8389615723)) (node (node (lf 5033517067) (lf 95669054717996) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 936823494652952584) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103053717661) (lf 9003056058540317540434) (lf 139103053717661) (lf 139103053717661)) (lf 3219847)) (node (node (lf 720655664502898824) (lf 1736788) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 765693303735009300) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 3440955)) (node (node (lf 12416393365) (lf 909801897895477256) (lf 12416393365) (lf 12416393365)) (node (lf 120410416439435) (lf 8117513238520078680100) (lf 120410416439435) (lf 120410416439435)) (lf 132507124957392) (lf 3277173))) (node (node (node (lf 2483200005) (lf 95667712540696) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 990906273606893648) (lf 1368103) (lf 1368103)) (node (lf 15101255893) (lf 1044949469739221040) (lf 15101255893) (lf 15101255893)) (lf 68727732019261)) (node (node (lf 95118293049483) (lf 116559775957036) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189349415) (lf 9002677717688710758412) (lf 26941189349415) (lf 26941189349415)) (lf 12986944728738600452128) (lf 3277077)) (node (node (lf 12013723795) (lf 8265123229802647207990) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 936830091722719252) (lf 102816283967642) (lf 102816283967642)) (lf 7315742795) (lf 3293511)) (node (node (lf 12550627467) (lf 945832893937762316) (lf 12550627467) (lf 12550627467)) (node (lf 8191291231262545068174) (lf 936839987327270950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315731) (lf 3383707))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (node (lf 15637880997) (lf 8559919828922833928200) (lf 15637880997) (lf 15637880997)) (node (lf 1794139) (lf 1098976173398392882) (lf 1794139) (lf 1794139)) (lf 140754468896988)) (node (node (lf 9731956875) (lf 9298239971626505338924) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688749) (lf 828739301008605196) (lf 62125695688749) (lf 62125695688749)) (lf 1892581) (lf 3227941)) (node (node (lf 702645114753925252) (lf 131955757547606) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 21744091220) (lf 747687702123823140) (lf 21744091220) (lf 21744091220)) (lf 13429788191944845590572) (lf 3424599)) (node (node (lf 121506840682645) (lf 90164181729316) (lf 121506840682645) (lf 121506840682645)) (node (lf 15101206673) (lf 828755793683021866) (lf 15101206673) (lf 15101206673)) (lf 1135043461982863572) (lf 94567664025616))) (node (node (node (lf 9731907719) (lf 1277980) (lf 9731907719) (lf 9731907719)) (node (lf 129205167038635) (lf 765686706665242632) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332555817045) (lf 114356457701436) (lf 53332555817045) (lf 53332555817045)) (lf 2105473)) (node (node (lf 26939175837705) (lf 102266795671606) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053122240658) (lf 8560181039900245147660) (lf 133053122240658) (lf 133053122240658)) (lf 7852564517) (lf 3244337)) (node (node (lf 12282159239) (lf 9150666037728258162766) (lf 12282159239) (lf 12282159239)) (node (lf 1712327) (lf 9002812838871671652388) (lf 1712327) (lf 1712327)) (lf 8855513644349823500462) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 114355585286192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981902380739747986) (lf 9002956957358282653738) (lf 981902380739747986) (lf 981902380739747986)) (lf 66528440295481) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 9150666003643397701648) (lf 1204357) (lf 1204357)) (node (lf 1319065) (lf 945864779774967878) (lf 1319065) (lf 1319065)) (node (lf 14832803989) (lf 120952453562416) (lf 14832803989) (lf 14832803989)) (lf 8255266875)) (node (node (lf 13624254603) (lf 113261241024556) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 1098953083654209544) (lf 33538393350157) (lf 33538393350157)) (node (lf 1135030266232471708) (lf 1099005860212736104) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3350935)) (node (node (lf 936836693155217544) (lf 1966192) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416639129) (lf 828743699055116308) (lf 12416639129) (lf 12416639129)) (lf 66528037642341) (lf 3350935)) (node (node (lf 1946378251) (lf 1044909887320743944) (lf 1946378251) (lf 1946378251)) (node (lf 128657491845258) (lf 8560280132286187012132) (lf 128657491845258) (lf 128657491845258)) (lf 1990771) (lf 3424633))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 990907373118521426) (lf 12282355879) (lf 12282355879)) (node (lf 15101255833) (lf 1044950569250865200) (lf 15101255833) (lf 15101255833)) (lf 68727329366077)) (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 8560027917512914272268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15101305041) (lf 3490073)) (node (node (lf 14161436819) (lf 116562057658446) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 9002920916466635718676) (lf 68723570860061) (lf 68723570860061)) (lf 7181262891) (lf 3244363)) (node (node (lf 33537051025429) (lf 1098955282677751820) (lf 33537051025429) (lf 33537051025429)) (node (lf 1712209) (lf 1098969576328527910) (lf 1712209) (lf 1712209)) (lf 2007157) (lf 5756068777307456864272))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (node (lf 127555698213028) (lf 7748299118475156291592) (lf 127555698213028) (lf 127555698213028)) (node (lf 121510733439179) (lf 1098976173398786098) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 11745222795) (lf 1425454) (lf 11745222795) (lf 11745222795)) (node (lf 1369155862660497452) (lf 945832893065068556) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1990887) (lf 3162407)) (node (node (lf 954848892909928580) (lf 138553095848026) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 178127595274244) (lf 7674611236765148987428) (lf 178127595274244) (lf 178127595274244)) (lf 7584210991) (lf 3277149)) (node (node (lf 8117288054694580748428) (lf 945846088077295652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12470404365078758055954) (lf 990885382684278826) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8121147479) (lf 8264916043329066860560))) (node (node (node (lf 9731907717) (lf 123155772080156) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578930204810) (lf 801715503818473480) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 68725987057749) (lf 120953527566396) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801)) (node (node (lf 44533509398537) (lf 117659958689846) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 936825695555420172) (lf 31339772796967) (lf 31339772796967)) (lf 16443547813) (lf 3195187)) (node (node (lf 1253401) (lf 9150566962934502342742) (lf 1253401) (lf 1253401)) (node (lf 1630345) (lf 909817289648865316) (lf 1630345) (lf 1630345)) (lf 70926084186217) (lf 3309929)) (node (node (lf 1826977) (lf 127550328922160) (lf 1826977) (lf 1826977)) (node (lf 1744981) (lf 936846584397054000) (lf 1744981) (lf 1744981)) (lf 13872528070710259515448) (lf 7896026197850478526480)))) (node (node (node (node (lf 80273610948740) (lf 6715389545532692463640) (lf 80273610948740) (lf 80273610948740)) (node (lf 160535408902181) (lf 1098987168514957382) (lf 160535408902181) (lf 160535408902181)) (node (lf 1761367) (lf 936857579513495600) (lf 1761367) (lf 1761367)) (lf 16980599003)) (node (node (lf 13624369291) (lf 131952938975276) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723173) (lf 9002956938666584981512) (lf 59927477723173) (lf 59927477723173)) (lf 778327) (lf 3293449)) (node (node (lf 3422724115) (lf 131955220676686) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 936830091722620948) (lf 16711622809) (lf 16711622809)) (lf 1621361844068098148) (lf 3227973)) (node (node (lf 6107127819) (lf 738667311078342668) (lf 6107127819) (lf 6107127819)) (node (lf 100949364644900102929465358) (lf 9003056033251550101540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679219) (lf 3187075))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 1098993765584724050) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1843413) (lf 120953527566384) (lf 1843413) (lf 1843413)) (lf 114852675792889672658288700)) (node (node (lf 774704907479523466) (lf 8043735273822407524396) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971431) (lf 7305658327697637818380) (lf 131403384971431) (lf 131403384971431)) (lf 9445746397716005126304) (lf 3522845)) (node (node (lf 10182728842672787832836) (lf 136353267253326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 8117513229723985657876) (lf 516155) (lf 516155)) (lf 16846250155) (lf 3178833)) (node (node (lf 51131384569877) (lf 891794096455729172) (lf 51131384569877) (lf 51131384569877)) (node (lf 62128917192721) (lf 891803990382575654) (lf 62128917192721) (lf 62128917192721)) (lf 13724918087124272316500) (lf 6715299469142098378768))) (node (node (node (lf 7305658333200028598407) (lf 8855446045267516456984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 6567779555349635563528) (lf 1400875) (lf 1400875)) (node (lf 138003407855819) (lf 9002947957855609290808) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 13892968591) (lf 131953073193006) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 1098955282677366796) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 3309863)) (node (node (lf 1677910023) (lf 136355548954736) (lf 1677910023) (lf 1677910023)) (node (lf 1468229559387799623) (lf 936838887815643172) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16175194343) (lf 3440993)) (node (node (lf 990879889489035404) (lf 1098968476817285156) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410953392339) (lf 9002812842170206535722) (lf 120410953392339) (lf 120410953392339)) (lf 16712130791) (lf 9150368766067990708240))) (node (node (node (lf 1253513) (lf 117658213859356) (lf 1253513) (lf 1253513)) (node (lf 33538393350187) (lf 990866690986606600) (lf 33538393350187) (lf 33538393350187)) (node (lf 12839492374438441861204) (lf 9002956972751445442630) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050865)) (node (node (lf 82209907429036952849072140) (lf 1523770) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 1098955282677858316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274567) (lf 3359031)) (node (node (lf 10330428900450345598996) (lf 9298240000213807661152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15638077577) (lf 90167201726500) (lf 15638077577) (lf 15638077577)) (lf 70926084186161) (lf 3211631)) (node (node (lf 999887088542466190) (lf 936846585403932722) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 64327135158293) (lf 97863783039024) (lf 64327135158293) (lf 64327135158293)) (lf 16712130805) (lf 119856431841296))))) (node (node (node (node (node (lf 155653) (lf 8855364976076177129488) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 936849883938816056) (lf 2214797329) (lf 2214797329)) (node (lf 14832804051) (lf 1044936275599491120) (lf 14832804051) (lf 14832804051)) (lf 136905641238713)) (node (node (lf 2885804043) (lf 7896134290838605381660) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 8117369107938839773192) (lf 59926403964965) (lf 59926403964965)) (node (lf 139103053766869) (lf 1044949470007853136) (lf 139103053766869) (lf 139103053766869)) (lf 2105569)) (node (node (lf 88520417976457) (lf 123157785346106) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986675685277862) (lf 9002749779680795328532) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16040911047) (lf 3277113)) (node (node (lf 101715631349909) (lf 765686709819359240) (lf 101715631349909) (lf 101715631349909)) (node (lf 1486237360290619402) (lf 8117504231320823922724) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 111225898279995991998988336) (lf 3506545))) (node (node (node (lf 73733) (lf 9150359763266782461976) (lf 73733) (lf 73733)) (node (lf 15369347237) (lf 111057922941002) (lf 15369347237) (lf 15369347237)) (node (lf 14430134423) (lf 990902974870536240) (lf 14430134423) (lf 14430134423)) (lf 16846119099)) (node (node (lf 9887652997285959254020) (lf 9150404810258172526636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611226252) (lf 9003056017858387312648) (lf 11611226252) (lf 11611226252)) (lf 1827023) (lf 3490065)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1098959680723877908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1974505) (lf 3211591)) (node (node (lf 14698127515) (lf 891789698409218060) (lf 14698127515) (lf 14698127515)) (node (lf 131405532717255) (lf 801731996492890150) (lf 131405532717255) (lf 131405532717255)) (lf 16443662547) (lf 3506557))) (node (node (node (lf 4764803079) (lf 8855256894083166552088) (lf 4764803079) (lf 4764803079)) (node (lf 15637880999) (lf 134148204101727) (lf 15637880999) (lf 15637880999)) (node (lf 1843353) (lf 7748461271151486107698) (lf 1843353) (lf 1843353)) (lf 140754468946164)) (node (node (lf 5301723147) (lf 8855446056262632734764) (lf 5301723147) (lf 5301723147)) (node (lf 130853629149326) (lf 765688906493804556) (lf 130853629149326) (lf 130853629149326)) (lf 942183) (lf 3522847)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (node (lf 17181376672) (lf 1044916484659019796) (lf 17181376672) (lf 17181376672)) (lf 68727060930605) (lf 3277139)) (node (node (lf 86322065875085) (lf 1044916484390510612) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174948559) (lf 936839989206581286) (lf 16174948559) (lf 16174948559)) (lf 139104664461525) (lf 85771570872336))) (node (node (node (lf 1188963496369373188) (lf 95667980976156) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 96218878664843) (lf 738665112927502344) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029609626) (lf 990902974870536252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 26939175854089) (lf 9298140893534214635566) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 936825693676208140) (lf 133603213598867) (lf 133603213598867)) (lf 893029) (lf 3359023)) (node (node (lf 14429659287) (lf 9150548944137946316878) (lf 14429659287) (lf 14429659287)) (node (lf 14430101703) (lf 1098968476816900132) (lf 14430101703) (lf 14430101703)) (lf 16040911055) (lf 3162467)) (node (node (lf 188431) (lf 93465736896554) (lf 188431) (lf 188431)) (node (lf 133605361377491) (lf 8117504234619358806058) (lf 133605361377491) (lf 133605361377491)) (lf 16577781943) (lf 113259361976336)))) (node (node (node (node (lf 1161938600137375748) (lf 9298140877041540218896) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10805813393) (lf 7248535612) (lf 10805813393) (lf 10805813393)) (node (lf 121510330785941) (lf 111055640952880) (lf 121510330785941) (lf 121510330785941)) (lf 8389615707)) (node (node (lf 9597722763) (lf 100067101294636) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 990866690986704904) (lf 33538393350181) (lf 33538393350181)) (node (lf 1135030266232520916) (lf 1044956067077619804) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 1753174) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279136281) (lf 765693304540315668) (lf 66524279136281) (lf 66524279136281)) (lf 9076870068535266164902) (lf 3506491)) (node (node (lf 10805780617) (lf 936823495659749384) (lf 10805780617) (lf 10805780617)) (node (lf 128657491869899) (lf 8560235096289913225252) (lf 128657491869899) (lf 128657491869899)) (lf 140753663541456) (lf 3309941))) (node (node (node (lf 172037) (lf 7600842268271616311320) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 1044949469739343952) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761493) (lf 114356457701424) (lf 1761493) (lf 1761493)) (lf 70926889558125)) (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 6272631652368769122316) (lf 26941189316623) (lf 26941189316623)) (lf 12987084341976450695200) (lf 3293461)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (node (lf 137451504287914) (lf 1044916484390223892) (lf 137451504287914) (lf 137451504287914)) (lf 7315742763) (lf 3342663)) (node (node (lf 14698111115) (lf 990868890211549196) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092566125297806) (lf 990883183661023270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699) (lf 3408255))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (node (lf 15637717129) (lf 630578721870413832) (lf 15637717129) (lf 15637717129)) (node (lf 51133398278219) (lf 8560235103986494619698) (lf 51133398278219) (lf 51133398278219)) (lf 1056887)) (node (node (lf 9731956871) (lf 9298276000423524368428) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688721) (lf 76969840869388) (lf 62125695688721) (lf 62125695688721)) (lf 1925349) (lf 3260709)) (node (node (lf 7822122132367603810436) (lf 136353804124246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 21743960068) (lf 747687705345048612) (lf 21743960068) (lf 21743960068)) (lf 1957999) (lf 3490135)) (node (node (lf 121506840682637) (lf 891802892548751396) (lf 121506840682637) (lf 121506840682637)) (node (lf 1080987069898670224) (lf 93462515286058) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1117027414004498644) (lf 6715389541134645952528))) (node (node (node (lf 9731907719) (lf 113260167282716) (lf 9731907719) (lf 9731907719)) (node (lf 837765199746654346) (lf 765686707470549000) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 68725987057755) (lf 990907372917112892) (lf 68725987057755) (lf 68725987057755)) (lf 8658067577)) (node (node (lf 44531361882121) (lf 1490998) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390676114) (lf 891789699281633292) (lf 133053390676114) (lf 133053390676114)) (lf 827429) (lf 3309873)) (node (node (lf 14429642887) (lf 8043744303011894837332) (lf 14429642887) (lf 14429642887)) (node (lf 15638077639) (lf 828752495416639524) (lf 15638077639) (lf 15638077639)) (lf 1974385) (lf 3178857)) (node (node (lf 1319067) (lf 115455096930352) (lf 1319067) (lf 1319067)) (node (lf 1089988771796639890) (lf 1044928579286925354) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 70926621122665) (lf 131951059927056)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (node (lf 1319057) (lf 990900776048754758) (lf 1319057) (lf 1319057)) (node (lf 16443416725) (lf 127550328635440) (lf 16443416725) (lf 16443416725)) (lf 8255135803)) (node (node (lf 11476787339) (lf 116559775957036) (lf 11476787339) (lf 11476787339)) (node (lf 59927477755949) (lf 9002902895471056437256) (lf 59927477755949) (lf 59927477755949)) (lf 1826911) (lf 3178761)) (node (node (lf 1204243) (lf 2031736) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 81367887380500) (lf 16711622839) (lf 16711622839)) (lf 1621357445551800420) (lf 3547567)) (node (node (lf 3959660571) (lf 74774039224328) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173398212746) (lf 990882085223497764) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7986913395) (lf 3449251))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 1044950569250971730) (lf 11745419399) (lf 11745419399)) (node (lf 2040023) (lf 115455969345584) (lf 2040023) (lf 2040023)) (lf 68727329235005)) (node (node (lf 6346382602072256233604) (lf 8265069181109560524844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 738667311950757900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 17248821469) (lf 3326235)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570745373) (lf 8560226080294565445652) (lf 68723570745373) (lf 68723570745373)) (lf 16040943819) (lf 3359055)) (node (node (lf 33537319477269) (lf 747678908379611156) (lf 33537319477269) (lf 33537319477269)) (node (lf 62128917192783) (lf 7748434242956652068902) (lf 62128917192783) (lf 62128917192783)) (lf 68727597867109) (lf 6346364587667236257808))) (node (node (node (lf 11208417415) (lf 7896134288639582126104) (lf 11208417415) (lf 11208417415)) (node (lf 127554490237064) (lf 8117233999950018412552) (lf 127554490237064) (lf 127554490237064)) (node (lf 138003542139091) (lf 101162318004280) (lf 138003542139091) (lf 138003542139091)) (lf 909407)) (node (node (lf 13892706443) (lf 113261375242286) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914795126800) (lf 990868890009862156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1990891) (lf 3211559)) (node (node (lf 954848893111279748) (lf 131956428636256) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1630279) (lf 765702103854563364) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 3318163)) (node (node (lf 990879889489084564) (lf 990882084351082532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12470512451469814947858) (lf 1044928579018031146) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8121147447) (lf 9150359758868735950864))) (node (node (node (lf 10268778629) (lf 131951865233436) (lf 10268778629) (lf 10268778629)) (node (lf 1053944579064422538) (lf 828737101985349640) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53332555767837) (lf 1098999263142838332) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 82208726765350394861289480) (lf 123157516910646) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424767508519) (lf 9002956940865608237068) (lf 65424767508519) (lf 65424767508519)) (lf 134155989721252) (lf 3277107)) (node (node (lf 13745439023113) (lf 9298140915524447191126) (lf 13745439023113) (lf 13745439023113)) (node (lf 15637995657) (lf 936838887815741476) (lf 15637995657) (lf 15637995657)) (lf 62129722695761) (lf 3342697)) (node (node (lf 1269911) (lf 7248273456) (lf 1269911) (lf 1269911)) (node (lf 6241820755) (lf 945853783786012720) (lf 6241820755) (lf 6241820755)) (lf 13872496543863466164280) (lf 8855256889685120040976)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 1315106069726666756) (lf 936859779543466058) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12618104422856248672278) (lf 990900775847247920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971)) (node (node (lf 13624500363) (lf 138550008840236) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 8560280116893024223240) (lf 59926403915789) (lf 59926403915789)) (lf 778319) (lf 3326217)) (node (node (lf 5570207763) (lf 123159530176596) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 945837291111579668) (lf 1531963) (lf 1531963)) (lf 16175145191) (lf 3260741)) (node (node (lf 85232590957988797898440714) (lf 765688908842614796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 100949364644900102929432590) (lf 1098968476817391652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8255332403) (lf 3219847))) (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1044956066809110620) (lf 12416508069) (lf 12416508069)) (node (lf 2040021) (lf 1098999263142838320) (lf 2040021) (lf 2040021)) (lf 114852675792889672121417788)) (node (node (lf 774704907278172292) (lf 9150539918246993887276) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971407) (lf 8560036924712169029644) (lf 131403384971407) (lf 131403384971407)) (lf 843877) (lf 3359007)) (node (node (lf 10182981046451145187346) (lf 138552290541646) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 516151) (lf 9002956945263654748180) (lf 516151) (lf 516151)) (lf 15772246187) (lf 3211601)) (node (node (lf 51131384569869) (lf 909808494965243924) (lf 51131384569869) (lf 51131384569869)) (node (lf 1513271053890756686) (lf 990883183661121574) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13724936101522781798484) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 738665109706276872) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410684874907) (lf 1044936275868319800) (lf 120410684874907) (lf 120410684874907)) (lf 2105583)) (node (node (lf 7600842263877932630150) (lf 138550143057966) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1378164161762451474) (lf 9002812825677532119052) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 7852597349) (lf 3326247)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (node (lf 1468220762757849094) (lf 945846087204601892) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16175194319) (lf 3473761)) (node (node (lf 270351) (lf 945847187588923430) (lf 270351) (lf 270351)) (node (lf 118211795902611) (lf 828755793951522858) (lf 118211795902611) (lf 118211795902611)) (lf 16712130775) (lf 9297942718657935556624))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 1044909887320358920) (lf 26941055131661) (lf 26941055131661)) (node (lf 12839366271999406669852) (lf 990900776921169990) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249050849)) (node (node (lf 82209907429036952849072136) (lf 113262180548666) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 738671706776043540) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 3424567)) (node (node (lf 10330428900450345598984) (lf 630578720997998600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1908873) (lf 891802893421166628) (lf 1908873) (lf 1908873)) (lf 62129722499121) (lf 3285391)) (node (node (lf 1318945) (lf 945853783786119218) (lf 1318945) (lf 1318945)) (node (lf 7852499029) (lf 1098976173398310960) (lf 7852499029) (lf 7852499029)) (lf 136905775554745) (lf 123154966773776))))) (node (node (node (node (node (lf 90119) (lf 9150512881256066826256) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 108858027065404) (lf 6509830169) (lf 6509830169)) (node (lf 16443416787) (lf 101162317971504) (lf 16443416787) (lf 16443416787)) (lf 16712114361)) (node (node (lf 2885902347) (lf 8043744272225569259548) (lf 2885902347) (lf 2885902347)) (node (lf 33538124898317) (lf 9002812823478508863496) (lf 33538124898317) (lf 33538124898317)) (node (lf 139103053766813) (lf 1098992666073202768) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 114908697043081) (lf 131953878499386) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685277846) (lf 747678906030800916) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040911015) (lf 3359035)) (node (node (lf 10805780629) (lf 74773166424072) (lf 10805780629) (lf 10805780629)) (node (lf 1486246156383641610) (lf 8560226089090658467876) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 111225898279995991730552880) (lf 3539313))) (node (node (node (lf 2483134469) (lf 95667712540696) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 1098989367538212938) (lf 15369281669) (lf 15369281669)) (node (lf 16577650887) (lf 945870276460675120) (lf 16577650887) (lf 16577650887)) (lf 2072701)) (node (node (lf 86321394720907) (lf 9297978762848117375020) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611177100) (lf 666609713886167052) (lf 11611177100) (lf 11611177100)) (lf 1843297) (lf 3522833)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 891794094777925652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2040041) (lf 3227975)) (node (node (lf 12550627475) (lf 909804096918732812) (lf 12550627475) (lf 12550627475)) (node (lf 131405532717199) (lf 91263492030502) (lf 131405532717199) (lf 131405532717199)) (lf 16443662515) (lf 3539325))) (node (node (node (lf 4765048839) (lf 102264782405656) (lf 4765048839) (lf 4765048839)) (node (lf 15637733513) (lf 630578717843881992) (lf 15637733513) (lf 15637733513)) (node (lf 2039961) (lf 9002839868166017318962) (lf 2039961) (lf 2039961)) (lf 140754468946140)) (node (node (lf 5301723143) (lf 9150593961442522431532) (lf 5301723143) (lf 5301723143)) (node (lf 130853629116558) (lf 8560054939110678544396) (lf 130853629116558) (lf 130853629116558)) (lf 942187) (lf 3178789)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (node (lf 2097312) (lf 9003056024455457079316) (lf 2097312) (lf 2097312)) (lf 13429788193594314408036) (lf 3293523)) (node (node (lf 121506572230805) (lf 81371108990996) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027448465) (lf 9002956955159259398182) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513108) (lf 85771570872336))) (node (node (node (lf 1188963496839159814) (lf 100066027552796) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129204361732267) (lf 747672308155727880) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956382669815962) (lf 111057922768956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958111)) (node (node (lf 44531361898505) (lf 8855446057362144362542) (lf 44531361898505) (lf 44531361898505)) (node (lf 102266796662930) (lf 1044912086343712780) (lf 102266796662930) (lf 102266796662930)) (lf 7315693605) (lf 3506479)) (node (node (lf 12282159251) (lf 8265123242996786741326) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 7305712384087305895972) (lf 127008023109831) (lf 127008023109831)) (lf 16040911023) (lf 3260771)) (node (node (lf 778263) (lf 108858027065392) (lf 778263) (lf 778263)) (node (lf 120410953375891) (lf 8560226092389193351210) (lf 120410953375891) (lf 120410953375891)) (lf 16577650871) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 8855446040869469945872) (lf 1106053) (lf 1106053)) (node (lf 1319069) (lf 909835982755938374) (lf 1319069) (lf 1319069)) (node (lf 134704470319253) (lf 114354578489392) (lf 134704470319253) (lf 134704470319253)) (lf 8389615675)) (node (node (lf 10403029131) (lf 102266124582956) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 1044909887320457224) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008927827197329564) (lf 9003056064037875679324) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3285391)) (node (node (lf 936836693155233932) (lf 1785946) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 171527639580696) (lf 9002776801278559600660) (lf 171527639580696) (lf 171527639580696)) (lf 1908841) (lf 3522875)) (node (node (lf 1269787) (lf 945830694914506760) (lf 1269787) (lf 1269787)) (node (lf 119860593516682) (lf 945846088949710884) (lf 119860593516682) (lf 119860593516682)) (lf 1153054011731804368) (lf 3252619))) (node (node (node (lf 303109) (lf 8264925054926368129048) (lf 303109) (lf 303109)) (node (lf 1324114368627269638) (lf 114356457701439) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1843415) (lf 1098992666072973360) (lf 1843415) (lf 1843415)) (lf 70926889492541)) (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 738667307924226060) (lf 61026184060967) (lf 61026184060967)) (lf 106390194929471084095471648) (lf 3326229)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (node (lf 137451504287898) (lf 81371108704276) (lf 137451504287898) (lf 137451504287898)) (lf 8255266891) (lf 3162443)) (node (node (lf 14698373275) (lf 1044912086343999500) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125265038) (lf 1044926379994775590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16309182643) (lf 3506559))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (node (lf 15637880969) (lf 666607514862911496) (lf 15637880969) (lf 15637880969)) (node (lf 51133398278171) (lf 945853785531105330) (lf 51133398278171) (lf 51133398278171)) (lf 1056863)) (node (node (lf 11745239183) (lf 100067235512366) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672337) (lf 891789696731316236) (lf 62125695672337) (lf 62125695672337)) (lf 1990885) (lf 3309861)) (node (node (lf 954848893111279762) (lf 138552827412566) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 21744091140) (lf 765702099828031524) (lf 21744091140) (lf 21744091140)) (lf 7584211047) (lf 3539287)) (node (node (lf 121506572181645) (lf 909817291058266148) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 891806189405732906) (lf 1728595) (lf 1728595)) (lf 1135041812513980628) (lf 94567664025616))) (node (node (node (lf 10268778631) (lf 116558702215196) (lf 10268778631) (lf 10268778631)) (node (lf 1053944579064430763) (lf 8560054936911655288840) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53332555816989) (lf 115455969345596) (lf 53332555816989) (lf 53332555816989)) (lf 8658067569)) (node (node (lf 44533509398541) (lf 113261912113206) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 8560199054298754662412) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16443580645) (lf 3326257)) (node (node (lf 14429905047) (lf 8265123246295321624660) (lf 14429905047) (lf 14429905047)) (node (lf 14027382921) (lf 828752498637864996) (lf 14027382921) (lf 14027382921)) (lf 62129856946281) (lf 3211625)) (node (node (lf 1319063) (lf 120952655151152) (lf 1319063) (lf 1319063)) (node (lf 1089990970819895442) (lf 828760191729549360) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 66528306077753) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 1843361) (lf 1044943972181205062) (lf 1843361) (lf 1843361)) (node (lf 134705007206549) (lf 7248248880) (lf 134705007206549) (lf 134705007206549)) (lf 16980599027)) (node (node (lf 13624270987) (lf 117659287601196) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 936823496532164616) (lf 59926672416781) (lf 59926672416781)) (lf 794719) (lf 3211529)) (node (node (lf 1543675923) (lf 2064508) (lf 1543675923) (lf 1543675923)) (node (lf 1515673) (lf 891794094777827348) (lf 1515673) (lf 1515673)) (lf 1621361843598311524) (lf 3178821)) (node (node (lf 6107144219) (lf 1098953083654496264) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 9003001990056021557284) (lf 1695823) (lf 1695823)) (lf 8255348851) (lf 3506553))) (node (node (node (lf 10000375941) (lf 1245208) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 115455969452114) (lf 15503581351) (lf 15503581351)) (node (lf 1761433) (lf 1098993765584617520) (lf 1761433) (lf 1761433)) (lf 68726792364093)) (node (node (lf 702640716170477700) (lf 9150512896649229615148) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 747674507178983436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 15101304993) (lf 3391773)) (node (node (lf 1220629) (lf 123159127523406) (lf 1220629) (lf 1220629)) (node (lf 1423171021246398492) (lf 936830093601931284) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 16040943787) (lf 3457359)) (node (node (lf 33537050976269) (lf 765693306889125908) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750412305) (lf 9002812839971183280166) (lf 53331750412305) (lf 53331750412305)) (lf 68727597867093) (lf 6420151563962208682000))) (node (node (node (lf 13355901063) (lf 8043735262827291246616) (lf 13355901063) (lf 13355901063)) (node (lf 127555698213000) (lf 9002677715489687502856) (lf 127555698213000) (lf 127555698213000)) (node (lf 121510733439131) (lf 8560226100085774745656) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950)) (node (node (lf 11745222791) (lf 116559910174766) (lf 11745222791) (lf 11745222791)) (node (lf 1369155862660497424) (lf 1044912086343614476) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 133056612319460) (lf 3227943)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 90163980402724) (lf 56630687948871) (lf 56630687948871)) (lf 110620845065368920025317422) (lf 3375457)) (node (node (lf 990879889489084556) (lf 1044925280483532836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12470512453668838203410) (lf 93465736511530) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 7986798647) (lf 95667175669776))) (node (node (node (lf 1122437) (lf 138548935098396) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 74770817613832) (lf 1417261) (lf 1417261)) (node (lf 68725987057693) (lf 127550597431356) (lf 68725987057693) (lf 68725987057693)) (lf 8657969249)) (node (node (lf 82209907356971112272592904) (lf 131953610063926) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855654) (lf 1044912086612508684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449944167) (lf 3309875)) (node (node (lf 18143619751945) (lf 9298239996915272777818) (lf 18143619751945) (lf 18143619751945)) (node (lf 1908945) (lf 990882084149493796) (lf 1908945) (lf 1908945)) (lf 62129722695729) (lf 3178861)) (node (node (lf 1269903) (lf 7248535600) (lf 1269903) (lf 1269903)) (node (lf 7852433491) (lf 990889780730806320) (lf 7852433491) (lf 7852433491)) (lf 13872528070710259417144) (lf 113259361976336)))) (node (node (node (node (lf 872488965) (lf 7600833261072361553944) (lf 872488965) (lf 872488965)) (node (lf 160535408844804) (lf 945866978798223434) (lf 160535408844804) (lf 160535408844804)) (node (lf 12618104422856248573974) (lf 1044943972181000240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315739)) (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 990866692060708872) (lf 59927477723149) (lf 59927477723149)) (lf 1843423) (lf 3178765)) (node (node (lf 3422773267) (lf 131955623329876) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 990873288056373268) (lf 33539064487979) (lf 33539064487979)) (lf 1908967) (lf 3293509)) (node (node (lf 10537361555) (lf 76972189679628) (lf 10537361555) (lf 10537361555)) (node (lf 114912858300615) (lf 765703199339659302) (lf 114912858300615) (lf 114912858300615)) (lf 7718199347) (lf 3375485))) (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (node (lf 11208532105) (lf 120953527591004) (lf 11208532105) (lf 11208532105)) (node (lf 1745049) (lf 127550597431344) (lf 1745049) (lf 1745049)) (lf 139105067245789)) (node (node (lf 774704907479523460) (lf 9150548925446248644652) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384938639) (lf 747674511205515276) (lf 131403384938639) (lf 131403384938639)) (lf 876645) (lf 3440927)) (node (node (lf 10182981044251920580612) (lf 117661971955796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516143) (lf 8560280123490093989908) (lf 516143) (lf 516143)) (lf 1126030764498567338) (lf 3244369)) (node (node (lf 85837127537679366701088780) (lf 936830092729516052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1513262256791076880) (lf 91266713354278) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 139104933028083) (lf 8264825971336519286800))) (node (node (node (lf 13745036271623) (lf 94568469331996) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783114616842) (lf 7305649318299359805448) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9224371956933029675210) (lf 9003056044246666379320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567)) (node (node (lf 1187857) (lf 123156980039726) (lf 1187857) (lf 1187857)) (node (lf 1378164162030886930) (lf 828739301277106188) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 860261) (lf 3162411)) (node (node (lf 5838675991) (lf 7896161339924160348238) (lf 5838675991) (lf 5838675991)) (node (lf 1468229558850871302) (lf 990882084149395492) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16175194287) (lf 3490145)) (node (node (lf 778273) (lf 1044926379995160614) (lf 778273) (lf 778273)) (node (lf 133605361361107) (lf 990885382684377130) (lf 133605361361107) (lf 133605361361107)) (lf 16712130743) (lf 100065222246416))) (node (node (node (lf 1812045835) (lf 123155772080156) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416811) (lf 74774038839304) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709890978005) (lf 1098987168515063878) (lf 123709890978005) (lf 123709890978005)) (lf 2105597)) (node (node (lf 82209907429036952849055752) (lf 116560715481146) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957911) (lf 7748371182666264117268) (lf 101717107957911) (lf 101717107957911)) (lf 6912794663) (lf 3506487)) (node (node (lf 101715094462613) (lf 666607518017028104) (lf 101715094462613) (lf 101715094462613)) (node (lf 127557309087880) (lf 9002902910864219226148) (lf 127557309087880) (lf 127557309087880)) (lf 70926084153393) (lf 3441009)) (node (node (lf 2214830105) (lf 990889780932476978) (lf 2214830105) (lf 2214830105)) (node (lf 6241820693) (lf 101159096746032) (lf 6241820693) (lf 6241820693)) (lf 17249018101) (lf 131951059927056))))))
set_option maxRecDepth 524288 in
private def p20848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaca257c497095d0bee19e82fa85ef0cf417b42b7867e0ada1cdc49d07351af638a86bc8e1f1c5438747018e2a1c02353c7150d4d07ae3b081ea8d731d8435c47138ec21ce2352c7610d491ace3b086b2833b1c4c0ce47118e261c42377c7130ddd1b4638986d08d431c4c350469d8e261a7237cc7130df100363aa800c8e8f1d543a3477d8f061e0239bc7830e6d1d2e3ca874a8ef71e8c3d047098f461c223b2c7ab0ec91a463d586908e931eac3a447358f561cd2383c7ab0e0d1bee3d586fa8ed71df43c547538efa1d4a382c77d0e091d463c787508e7f1e3c39f47338f1e1cca375c78f0dd5155e3ce85568e7b1e7439e47038f3a1c0a362c79b0d891a1e3cd86868e831e6c3a046578f62195a3b4c7ad0cad1d9e3d786568ecb1ea432b45578ef6155a264c76709911b163b284c88d871dac26446c18ed213220f5c6c303d51afe36081ea8d7b1b140f546b58d7e07aa348c6bd03d5067635a819c801b1a44006468d8d1a0032343c68700190c9e19d832686470cec191432586760c9220ec49b0839107e24d841e873b12741ce45d1892e12b2254c497095112ae24b84aa8947082469444a18b5e347a1efc4a107bd0ec625283b088bf128422f43ab894a0eaa1d4c4a507510ebe25283ae8853128c21444bb81a61742233c4a108cd118e250846288c3128423044658942119224fc49f0975363e1078d2a9b1b05ec6c5c75b0d631e543584d89805a0d426c3cd370281361620a85ca8e9b1bfc3b0874c8dfb1e5437e4d838abe16226c0c1a303a135fe2dd83510f1b1c7c3c64d7d823635a26bdc413029d35e61098346857f19a415f81fa9aef016428583689aeb035c069801a9ae72c7c60981b715a935c633a84751ad6080c3b181c10d771c5435d44b1892e12c26b7c55b0ab2135a6b6c75b0f271e543c94d6b892e080c23a84ac99132d0c1fc8c889ad300b409f8d379a6e0d426b1c5af1ac5359e33d86449acb2c941fc8c369ac704cc1f64d618a7a135a371c52d0102132412f876b0e261b8a6afc12907dd142625084a307d1141e28485070cd12abe14a829f155d357609483ec9ab718741974d078cf6341a1a2c67f068935663b9869b8eaa1a6a15ac0c10569355e30e83309aab068c0eb4d538a7a02741394d51841e0d026a7c4f304512b166a78ac9158a09fc5744ac9992e09ec5644d4f95822b341448ad8995b0a4c6564d4d89be145a6a5c5670ac6135a6a4c4df06a1351e11e83070475351601d814a9a8719bc31d4d4180520d4e27283528e3f1d5438f4d3f89e61722356c7550d5934f601c82289a7710442e54d3999c6340469bc7210d5f1c4c3574a9995320fdc5504d358d0a3412699c67f0c8d34c63428d2f842e0d1a696c553067e0b3406082b29a5719fc1a34d29892e19dc1dd84ae9a4f08541a3464b816202ac325805100353496272834e9a4703b43fe422189c6008c1104d2189c618cc2a5408b8116097a378c79b0de1347e09983f085f30cf417c4d1d8d2e1c6268dc025069d346602980db06d1345e25181690036067c0fd4d1587761fde1da87f68dcb1eac3724d138eb21ade3d186b68c2f186430b84d6817f08540678110817702ec00880be9a23024c1c84d0f842a044402980d106d1044e10a8112875b129406d83ac9a1b024c1c943df8c3e0f7c231475f8ec21d7a685c2150221342601b8ccd0035341e2ac86689a0b085c1a44d038b5e04cc17545db819e168610a810a83b7168426b85db0b9907660ec81ed03b53406201811b028133fe270821e99fb13fc023836099f7087467cc06319ef1b2434bc79d0d2d088614d822099eb1a2438b4cf389921ddc3cd876499e3009c14e822099df14ac2a44ced816a07140e481fa99d71c6c3bcc78f0ef133a631985bc8d1f1a3c3c585bc99cf179c0b783068e5f1cbc3cd871699cb00a414184ed0439338e274802d19c3100c1a94cdf89d6088266ec20303d612b435e87ab0ead1b360a086ab8d9a1df43554cdb82be174c0be85f719b31acc3b0879699af10540a74cd58aba1632669c1f103de0b1c332830882ab0cf40ae85d505f617dc37d87ab0f21053e0aa8013029d164604880b48b17162c32e859099a314f404e8390999f315411e8bbe999b049409181fa993b1bc43cd87888da7333436943ad8ad20eb2325c1c5039202ac0fd81231939192632486590c95327605b801b038a072464e4cc38006330a36ec4a507591a4e34986dc8e571d5439547238f361cba344c6890e4533363cd876c8dbf1e6c36f4ccb8e4a1cc2664c52d04bd1d163478744998f0004662c4fb06bd1dbe28b868b8d161dba37ac68f0de91c963458724998714ac1c34cc18a9632fe397879b0eed1b563ce86d4997b19cc2f94cbb8f361b4a351c75d02db1e0c351416982d205b400d416782d6059c00d4cb989420344066801b07c2118c2308539072132de1078346996b1c1c3d5879e9967049c175406b80d601cc00d45d18cba099416245cb8ba2133c2e54cb1995e2b0414e8bd6995f0a44147827915912d3e5578b6305162d3a656c29704fa2f8a62ec5810afa3172655c1271953169c1754ca789ba17bc2dc4ca589a60b8c11d4ca38cb2068c1974ca1994215f42ba8c149943305c2c08c76993f014464ec05503f5326e11e82a6993300dc0a94c97853e0a541448ac0992b0a2414a829b169d) (ReplayFast.packedGroup 6 0xd22759c49708e616dc2568d6d0be53ac66ea85149cd704b47354eaf808e08ba756c29d0e711d1e3a386f69283186c22f444d889a2502755c4e104393aa629e839280ff01fc3434ea7891a06942494ea5834a119a751c4fb008a0d7a30ec61d0c893a8627e8df09d3f3a6410e4e9d85fa0baa6fcc5e71bf13306041852b19820e1a16ac22f05aa1b5e37586d69d37006405e4e998daa1b2274bc4531abd3a563b5871585be1c5419985bc9d2704842cf83d69d23002c16f4e8f859a08ba746c6070b991be616f86f90d85377e2098dde9d171a4c3904e89898a0b72743c02d02813a1665d822e9d0705e46b44e818a5a152273fc015017139f60098019016d39ee1a88ceb0a9133a62cc8ce89cf30aac16945bb8bde16ea73bc4fb008a145403183b906bd39d627d8ccb8b021452661c3991986332c6634e7389f61452402c399100939c62d283ec9caf395c10f4e6f89aa09d2736c02506a234740314d01805e3402735c40707d939a601287210e321a743458065061a3532721c26f1c8609b235ac6fd0d69336666c817a9ccf114c1f44d7d880635f2732c04500c9398e2f789149cc313542e44e5f801e005c0a84d019a02087a72ec04502f2019272dc09104e9396634585149caf1b3c72ac71f069d394e29e809d04e939462bb85149c9f008c67f4e4d8e8a1ca2725ccf700c9392624e80c903d5391e3a386ce9c8b142c02c823a9c6b00ac0bc8e349c87134400a823a9c83005405b4e3f89f60d6a71ec4531a19171e2d285c69c7704cc2d782ee9c73136c2bb8548814b02040524e3789de173264cc1cf193138d609f86ab19fd38ce27d8e31808a0d82717c4fb1a9938b62108d5c9c57167c09083d49c5304a40a84e278b3616ea3a6c5d902c20bec3a6841e9c4b16946af45858aa61612711c33b0c1e1d92710c02f0696364e6c9821c9c3f1a0c6bc463d8c1e18f270ec2c5058e099c11b84d69c3707c436e4e198cb619942c44deb8412030c6f584b09c2f084c1a04e15808600940328d1d0699384e0d7862508c5373606580cd00350c8e0ca860f0645085e10b8dcc85f717640b082fa9c230854703c3191c0d383e163865d196d368619a825d1b41383623b81c29c17057c2e9841c9c1308541a04e078d020d223d3c3330f4d38162588dff0e031c043b14e03801e02f2684c0911a11380604880bc82630c340984dff861a05742ea82fa9bfb102c2334dfb8676183c2a887649bf305bc214417d840e05f26fbc5d30be5228e0ae815f114504c60ae8d9c825b04c409681fa9b3b19d4652c2071b3925e60078015017925ae0d181fa92d3120c24f481183460cc2180cca50601201e403897910260edc4b54807900e0eec1dc8968900f20441da880681b715a406d83ae8b731e342dc4de382c2378a6ebcdd7069d256e40089570776256a6fac5a70b991bfe0b085d903d61bfc17c46bf8d7e03ea6f9c031016937c602182309bcb15a46f24def86d60ec22c2c2cd0b0937b60be86b30dfd37ae1cd87378e6e1d726f4c12705cd379e38086569bcb036c16347ad82ba1eb26f1c5d905f137860fb86dc9bb30c441a4865b0cba37623d3c1950c1e1e9c0e14ddf8316053a6eec0370169376e0fb84649bb308cc16381f906111ec606d87b08147028c35087208dc30984021800d0dc1375e28b8dd58d161c626e9c05d0456374628782569b9f01e40884dcd8d0a127a6e5c0330092006a6e4c1f70221371e0d7832e9b47133426a85cc85c309a41704d019b260d42353c0c30d4d122633e848884c73404131834703da07c46d14dc583e20d1a6e1c7490eae12c2170c2e1003537063418d269b7f02b468b468d8dea1a326cfc1951b3d06860cf81a10035367e1998d9e9b7b08546954dbb834a075a180c30105d51afe0b686be9b73067c0a281d49b67154c06087570eba1b940b6877d1a5a36cc07d4db7841e36d634183469b670a2c2c24db1807608a26d7c65d058d36b601480a49b5714ec13a46238c460cc26d4c2011b4e155619985549b4f11dc33884ae9b4b19fc6bc4d0184c6196432e833103ee34026d1cd010cc60cc26d0c1951b3f183c1924d9d8962362c0be4d9b80ba08ac12a4d9985820b1c2b182729b2f06546cac1c30d6e1d642554d938da21c82039c073015e044a6c8c167061135fe31284668b1f14942c74d4980f202fa3cac0af0152006a2ebc46708ca0f6c24945558c1e065419d84770ce2080c24b87570eb21c1c35b877b064a0c8c0e081c30c7a18ec3ca80810a5a166c08d85490eee1b7c37886c504be0b742eb85550ec934a600982ea9a3f00dc05b4d07819a0442680c26305891e9e31e86bb8d761e9a67dc079022533b6292858a89130844244849e99bf06942324cdd86e60442564cac90b0932e606782c4959312c4557c75f0f091ec62b482c48f5f1d1438e47ad81861a423d5c4a30d4603f2025c20f06910126024804b03f51e1e0f587668d4f03ec2c286a70f0d1ea62748d7e89931dac26447a38ce21e8623b85d08e1f1c3c3b1479d826616bc176479b801e005c0a947958c76138c31e464b806e192a3c7c0cb19711e2e01b8cec8f07125c66e4781804633ea3b0c293159112b633a84ac82ab0c340aa4755804a352230cc6191a0d14ce14d8aae856b0cfc15a408b8a66022a2c6c6830b191ce60158cde8e2b00b468042b3867e)) (q (ReplayFast.packedGroup 6 0x24c05c4d1d9a3a01a25a9c0431e4d2ad65aa827d1569034e0698ee68da713f476786d30a291cde14b827f155914be5c4827f16a50c86185865d0a9a2454491891b1af20c4424b82090cea030c42088f71bd612c439b833d02ba17543ad87570dfa1a443b28dff05f2047c29783209e7717547594737922a248c48d867504120edc1ce873709613b763f682c911b52cde3ef87b90fd624540ae85d5026219dc10384b10eb61ac437e879302f637fc2fb80211db92cd659b8b34968b2cfc5a34b378b0215f45a24b35966e15dc59a47878baa05743c34f3981e61f3a6c4ce8b1b113cde36d872b19f91b5e11786d705a12e1e79b857d170d3cde5cc858117112e1e2bb8b869e6b01147364f2b80fa0e422cec6eb0e350c862ce84ff06421be2773c09105813b066c684b09ab313f428a4bc5999a052a580c1f902152ace6ac8062952f08541a448cd86f2321a465caf301d62a5a464c889059a1f2a113c3c7022102d632e8bc5044e02d41a148639d8212c22bdc16f04660c2205ac0b509e613bc5bc82950cba15ec18c8317068e32dc10a80bb1566218c69d85c5029e2c040db885c90c72de4331865d0c8e218c5c948a7874233422bdc4ef09e62de4313863717260c6469d40b58cc6197432280b51dce0a542bd8f2b119515ee331865d0c8a02d47738295061615f42bd83191a620d1c18881fd1e56233446488a71d733ae42584f2b8c663caa799c5d50bed3ae63ad85d51d713cae2918b9a9dcf02d45bc8ee71e562ac2793c0251e4d3cae32e8347196e085405d4ee7915e15f457cc37716e902d626784cd09e22be414b829504fe2b9c5f08091016a3b9a793c0631e47347468d4af98cc619743228f2315f218cc44e4f259ada12c257cc24909e22a9432e8347196e085405d8f2b15f13c8e12484f10cba2a3c1a38cb7042a1f3c07580bb15cd089e5e28f23044e3c32791c4ef09e62e62113cbc51e46089c2918b98816b198c32e8347196e0c440f68215016a34a419742278cc6197432284f1044e3c94149827b15ee2fb41a38cb7042a1642792c4f104922a8c113865d068e32dc10a8f250b223cac57b4f2583da198c32e83311e493c8e63b84f116f53c3632e8342978b19745e28342999f033c1068110978b2f142bb8912978b143c2668891178a13cc5bd8ab104f62d54048827105760954018807901712f16448850f0cc6197432284f50616136432e823d0492089c7998bc51e4e333c1498f0d157e293416782cb1e412f1632e8f231e1a160416782cb152e3c845e24f33849208f418584cd0cba3c8c149827b1e1a0b3c1658f331dce2afc7908a4c9e672e8c7908a709e630aac7904f2f812202e2796c1ed03ee042a794cd3107993c9e26784cd0cc6199c793809104e202f405c82bd034604247944f2b81d61f2a794c32f12d60bfc09582ea9e4f0cc440881ab01793c9644e888f066632dc42e4f2389b2333a790c0251dbb010c7678edd00c53c7e0838f1d806202e278dc20d03a13c661d08d109e2f00b4201859b0f513c562cd811b05bd3c364938335196e21d2667cccf1e1a2a42789ceb1069d3c3627e8f0c95632ac414a829315692ac6558829716f53c46106810a9c17046c7054f0f83da0d1a786c0251e1239de02187170e421c6465d869d0d1639da741c09904e11e3e0fb878e9cd7137c74145098a1239aa70ecd4b1c391bfe24d86fe9b670b3c6d946e385161b8a2ddc4dd0b753ace3368eb29ca3136c7284deb876e37aa180c055060138361018e0c9c4313b47104f0b8056087a6c4c4df1b113bd601483509c930cfc72444ad892e12b2755c67502a938b62768f0a99930a2c664416b82d63bd2712c0231d550c8e199832292d310247164211842225a26d3c2031b4d103e2078e249e1700bc1a74f0989be346a664c08119913c1e22983929e0b36641364f03999a054a780c02f043d0be62ea82f89dff024404682c49dfb12bc39b839c9df700640098109039a02da77cc1a508c53bde33286630b6235ba029c05303f53bd611c83089de7083406681fa967f0ff42018b3e9de313f41174eef8aee249a776c7cb11260edc44c44a5894a03440fd4eeb8a16185a2b0c56109ad3ba606183b90aa20e72773c09104e50c6e340831a9c17166c16e4dc38cea081c6e18e0a9dcb169c2e446cd80561b3410f4ee3888e17323a4cdf70e921e42746c4f31d1939760108e5c9dc3049c0a94edf805a0d4438b86f102360b746ff8d688a8f1c6c3bc85469dbb32ec34a4edb812209c276cc69d0e5911361fa844c999713846654ed78a561b12284c4070a113b566ea8d4c85ab0aac16a4ed38032052a768c3991d893b3e27e8043045d3b363918717069d3b2e2d382ed824e0bb2764c4ed04353b1e279803504513b1602384ff06bd3b0e10386750ba23b066b685f68d1f1a3c38e4ebf922221ac237890e9d7b13a46b44863837a218a75dc09d0a7a0e52063c5a705d9031606280c70d0d3ae63c985f69d6f13cc69e4ea38076353a557c6770776128c2c3caaf0b0d1a9e390869d0d4e399232fc2ab045d07ce32f81f3068d3a560938d448a1316942844e8f8b36046c1a887170e421c7437886af1d2939de28a8e8f00c51a9e38c868b0e421a7438b868909f639dc75180450a2a018c2a882cf040a1a9a75ac625035e0cc273dc52b09ca39ea18dc2130636) (q (ReplayFast.packedGroup 6 0xe765f481e107390e061038f430eb61e4c33186651b860e046fb43218cba349c190439d827235c2190cf0d122a0e742af87ff073a1f4c253855f0ad23cfc10486750616129c2af85691e861d6c3c988f70baa3ccc2f984dd06410e760b087d306160b3c2b487f7059e129c1548b3686af1cd41ce416186ae05823cfc52504b11d2e10483b7096105866cd81608df70aac44546ed89a613542b542f98be6137417c46d78a4a3a7a17cc5d502ba0cfc33681ff0df61a443b28dff05f2064475c41619a62058231dc15d0baa3d422fcc32d1d060cba0b0cf4b02c1159e0fc811087030f3c1c04161922a226432e83430ace0584013881d040e0c2c33a8311111a226c2ae8d6f1dda3d0c3ad841d112d159e32e8cb70cba159c1a141c188f207022bdc36b0851159e18583111132245440c889510ba223433a815d17d115961038eb2829700dc0a545639c46183c199879f0c7505867a581608ac3008c67c8e248a6315942b04161919205842af88ae873b2bb41ce4451861634d20b0cd3102c110763c985f90b6637da1c0c5b30b610d66331865d0c89058632e82d102c10d5e32e82d186320d0a0b0c8990af615a43e887d30cba35e4154854d092e19dc0b088bf104a22dc452815f040e0cf42ec84b10eb61d5c3a586fd0eca107420f83cf06b20d5c16887d50dae2a5c18582fa85a3125c331854d018637ac348838108a2063c23388c282c319dc2bd85690fa21f4c32e8d79055215340b080df152e0b4418586ed0d36206410388a3194a3b040108063007e0114021853082c319dc2bd85690fa21f4c32e8d79055205842b187cc82c3125c331854d103e206c3da8821067a05842ea8209018612c46f5875b0eae0e043a587650d221074228818f079e119c41145638ad21f4432e8343040e19dc258875b0f261f4c2b185670552009c185888d0baa29bc2f98aed0b6617e426b47d3862237641198cd28af710d43e986650af619746bc8825118e229433b842d02ba332445e8be9196e21823e9c5690fa217a444947d187661f4445a83b91a921f4a3e8c3b3076a0eec6a487d09127228444c47cd8ce6081c258875b0eae1e4c39a87cd11260c3453781311ba63cca450c65d1af2206432e8d270cba35e4339820709621d5c39a875b0f263374332857b0ad20aa4577822b0f9a04c402e8893061a374479948938616224c7748b368f9b1f3477488a099bb106c1548aed15df19942bd865d1af220643398aee8af70c442bd45f98bb2058433186650e961bf42fc4be9840e04e46c68d6a8c9b0dac66e45f9883a378c1e782db0b6117d62fc864d0be914be5f4852e9eb303740fd4f57812a09c27aac46703ea10a25f4c29117d13d4e09c88648d77081c0ae8e98838318ec35d81c097d32fa413c8b889a1f343c1bf4f4d880a119a75cc60b045a1be2657c2031d71009e0138dc11e99225e21688968e6f32bc39b4487890e337a7a6cf4d0fc53d4666c85f29e9f1754711482b8abe20aa7a6c8910592009c2af88d29e8719d42584f3d8766162a79bcdb701753cae00c801701b93b6632e88e69d3f0f242c54e999b1a12aa702c467080a124a6cdc65d1af136660b0841c9a27034c6cc4cf190ea04e448f4cc986160d0a642cd9b0261239e1888342918b239c46248c991920b2c16787d697cf344c2e84af190ce04e44784aef913229bc44647ed808a38cc76c806286430c843f648e7901e0b2447347db85960b3c3ed4aed9e6e3aba359c15d0ce604c40be85810d661e5c7994aeb82da03da55ec15d05f12ad616d82f8954719d4537c2071c09292e33b84b0945f19dc25444c9899216f2465c48108c91c4e02286eb956639ca365cccd02e117ae2ea830d0bed009e7a580268a6312c43ad87570dfa1cd41ce8f51116d0e6e09781fa86c718a43b2421b89fe0d8a05ac1af034e0fba013c0b51e863d1c05a8f43004e22ba0b7c76d01c732ec757408b82de0c22013cf47004e15a446440278a46133426c84cb0ad60aa4465808b0afa15dc0138243057634d40718cf10d8e1b7c66483cd17cd038e1e68af0804f1364071802714de33c2071c4d915e22af41b78aeb04363a64757408b91961334265856b0552148c32e821909b2153452582531a6a0d2415d81fd1e56009c10e86c70d961b2436f86eb0d160b4407780e3079a321455a8a31145e2fa42bf80810116097c26185310a2e17ac3b3875f0e2612c41cd88b494970aa429182431496009c5514ac79b1e172a551c4d9043a29be367871f1e9d292e26c8af7157e1604579836f15da3a7c79e48cb899a132c2b582a90a46086426c82550576232c2bb8a4b0d8e1b2c36f86eb14de2b1c2968aee91971334265856b055213647a68aa3043a1b2c37582d11e52232a7a8cdff11413d3e26c834e94df0aa415d82d1199203ac5374f2b95ee16041bc8af294970874678802314952bbe664808b04be3cac5774f4d8046009c5264f398cc619743234d93805e364a551c5811e722a8a74fc02f1d3d3abe27f8eae9b27364c7164f4b8cba349a7a4c60f0f0d3d1e1468291051e2ba27a2c19300193d0e32e8f41996e02ea68ccd771a320b026eacd4d1baa0d2a79fc91b0fda0edc49148e998b20b3c62b481391d20b244094c59922a1ee418687de98af245447b830d10812ad662e8c590aee315a39bc73715693cf60238ef09dcf) (ReplayFast.packedGroup 6 0x239c25545018cda1e8217cc2f91b3d12ae698865d199220a441788290fe620a448a884504123d0c3ad87930dfa1d5c32e834703da19d424b86630d6623dc43a88db067a17540ae8131157a03042f98ec101d60b6c34885b3065e06cc1ac856a87030d9421441e5806202da072cd3101c906fe04882a281cb039448840f78b0215f464940e58a0220ac79e865d068607843f082a10cc619741a381ed06623d2c253882b196e14042c584ab0ab23c64112831106161efc1048d790aba156c2b689150cea027c13b84b10eba05b407b80e5013e39f417384d7041219d4258875d02da03dc3ab84970a9a245c0f2833f0bae06fc2aa8834837f19d425887570cc60e040df45d790ce3d3c43441bf894e125c23b81bf02ea1a4441081950bae24023f0c31106161efc104865d1af232dc415855d122a19d4280809f1e9612c43ae816d01ee017442847bf9056140479e865d068619740f08cb71056245425385011e96198c40f82a10b160d1c25581fd03da0cc404f865d196e1f143f087ef06661efa40fc3110cba35e448a85011e961ee440f87de905b08247a141e590ca36a446840f7841203dc0f280c3018220b2415c65d1af21974415834283cb19d42588d9d0eba0794575482b90520c2c188882b0fe521464498356905719740f08cb7122a1404331882b108b0eec489482b84123d0c3ad86fd0eae125c35988db11ee21d419f80c102ba207c55e869105420b6c0ca832d120d1ace1048f430eb61e4c37e87570cea125c1668865119e0cf40ae86b314de2af47998ec101ca017c0308ecf02361a447a286da90533d2c3f1481f8cea3214537439b8736006a255c5591e32198c32e8223044a359c32380b71ade023c15b85a508ce123a0dfc207095606fc74c456b8cea15ac4938907103e21d22b5c2cd07762194468856b11b91fce41382cd1081140632e850106851efe33a87c50fc2207c3f747bb9cfa052a2fbc13307dd15ae23b8d968437011c10d45018a4a140224fc1ed093d140632e8cb7062e0c44291824b06163d2c48a85f71a620dc41bb85010a1e078432e82a3068e20a404885371cb607f40f681f1089215ac41583ab05b6340c6b085a705ca052c20c84690fe61efc3dd83bb10a11fce3f9882f91b20b3449147f38cea1fcc2e8875b0dfa2af447945f79e96092c2918311062e24541858d3106e20ddc0f085f71053197433282a3068e02440f681ef1056340c21445f783c21124280850f0cba0a8c1a380910a6e396c0fe81ed03e215ac41583ab1a0635842d382e50296106423487eb0cea17446b685f68fe719d41038cdb0ba603cc43147bb8cea1eec10484b10eb61e4c7998845059a20a23ddc6750f6632bc3dd45f78bee3ccc2e987f28f7f20bc42d82cd0f7d225e2c08eaa9127003c72046678cc619947aa439b8cce04ac1cd488b849208fc18448238132208a282c12902990da6282836890c331ac2bb8c689063198c32e8645090a17321f0c46708ca0f84249481f832a207a415c663065e208a412c4fb1ca1208e29b82749043065c0ca890290370834058810a900307bc580435786ae095215bc6630cba0ada2b3c1ef0acd1fa60108e7a870319d41c047e5844a13d2242c6630cba121432347d7824e37323eacf3b10cd1f2623889508f6f139479343578cc6199c32e83568f0714d41c846e78b4e34fa309c08f011a07ea308cd8f0175078632e8d7903c1141e29b827089930dfc21b8368873b02640fd43578a0e08ea190c1c501790b8e0f68dc883c33d2c0f0422d861a1f520f0c1e102c208b416487bc845b0c840f087b702c20b3c415883083c307840b0822d05c50be665a863c85c7078419088e2856f1704322422d859220020f0cd3105c636f40b0835705921fac15b82e306ae0c846c7816105921f1432e834306163b6433a8207092e15743138161059215340f082f90fca1f843ef825d032a057411642f98cba0d1c0f6855d0ab20cfc33183311ab61f943ef8271013a340c064815d08ce0be43f442b785c60e741908dbd0f05089e0688079044d08b62ea833f0192392437387970ece0adc79985f30c22184c11684dd09911e0e76e816085c70d5c17187831b82058416487fc8f070b8c1ce83210cba349c462474b88da243a171c39d06ae0b8c3a58dc102c20b2432e8cb70f891d2e32e8d2702c20b2432e8cb70f910b8e1ab865d1a4e0b8a17cc46f032e1e0a171c161073a0c8432e8edd1992157433a8207092e058416480270a9a1fbc3f284771ade03242e885930eb61d5c3c987071b421f8417187df0baa0be479942e38cba199418882e3069207bc1834357864223641908ed906ae107618688ce86af2084190881b1db236f42ad855d0ab219d4013854d0fae235446783b70e96135c0618a6f0eb61d5c20e835690430c841ce88da90371974693881b06163c3240dc39d0642206c32e8cb710c9206e76c8161004e206c76e481f88ee2f9c706481b91be1f5c46e86750aba07fc2a68477119e23542e88d6f076e030c3ad841d14de2bb477e41e18cea07821cec3210cba349c46441e1840e11d41ce81391ad62fa414981bf8eb2078435b81be8fa333642fb43218fa20c842af8d3112451f5633687d48fef151448b47d583fe04e42db863a8fa3197469383211a62058416787ea8f9b057455a47b584fe2d4239accad1589)))) (q (q (ReplayFast.packedGroup 6 0x7a626784d9093a125c4d88575077a1cec39e86890e322404671834b07ee240a041c49d0932020a019c8fd099e1334019858309e21ef438b87210d4a1c8c36883bf132a26044cb802f1392262c4c784531c7a07a44be8ead12fd0efe38c873d0e2e1c8c26684d9093a125c01287af0caa265c1df80ed114a266c4e98e3d139d27964de8e3d1381240e4d5899912d226923dec4d91a3626544c0802f1a491a9638e87530d4a26544c8873987fa01f2352c7170d12133c26c849d093600943d786a507fa100c51989c312d2243c50a46a58e3a1d4c26c865500fa290c07989ee8cab291448180f313ed160e26c89930b0628f41fe8a4301e627ca2c1c4d9004a1ebc51a84cf0a4607a44e28403080a160a291c4531446346c38b8723132e2902019c8fd09b200cc29184f5006a19541f9840307ee271451a81891c51195624e849706961c6439e83bd0afa27ca2c1c4990936125c4b6842f12dd07a62068d5e81eb103474b407d8932125c513403380ba136432a81df03d2193c522802f0f5e240c71687bd0e2e1c8439186d10d1228dc54b8033138e1ce416785830f0a1a9407a8299141900ce24e8499006604a400d807d070a2894049809d136233944f24a97893a126c01e804f152d1ebe1fb87ae948b29145204a9786ba28623d7c3510f5e294a537ca3f1362289471e8a3694a7126424d859907a1291627889d89487127424b83bf11960d2a51dc0910035272624c849b07ee16644e48352944f18c423d4a1b87fa100c50a89bb1403062441049c98f5e0f424d9c08d01261b724cbc49d093214ac1c14901893a126c71f48fd91fa27240168901093a126c24b87170e321a2439e83bd1366290c1b8837d132d1cb6396869d1cb9020e041838493b71ebc24c849b023a0f4a4d9c58113f1265e4cb8a1b121f01141ae4903893a125c71688cb077d23f64fc88fd13b613b424e84971c5a1ef438c873d077e0b3c6c947bd893a125c3de48fd893a126424d84970076240c4d9890f1486137c47e899713f216041de873b0e7a1a2439187410e320d3c0018005198e0e1450d8a27009e024c00d8129024e28ec500859f07b1243e12688fd132d240e4fc80ef0052240a47ec02511fa240e24e8497077e1cf438c89019a4a291247ec0f313f1066636f808704c2066434348f78b3e0b72479c67f068523be27e80430e2e39a465d8df0895f19dc2574227842a089a471c09d1d51236e64f823a91ab16dc48a45a98b5616a433448d187ee2e2a3dece2d11960ef2100c1ff04021ef2465c73f0e3512c627985ce80d319dc10483bb0961019e034800100cd23263428cb68d57006c6ba804d058d00ae015821f0d5604ea463cc2907fe2c6a451c8a3187a100c58f48c598620fe458f48c38a720e32245c48b0c91148633186590b11147628e85210c2d084e109834482873284607413d8286001409e46eb808a15dc26d86ea837b06e40de8b148e6f100c710430182560c02141c737050520ce27688329043073c41048bf8c36232a45ec30d1579121e30d84868117179c04548b78a6a3c62434c37d0b150a0e5a7886919620a0c56c48a9915222b41da88ae916b11ec3a8c7510e352296276802f1cad20a664583f9168d1fce3f9882916091fce1fb840315fd06763f9819d1ac9228e1ff83fd16492286067810a90db138402287be90d32d3c1428cb090c70ff41a8485b87fa0fd454d485187fa1ea2424c4e91735211608e83f91ad120ce27284df173120c66218403164514162048504905720ac52983f714ad20ae20183f9153520a61fc8b90904715d453f4821806e1034282481f9e6a2d623f9c4031ac91fbe0098e9a8fc329fc52c828514d51f361018d9489cf139c3dfc02319f2087a3d0cd1b004a3472387c02d08061ea2361c04500862ea22fbc5af0bed18ee022804317810a06140863a8d1b2d641428bce850332545eb828116c5191e5e6828b182d0a1e1438c9717ad18ee5e68c17050a2d5a2ebc13903fe1556186863a89570fdc59d43e189da364a17bcad70bde2b6a15bc5d505ed06761fb8b1c832719dc564410d83de07e408641319b4e1c3c6cf40e583520f82061c53507420e32044c65d1af2197465b84ab0112078407282a5018634c43318d330aba156c2ac8cd10262064c24782b709ad04c6698855b0ab2198c0618d670262135a0c9c1e101ca198c0618d67054a20c441185a508cd04c632e86630c8e0adc2d38dc7091d02266988088818708941534089922212ac2ae81e1011204c442180c3076e2122061c55d0ada20546d3875b0dfa11dc33882090cba09dc331854d0cca20e42aa80c31dfa20d41aa8343068e0c2c18881ed03de20cc19782db1a06378c214883a82633d2c3de4089895615744148915122e02241db8908811312ac2ae81310cea1534432886d067e03046f58ed910ce0c341038f430eb61e4c37e87570cea125c43385d70baa05745378abd1e660c743b285f30d2213f42cd811f0c1a182c2da8089033a1b0a098c65d1992081c7a1865d03c212ac2a687a1018604c447388ec8263081c7a1875b0f261bf43ab8675092e0cf42ea815d02622af471185f30d22017c030859b023e0b7c0c9868c8f431d6c37e865d0aba15b413b86630aaa23f41a18347062207b447787cd065d1ace02382308957197465b84aa8ad70bf412c44ab8cba) (ReplayFast.packedGroup 6 0x161a2a5c67700d20eec6d9449f9216235448b4495824223da23fcaf70bde2bea228c6cb03f5109e27284df09d2324a1fdc4df10910f6e6b7858887af14b42a541bd837a2a9c0dd8acc874f21e44a2847712850d2e1a5878d0b750e9627e82f30a2e1db465d86f10462002416e436781021a1a051c0a31a350d6e0488f1e842f04741fd859907ad08463418588835b07bc1a441a9842a373a019c49d006606a424c8211093610bc4b1403380660ecc10b8210806708440d480330b66194c24e81df03ce193c24d847f090610bc2218445110a257c42a845112c903460d680d0842306a424e8497126d06a624b81a9122107d60fa844883531a140d441f586ca07a41d741a986ce06a401981f5082217820fac49906ce125c0fa8211035210b44b741f584220ecc0fa849f0842187a0fac21103ea07dc1d3835b0cc2108c23141f584220ecc0fa866306ca0eba0fac3670352125c4a18211092a0ecc1ed846303ea0e943348427075d0e2608684d7071211921b3c42f0423160c0d4c4810352126424d83b306ce08444a3436783521a94240844509020d9c0d480330b66194c0ef81e70c9e126c4268451827211447a846a5893621ea240c49709361202291c1af0c4a0cba281c3f9146d0d9e24d8367092e12060d4894886cf06a424d844312990d6e0fc8495076619a41b2842908b60ea20d4c497085e2442068c1a9003500ce24e84990936125c1d980d106b600cc4b8896706ce10841d483ab071719746e24367876603441ad849d0932125c0198967093625c439883a9075619940f4c1f9085100ce06881e911fa0ecc24080330a060ea41d5866303ee119a019c48101a20ecc1b383a909020d6c019838b0ca90d9e1b381e911fa0dc41b9899309d20ff42918a3c8cab126c24b89488c3f0ea41d586631bb5127e22f84610cc63782244c1af1afd120624e849706b624da1b3c35b01a200cc1d98583093a126424b842d12c225bc1b283670cce0e2e1f2853086b7110c21781e911fa126424d83b3088a0e2c4b9865510b216dc4ba84890cfa221c09c835b061634121c5c43b085e034447e849b0766120433e838a890325344a785b7127d0e2e240849f117d0d9e1d486dd08420d9c0fb835d88ce043630f862109ad03461ae842f00660d7424b810d11fa0ecc39486a5093a125c49b849912a20e2c1ae810d006623f424a83b308420f9c22e83db07ca250c298840307fa0ebc4e189ad03e203446918dcb13211ca624e8497126e12644a8872908420f9c1ed83e512861cfc20183fd006e270a394c4970d4b10b44a183f707fa28ca1aec49b092e25241d9810d042d0d6e32981df03ce193c3e8410d91fa07a408684530d4a0df4281849d09360d6c4c78a13004a01141ae86890e2e349451b435b91fa07a408684530a061a941be87af06b61ca43a283f714a51ebe215898886b7127424d835b06ba12f400087ae8d4b140c24e849b142e28d427483f70f5e294c0008e4d06b9140e1b98371132628d4215c025077f13a43d7410d821a126424d8946821b04341df43a58cca0e94214410d885e10b4215838b11fa00cc0f486a508a6178420183f7138228d441089ab0a060ecc499836506fa0432499c4971a460df44c74821839e00dc2498dbd016d178624b8942821b043421445038a06178426b46a5877e0e24215c8fd093a125c49b842b090210c4499893d0b6e24ea1dfc42f0932125c4a843bd884210142298f0709aa0fa20f4c8fd03d215d426e86a5077a1cec39e86890e322404671834b1a4a346c1fe83f7003a00a44cd898b06960fdc68d8821077e024c1a583fd1a36338c21089d313862644094804f0035274e24c849b08a6251a410c3f71426286c4c446558932126c24b865512d9000e24e849900051cfe29883a9075e024c06cc0d9003507a647e84dd0932126c0f48029139e1ebc1a78a25146e1c5c39f8689147e24042298a190842251a0f4c8fd09ba07a41fb87af14a600943a189950e4a24041b98a1883d326c426e8495146e1cfc51f840503d2100c4e38037039e20840b98189030e06044ca8613016e037c3d041e9892e07a42c1473f89ba11a41fe873f0695273e0148ecd0105266e4d2837312f9262e4d38a21143e262c50089bc8e63127424c849b092e25c41b28966877b127424b8997077a1cf43984903824e05423dec277017507a62178942806723f426c803303d21ef4016890307fa0d2c38b873f0e82294a481c4cf09b228fc4e186a50e761cf4344871912020d2c50a83f712d228ca3dec4d90f5e0d3c39fc7170e321a2439e89010d4a28fc51b8a1907fa10842c146a5893a125c2ba83bc8b07126c2c1893e8cab10ec4b845838936125c21d894883d300cc47e84cf09b2127424b81e900521ebc1a787170e321a24391873d1202020c1de8575146e28645128453084210141f441e991fa13640f483f714a61d141c2c71d0695000e39386890e661c5c1c28003069d07a647e803303d211a424e849b092e195448085830806338c38c873d077a15d451b8a190842101449f4655899a136424e8499092e1c9c344873f0e661c5c1de834f0aea000c1c28a6e8b07133c24e84970b060ef42ba8a37138e25a450c4583899e133426c849d09321cec39e87230e323c241a78003070a27942c18a1f12d2283a2c1c4cd1c7a284c1dfc373131d)) (q (ReplayFast.packedGroup 6 0x1c7c71647b580623cba03bce0900ed15161b88c6280ef1ed45568b6d04ee352403b825914ba149470b8d5111e62ac45bd80911bba2bf40bc854480ef35243da827700ee35442c88ab09a932ab413b8291051e354405d8ae88f6b352455687b49a932ab413c829117c52ab67048aac96df184c05c4aad852609ec1468b6f155a09dc6a880ba96df382413b829901220a541468b6d1c2e35446ee8df3160629940bc87b90592209a5b6cb6d051a0a545b74d37824e006a5b6cb6d05223152697c6310c6e30623f3c7e70f7204e43e2441d922a10744134d2789a209d2346c68d1841348e086846499e714ac271859919e633ba0d5c1ab034e006a669ccd312f1347620d84211c66318a68cc05500a207ea670c4dd19c134261508eb69a0b16641ea4c8b804a322a680cc7919f3100c4244cf189fa39da5a1c01902a12cf666c81c503f5105e20b8c98895712ac1fa83fd167912ae2558b4299cb02640fd4cdd841e360266dc391071e14e423141f382123332029c1f300a517ee0f985fa978b07cc5e2496583e625924b9c1f312e525ae0f9896a88a307cc228439d83e60e72309c1f30c2516a60f985a891b707cc46d4cd983e63c0a669c1f31de533360f98d08825b07cc0964cc983e6372a024c1f300910afe0f982be8f1707cc3c5461983e61862325c1f30c95331e0f98ccc8cd307cc33441fb83e607ea65ac1f3038a2f12263cab9047e29221c3c4c7098a0e1c003835e9963131c2de4caf882e073c0a74c9d8d921a2c73945bb8b360bcc7058c9d0b7532b61508edb099a34f2652c4e91af9134e26985cc85ab15dc16a419b83361bfa651cd8909fd328614e83e0993f3b5c38b4c978822173a64ac6031be914ce0168532991703b40514c858b7a131c690495391de3c223fdcd15149511b6401846d0ff521f6237888308da21f2237c46f08ee254a34fc69f122d32060078e7e8bb317646cc4c698b36138c319852d0b7a1e2436f86f104c10f5608e83f907a91d2e27483fd0c621a3c1a9460589de18147724625835e189475a832f1862340c244469f8e962442052c69f014903ee10480fa80a7015c0294c31813a14f41384be9816602ac0b447ab877608243d54be789c2008c5f2c04501e62acc73a4bcd85220f82000c001001204fa5e0c02f1c961bca409c61b0c890c8604783208c133444244451b8cca197430445198a3612f428c43e387c6169c09a47db8fb6204a37cc11b0b361be235cc4e90d710fee27683fa937f13847854033806626fa4f5c03313d52636019898c945b00cc5164a2b806628aa4fdc03313f528160198a0493c300cc4f049d1806627424d4c033135128c60198a30943b00cc50e4a29806628a2508c03314211e1e19e87868a13169428446ff867a1bfa280c1ff0a012ea63d88d1897170aac5f14b599bce37fa33ec67d1a5d28260198a08969f149412a4b3b841e36ea1a4c65d03e20d22142cc81170a0a145f247b58f6a2dea181c43f1dc506b618283030cb606b24f9c32b03da27cc1964b37827221aa580c4e9004a0bcc27f8e550db52bfe197832b0a763b6a2a2c8410a8a210a2fdc5fb0bfe19a2577c1cf15db024c68f42d584fe0b52575c4c30a8d2b2627684df16c12b061dd87ce837b06f46b94abd88ce118430d8492956b13a41a846718542096212ec0a104ba2b022e8c6710ba11ace01286b28acb175418685648b1b022410883770b192a6e1038ec0952f36f41e644ad9b1612b2450c20d016222822a5c2090a9529be341804a9317068c4c54a458a9a0ea2379c4ed1e01177e2ef83048dab0bcc24a86f30daa13fa1ecc49b09320f62521c4e51a350a2e272828b0a9233ac68d46b39e46019227fc4ff0d6528ee3308644821f0ccc0874a27933609ca50fc3190d49286e340834294030c2c4794345841e0d124f9c659068d27962a8819293a719fc7878d5a82db0ccc31e40fd841203f4034c16d0eba01a24cdcca3196d262e10781d48e03081c2808701117925ae105896a92eb11e443f49738cd2116c4b942f986660be2465c8cb078125ce2d483ee82fb0574186817c92cb184c7ac48f791ee0d1a4b0ccf11081257e32c85b0928f37943c18946929f1334730494d83e21974162494799a20b0a2e1c5a507dd16fe2df85c309ad25166f28cd090c33284430461d8cfe187249fc27104da24f629d832e927709dc05c425f84fe097a499c029069d013e02780311475097e155852d1de2001c12f48fd87820e5c66840e581ca124247bc1f1058d22fe77f80b8910f00b41a7488589d2137c62f487b8052216626f84fd1e2502262af8088837f06fc153485585423b6a426c1b302320502130c31f1d220982424c4ed1a01208601683ff1b0d1f461b7858a8ec3033c16343a58b360e92299cd3702790a1e5628761050d0a6614c828d15610a662998b6305322b623d7c1610b111e3676a8f088e8b114c2fb473f98862b6c1458bd8812f025c1d1838e8d6b057435a88bc8e630c5c70b41c3832a0ccc0e14729899a13542e746cb80f601e43dc46b987fa3bd231cc453081d077626a83ee821f367c0ca81310e1a0ecc35c810f013e383207fc20d03a903e607c81dd01fd16d619e815d0d79150e2da85430c710b4634082d08d4b1a0c1a146858086187e26f8e6c8b0f1a0465b439d84da02541ce4583859a154c33b80690776) (q (ReplayFast.packedGroup 6 0x37c04f8277017a0834056811103e6015414640bd848e0a540268a6505ae09ec5aa809100ee007406780df013e09dc05e8037051a02fc084805586ee20cc5cc857f004a0dac5be87ed008a1a9c20d8e6d19c20fe45ce8509171d007602a82d700ee09dc0e683770039073601b80b91e5e3bfc3d881e108860f3200ec83304ee0b5c02a804d048e0a340e682cf051e3cbc00e8291052a29945cc836b16fa13ec0228e730eda1dcc344871f06be0d441cb83ff079a12cc5ca429196f20dac11d8b70839b0a34419827705ae02ec02a804d048e01dc14782b91e5e0074148829514ca2e641b58b7d0fda011420d8e6d07fe100c1fc8b95173a2e3c0e6850885232dec5bc85770ffd0a3e03b87b11e510a361238b03052a2bf2121c36b16f9015613b82d701760134123807700aa0a5412182451aa1090e53280250485015613b82d700aa02ea121cb8914ca03cc5cc8b8710660dfc5f282910a1601641478397099210842168435085e0a345c74055848e013452e827700ee0b5c5bd827f16a20ae402a8afd00422dd42be82a91a4a1c843778b7505922972069c4211aed013616b807704ee01341ad810710d10136121829504f60b5c018824704ee01340838be6809b0b5c018807704ee01340698375019e01b4689801b034e0b921bac2d700ee0134069838685cb344c1638663004e0cbc1728d4a809b090c14a82d70062091c03b8277009a12f4067810506e6036c1e0809100362e245be812d06ea2e041cc891b06fa2e1a25ec2d7006209dc79783c184860a5413d824716a9090e123824305ae041c297439b805a24ca121c2d7048e2dec13f8b51012200c403b827704860f04067810500da344c163801b034e198c1cd43c1848e14bc16b4387806224ea121c24704860df45bc424385ae00c41238b7b04fe2d44048804d003601dc15c8b750afa09dc26d824301be0414096837301b62dc427d837516e62ab429583c10e761a2439183870d890dd6048853d1aa618241ca424385ae091c5bd827f16a2024413b8df3048635421adc55f1dfe3c7216bc24715610aee0318f270d2a12f4742429191963c22147c22b10160964119830b0e9a1fd2146c809101e1f0440383f707f208cc10386750aaa1fd213cc7210dde0b5a123c077051a09e4148828f15d22f8c1ad824705760dd21cdc39b065d0dd65df8de501be0aa4276837516a62a421bac10706ea31ac6318eaf0db61cac76886aa857701dc123835b05220a3413c8be3051e2ba415d8a9109da037c2a246cd808a3c9a355ccd118cd0aee15d80cf012200c402681050d5633340968b2f0f1631ba123c35b05220a3413c8be3051e2ba413b824706ee31ac5df84ed0f6a2a4402180f31e4d091e1bb8247152231ac07984ed0a8b3c9c022854486b70a4414686cd177e01dc63b82a906b62a44375c515059e3c82366c6eb05220a3413c8be300ee0a3c57482770d9a2a4415c8c77100a04244bc41f383e60c8468c497981be21b43268c62900b02fc366c2bb057231dc2708091006201343558105022a33340968b2f18de02f40d883f90d991e2e1fc88488dd70a441468277051e2ba413c8be300ee0ae41ad8a9118ee02ec02a8b2f0dd6008c67f88490d8e0ffc1fc868918e631bc0e68d1d0a111bae6808b2e80ab02443c581c900aa33321adc6eb04ee0a44146827917c60a3c1ad8ae88dd70a341488c7718d601dc2c08291051a0aa40178e2d12661c8427d86ef18c60dcc54882c981e60b5a11dc4fb1265068617284d681c719fc47b407784ee08ec55981a100ee09142938ab101c609ec14a8a6516aa2d3476d804309aa0b242c8c37717110b26079802500c63c9c34e84e90e422e741a683f31c6d038e11d8077048a2acc0d08a5d16962dec021859116ea0db45b88a430f6e1c5c16480e28b2303cc3db452f84ee2dec13f87b516a108ee0d08ab100ee09dc559852f0b2209ec14a823b16a916462978ab303422ac403b827716f609fc5a8823b9db6024413684d10b22042412a83110476236c0d189788b2309dc76d84d509a202441368255062208ec00780170b223a744cd452f95660684558807704ee1bac171852f04f60a545aa8edb012209b42688aff04aa0bf446d823b041a380a297cab30dd60b8c0d08ab100ee09dc5bd852f04fe2d44048826d15fe2db412a46eb83422e1c2c5807704ee095418c831103c23914297827b052a2d545328b8916fa30c40798b8107522012297c1a104ee2de452e8b7b16ea2dc4079827f0dd62d44661852e956701e40d08ab1006209dc559827b052a2f9e7978b5495670684558827716f609fc7978b50955b2dcc1cc8b709267137c789452f98622dca28ac04309fa009426f8514849f137c7588932834306841bb81a100ee09141278291051a31ac5488bbf004603cc6a441a1852209e4146807704ee06841888f4706f209545f18edb0122134426a826d0476003c00b82eb133602f228ac6d30a2a0b2455941a185220a3403b8311034209547228a9118d631dc5f38c628343332c13b8077063207840188079048601c42978c31012216441b9826d0036266c10781a1075204ac4b2452f84f20a342978be1155a2e82665c07706220a3c1468ae515ce332c12a8a491c8a2f9c5714ccb84862ae4556c4fd155a332a6a4c04300c61a743908e2c96db0bf47224aad8ee6) (ReplayFast.packedGroup 6 0x24364248b5a91e32a9c0768b1a8cc7027433146d385561b4a474c4fd19e5232e675834e9187204475a88c2912f133c1144053828a0714029801a911f0d3c57589328f67082410187b28a8f13942a38d248b8b17042e284d690d304ac17545e5803a1792429c4e516a50c164248a5885970b2c18241938aa6064a423c12f066115a6208849287e312441f8841886d315a41b44833875a35da1e0c3c11809204e0688466901f15d4591480b8256006a404c16906e610a21e0c575180d0e966638150871b0f041d242bb85760e32403c3f5163904ae097812b03f5191e27d824e8b9f169c2e745358cfe191a15dc53505751f761db87dc900b228c229819c8fef114c1f547f5805a00a455343b79a2a1ffc1db893886930eac1a483a88e6f17a428b43b59212244c1da89108a772d6c617873716350a5e29d8537052d1fb648987e3077624423f0cb45167e0ffc6474663928e198a310c52313a6266c248438f8f060e441c78621052d0ca632d834285df0ca473782ee8fbb1ff449b83b912a9100658d8401185d1f6e4578ac111591f5e3eb8e528cc7238c2918e528b63199433185b10a611f5e2918eba8f8730242018b128f832fcc617879d16351ef61658d908f6f0de44344105820a24340af88368f6b217444e8333111d1a3600e868c8f5f1fdc44847a3803a39e2263c2b9098d1e760168d388ee700743d74281803a0a023a6c01d1c710b6600e82d885a7007416945458ce615121b6c2a106d91d1e10187a2869713a41a540a3804a028a145c52d05151ad619e86b48a8719cc2a1473f880e171a0b0c01d02c1068600d81a703411a9e2d386a6892b3a4c3a384948e77059c18345af8b5e02d43ce41a183420cc239ac84710a604c440b44bd8e2612f46d5472b8c92204c24746ab8b8a35ba0d0c26b03420cba253c4a70d551c4e70284908dd705a4210805a8d570e9c239847511051a9e2d281348137026c1c740ad814e02b400d46478c3619a2304c0d108c118060228043177517f600e8bcb180e0a245ff45e59596301c14f8bfe850f0a1c00e86471589178e00e87e0853b007456b829f187d0a6600e829916ae2b3414e8c168b2337347884589803a1cfa082c915106e3674488406b820a01aa2bfc4031d7901b60368d068a8b19d4336897a80d70404663806a8a7b3d4c41344ed89d213b42728b9c8a7313c46d84321806e0c821f8c12d07e114be0538dbe8a2b19ec2c44293802a0a4a26ec26d04de0044266822889a300ec3eb44c783e2131a264c109020607ea263cf5709a2236a25ec4930922101424444ab8fde052a23fc40319210f061ff84aa874b12ac2018c88873711dc435439991f20c344214387922a23c4551891c86eb24544218dff11f10db601c8f2e86bf101c74642e587f2100c57a42d7825a0fb2167c0db1d750b2e2f285e309ad0b2627e8aba858f034423242bb8a7219a214bc5fd0c0219a214ac12d0b610a4e00c817084ff225c551427b812a03720f0c4271cd901560c0818703f501361a0834303e236ba00ec055003a3542013c5ef09ba0e9200ec01d049609241498277003a0924125804d007234f4266802704f63b6c3b08f2e839b0dfc210844880ab013400e82770e620154278824b0a4a149c7048341068607840f681ef03e2196c32c82c7061234f41148011002609fc47481cc84ff3c14138832f03e7135417540558e62013402a827f052a1a941a0834303de196c340830911d207ca14ac01d04920a4e026829305ae0aec1678297059631da13fc01d04ee01e42ed8e09042a3cb4188834702161964065873504da09c419784cd09aa34a4114405584ee015405d427b809a09ec16482e505962f8413f8c7680ab0074026827701be01e470881e11a7a1d842668edb04f60b2402a82e484f709ec14a8ba317da0b2c538435b86ee044a172ca9104fe29b202ac04300aa1edc5c542d795220a5c52442cf85962b9a121c24315c90a4e14a8293149a2bdc55f82cb8dd60b2c28a42c9974209fc5df42bb95720a5c5df429181222bfc136428f89fa0e6a026c01d0482013213ec67b0a3a1912026c04d003a09e611e8d50848f1964197424381de03ac54542338abe0842026c247009a007411e823f03e608cc35288f31c2e0d041a181ef0cb61a043ed824304f20a5c5488c7701d617bc62c829118f109e6123801d009a08ac13c828e8487090c13e8c5705231b9c1834233848e007411e81f3009a08cc3528e1706861a04474427984f2007213ec27d12290a3e5738ae9098e2b942bb828d81e61ffa13ec295052611fa13ccae715d2131c2bb8025126613ec1b58ae283e707cc14a829315c107360e6827b05262b0a123c01d047a354402687bc84870b3c16587c3066a1f720f9cadf052e31520e6cadf04fa2f7205ec491092604347a64077957a123a026c01d047a382200ec01d04ee0b5c79b8dc1003b01dc00e804d048e0aa40e68a5d16961bac05e8af916f1073603b801d009a091c154829514ca2d343758b990b2202f60798055804a010c15d401d80ee007406f804d048e0aa402a8a5d16f602f413c8a42817b1394123804d14ba15f42bb8f2716ea2de4022836d16e1015600e80df009a091c14a8a6500aa02f41bb8295004a20cc5cc8713048502f60268077017e007202ac247052a013453282d704f62d5403b801d019e))))) (q (q (q (ReplayFast.packedGroup 6 0x228c61c8a7b0d0a2eb20f0c0df1a6236f4058849308e616e410a83470cb21cc423f884b0b420cc44f981a705b61e5401e878f03c229523c7caf110de247448a87011241168643788ff0666248223fcdc10fc20e3423f80b50aee21d21eec3dd1a1d07360e6813485af109416b451d8c6a34bc62144dd987618cc61e422d803a31c463a8bbd18e63194636857711d10416116859109ba229c11684dd0c9216441f98113047a0c2c00e82151c0e34c4085842d06d604143c7822311211376116859107e6044c11e80df09661efc30e85a10622176c6de851d09ba0a1c3da47bf803a22442d0c113096608b42c888011e5a088c15282151b7a0d1c2d084a50cb2373466880e48f67138c26d8c40820b044c1d9873101be19d408284270f6508c627e82308f6739b40228043178508b67968f1b04591dce1ce87b2845b38443988dbd062208b21cecf57127a0e720a1c861028516b61738cb30b5a13541388330848713d4121435d8a46349c1ae453797aa31045fc8c3f1642100c29b456194f630e42b08b5e889b3044609844d18191a3e1c688948d1b004c44b46479db60a4426a88688c8b3184638889d16ed190e1b184e317261efc54e4625953e2e5463e886d1919134e26584d288ff11fc5a045f9916629fa16ac5f905aa39b430f84e518ed0b565348a8f14da2a4427e82d48c3b29dc5d380430bf329dc30f8c148737245c1cd89108bc7178c79a868c88b3117c33a409b88b2026a28ec61d0c4a1242273c4e90d1d0d8e5508b9709ce3242174c1fb02560262145c8691eae0ba2137c56f06c509765d28bb1176614dc5cf40bd982630f461d8bf70a6e2f4a044c0bd0826022433d86430a3a1482044c5250b16022405e8379078a14942048413087610fc2b686831b6e08444468d830ee60bac3dd850704dd022629280bd04ba049c1e28409082610ec21e843f04ee36dc108888d1a8a02241f0426f94f630ec56a828b17a5097629280bd087e09bc3418db70422360c29082eb0f76156428385f904b909be29280bd08121f9446540bd99da1a0c05e83770a42191205ec683017a3d0434183771b0602f43b9836b079215b4188826f19ba189433a849115aa30e43238c1c84df02f41bb86831b0608442ac826f0f670a1c44840bd9b6e0ddc1bc843d04ee0f242b683f30d0614841088d8306b2156c04487b3116e224c1ab8225044602f41638675163e29ec61d87e918491ece108808906b214843d988a7837a21aa3d9cdb5054a07b44538712840308043d9887e91973bdc10848b394d629dc540853714e522c63418cd4915b34c422448ab8d8639b212ec89110d61f8c469825d11f5227e05d80371195223634183471b6e07b4175867508c3336c2304819922a206444c8aa31119207640e88ad1166227c4588565115502f66da8db703da02f2116c22d1229087664e821c949320441c8492d88ee200a2cec59d06a121f601b8150888f10fc22385ca8a1b196c286460d8c1e183449646eb89be1baa33ac46f10fa21fa236c46d0ff90ade48a890509520adc1998675124925ae0758aa891870544714896a88e724444858473122d09ee15c827a8e93334c64046eb804a2922237c46f0e910bbe66888c2813302641774537851231a2263c1f7098d0af629b82bc801f003c3754ab1806e2cf2556c1ed1969097600e825c95330094499493b927609524a6c343129a0d02546c3430682197470d4975914a2e1246ac40912e922764368a8c90bb22945ad4847912a21bc19a892085d7004476941498292051400d42e985d6211c17445d7922a227440c885d112a223446a85d692d7048c21448e7883a315c1668c588f67081c3d9485b8cfe239a050c0a111210af615e8f5682c70bb4659816312d51cd642d8a9884cb099439a47c980763362173c12b05cd1d263e4895888031004614441f8ba6057c3a4841e951705143254a719a62124a532c4df1ba924e606a83ae908303441ae4827964231046528bf8881721043dc82cd104d0e2e20585c680a7072402941a185820e2c16140ef81de24e204ece53013a06824a2c9451ca508b6476883710d6245c116890a91b70c4446d8254920b219c40a8aa310e523ae6ba82c08e6b08d400d44a991d620d45518904856f0adc439833312490ade48a84a90e6a1d6c3ab831f0dfa1c1c15b83750646219a1c3c387109529763f18913059a234a39ac4a90e6a1d5c551870711f2219c6cf88ea86af0c441ab4a4d8cea17ca19dc33b1e9129266788754906720cc1bf49e587fe23122c8cf2d0b223c6a405c2b9046a0994405497b82961eec0918125099125e65868b2d14a23cc458349758842358a49dce4506fd249e0c5890291a337bc1e647679d163a822c8c145029216422dccc13177a2a345ef8f3118e10b166ba82c487c30f845af40d98aa61d9a06ac0d501b1143632e850c83972ad427485b8838f072c0e381fa902300445a145f79bd232cc2d688108657249c4688b968417082c49d40b59d6a17dc196832b0b5602d24aac20713c9251e0d28460927707646aa82ec924f0ff41fa8b90920f245c435833311f521d643a89270666241a465c1c916dd152646585488c2f00543c144a7894e25d44ac45f18cea3c9433a85f08487185c32240ef848603bc0798a4892732b3460780ed14ed025604a8ce49237306460b86311825) (ReplayFast.packedGroup 6 0x7d601b8811074a397c22480dd06ca230a0d0c2790341055e02b81f9113d02f605d8057806e1cc416a80f9006e02a4168873101ca015a054c731062235441758e950151015e15087310516015a054c31106521cea02bc2a10c9202a41f987311a62089416c8037026e1eec0e281c9015635441748db900a632dc545830b0496143433586590cba015c17f84d70a7e336c06a893903f60ecc0ab869f017a102c54d882f0fd502a616887311a620a8401b814f10fa38a472f81c50392354465b8123047a196c32e81a112ca02a40fa42ff821a119c577846285d307240e78037151636e4475420d804a0832173c18b1c2d0b66352818b1b6e1eea0ebc65b0cc219940eb42d5839e104c73e8c98857b104c0a641a383da07dc0d187c8856f06ec410429b87520af41d542958356355a148c29301290246309809105fe17da145c5f71d290a0e398814f01620a9210fc9bf02f20a0a011c4eb0046087a141ccf700cd06b662981ad16d62f345fe41ad835a0a0c6258bfd003a0d041a18d5111e607b432c832f0f6906b61418c4705162b741508bfd17b60a446288241176e0aac50d8e17129a06b420e42918506311c5fe8c530aee1a941a08a1b0686385c0f7865b060e315a145c28b150e08fc5db824d18a22ff401488590aee314a145c01f18a62ff41068c51051609045db428b98a62ff407588528507314c1258c5104922a1c012820d17f9099622988e284bb15f4116c4e50a9108362bb84db003a2a64261854883c3092401e41dd9b823cda0edc02d00522aaa0ebc6690bf6368c0ed41cd8b4e058c48141c7838e19220d7c3590a29069e32d8a3a833f092c352417b8ce6107a0b8c2d703f5059e3a883508297048c26441499b82022207fc207095a05ea07cc4091c51039666b8415158d03262068e28815f1a8c07c40a98af6112201ece110079015e32d895e807b00f402b835a807b015c08980a900ae00f410a85db02163cb440080af09a21dca057c05707960c4405483b30e620a6412a822b103102a602b8f2d007a1cc41538c9b054a00ec11280a9029e20447148903041a075c450866306ba02bc6de848c815f083479684b303ad02a639885911a8a3a541e58dbd054a04a4398859105d60fcc3318f2d01be08541a385db0cb20d7419780e50cea241c116861c80af02a402b856705c6091401e824b006e1cc46e080df015e12ac3a4820d014e073c6678d37015a0524252829102520a0427688951a621cd419588a906e218ec3c040af8152015c01e824b016234c46de8227015d015e0548245007a092c01b873101be040c084897b155a07ec66380b1014e059c0b4815100ae0fcc707864709da178c44840a981fe00f401b8731015212ac190820d014e073c3248567199e04443a484a51b9a34dc0a48129073a336c2308891003a113424f8c4305122f62054c0ff007a1cc405480b102960dfc064823d054234c41138dbd02520b8c06f8ddf08c219d416a85b88193095428580c881ff00f401b873101be040c084897b155a07ec66380b1014e059c0b48151015a015c1f98d191c1e095432385ad04521364448801d115617e2057cdc11bbe05c201ec03d06b600f407f80af1a62092c6e08227112200741da8b5b185a303c14d853a815f36f401e824b054602bc0588d311b8203fc10a8347044e342c32c8cd11b9a03940b8c39b076a25d207fc377007903261718215017e236a01ec31101fe00f405f893a80af015c0b8403d86d60c4410a8e0701fe0954115803d0192042c263828307661cc41e58818819300f418882151c0e03fc12a8d311b7a067c1fd822b07661cc406f88190192007414080171a3204d47218edb035e0fcc0ee819c833f08546de8d31007a0c4470380ff04aa08d411580c987f6040c1d9873101be206400e813507e6228c224852f092500f607f82a70622085470380ff04aa08ac1858103015e0a8c1a3865b0cb213d40cf803d05ce0c04174403d842a0d1c32c8d310162027c6de82771b82037c1cd80c90c420cbc3228625034e1e5401e856106c6190c3198eee81930e6c1d98731056e03220cfc80b04ca0a5470e40c98e620ecc48a8905095206541e387311b8224541cd8905095215143e6891911b220fc491892511ea12742a880c903fe0cea09ac3051092207a082c4b3114503fe0828039047a03fc10a8311068e196432e8761033e08a426584cd099e215414581cd05c6159c0888dcd07ba04d20e6c3f301be0734448801d03c1067e10a83470cb236f405882a1033e0b8c198890704b90b566de8215068e19641718331120d09761f980df0c3a21844bc82d9005a109c2ce419f842a36f4698819e83c314dc12e86850bf1067e0e681030162067c48341cd87e6037c1b582d50c0229a40238a88833f3ad405480b1092210640968795001e0fc425085ab065903fe0828039047a1cc410a8e07062234c41a386590cba1d8407f82e30ace04446e6819f04521334267828b0399067e1718215068e19646de8d3101be02c4150849308e60cc448385b881ff08541a3865d0ec219646de8d310072078411484cd099e2154145847f0b4203fc0cf81a507de0e34347801d08e602f22d0c215068e19ac6de80df0b42228c423861c8b431cc400e85d688ff1cc475384930992029c0b4844883c336f469880df01620a84249847303c2)) (q (ReplayFast.packedGroup 6 0x1ebc48941118226094408841e19b821842087c6ed0b5103fe04a827481bb29fc0bc8b2281b3397c06e83a4819f081c0ff887e817b03fc067833b036202f405881e0819f0cec06c8dbd0fa6098c3988e11106e23b448a891711f6183c6e089130cde0b0412d8215019e21ac087827e8583175419e80d9019e1ec465c82c112121534115849d16b10cee39888370676244c69882d101b21f4c2af86830b1e23dc1d9822b11da24445518914867734c448882d101b2098c3e98497040e0cec6f287fb0eae0d6c6c7886b0fc623b447d8909032a0cf43d6435b840e1fec3ab8677092e245447688fb1212245c2ea8dfa86770b4448a856d045603643e982d11a620cec55188ec867719dc06c83b712b60eec2c08de506761fc206cc0d9143e163406c427f9a62244206cca5d01b203fe00e889081b30d7c06c80bd8162164405e82a681b321ac06c8731106d0366708891512260d7c21d89111b7a245c10a88d301b20d6c47640d98e8e1d6c3c985530ebe1d5c23b84970ce60c3438085d502ba09fc2f58e23197a036407f84fd0a26182c37c435f86be0d940f0ce1106c6363c2e583671aa2078415343679b1e00746a88e110e620c44698881c86cb00741af8363016222421b1ce110e62205c43c88811b7a220c2db814f0b962cdc0b0435f8e6236f4708835d8362053c1ae849f0b9605821aec8370272242a1adc31106810cee115815485c3149470c42ab8b161f7214dc4371ac50a162d2835e84d7062c07c425f8392394c4a282b9198e192a11cc2e1047209a212ec127082d082e770820b1205083606d8c31053504be597812f04d62bf2097c20d14a208fc097416f8dbe32ec12f412f962a08345288b0704ba2cb40978373164d04be5978577003a011c0b7812f05561db43b88b0d0d121de4662821d072e3344594425d841a0df4528420d965e2c541068285165e009419d8b1504ba14ac594852d161a03cc2728d1b0e321cf42be88fc8677007458a426b979a2c520b7c16f025d09a613582690f79036619f80d883cb06fc0f282a6865b07c41968039067637340fc81f70d4e181c6958d3e867707c41a082ff065b040401e4281985630047318c2e84db30ac27d8c1a84a307c4128826d047a0d02136c25104ee3adc13b8251020234f427881e104ad0946080832d0676094401e826d1b7a1812136c2770502033c065826d03ee2bfa19dc32d03e209141a0432d84ee0a040678101019607dc49f832d0ad6131a196c10104a90cae2f7816080eb1754526406f80de01d400d432989be375a192c11b02750c862d28968860f1084738430582f23af2180cad901da30b217fc18b05fb181c07242f985fa2b6407682f885fb0ddc07542f986ee30b2075c0eb01e62bca177c40309d23a3a176c1b1059d031621080c4810b138c2cd8021051a338c387862d0c521c5c042871885d700b4201828c859f00e41508e00856310140c040c5880a1fdc00c83bc810b1e7465281ff0de23c540ca8e0b0b36046c201802d018a0c9429686c5010a0b3c27b8786810b00fc0428686818b175419e815d023600b4385870d0e121bf43c981eb0ed23b7c2f580c509ee15bc29482b10aad0ba60ca863d0f4e0be43d28367007e07aa16cc57718790b5665885468527100c14942d3853e0af20e8c20f03a10b3e2da87990bd50af631984e319090a4e274811b0b361c52146c4e715690a2e6a98c310a460b3a130c63309c614b41eb87770dbe1bc42cd8260850b0ddc595420d841a2cb213dcb1505122c2a13cc2fd195108b64548dc11dd9058e0938ee102a20bb417780d502c5052e01b81cf0e620af4092814b1cf9003e00a800e843b1394677412f89be39ca028c05104f50266097809883d3136c4474053806e014a0edc2070ba1067e53e80ed1855060671e845309aa025c1f78efb025905860b0818106e22d1a0c0cb4902c20dcc0f4416183b62cc45a48b39033e0df40b08b47160a15d40c0419f843a2d2459c819f14ae2c942be828c843b2cc406f821d00f20dfa10ecb4909ca0df43668a5683b70de452b8b4906ee076c5a340a389be028a003c0071e4d07d61ef838881473c9c00380a283430094116419f9692067c5a381a103d3295c0edc20d1649067e0ed819f1609076e5928bcd169106860ed81a11661076e1be87d083430584582837d168e15b40c0cb25005e138400e821c82c32c940c08161003a08fc58481a1161e0b0c37d41a186fa2d1c11f8b0903022c9400e8b4909b615dc6ac87750ee21bbc3bc8cef166630c415482d283032c9400e837d168e137c5a48577034206040ed41a1964a0df45a38b490aee137c00e834f0a921c642618e5883030a845878e810eee1b7c65d825f047e2c220abc0311dcd051e3338ea5076219840f4409181da2d4a044c01101262102025c0bb006e02e4049841308123204304814701221054216843b0112122c0254089811229ba025cc810392071444f81f908a200dc79780b900ae0c44025865d13661f74448869f0509024601b8ee7030202ec1b583770876023420a84090122012c537865d11a102460e4808d00ae022404884f502ae0f320c0c0370171055e2d883b08153246c28e84dc80af0db402b80a90302227a05ec2491aa102a605e81c90342161c69883470cb607d421680bd0392015c01b80a9038a055c0fd82930171) (q (ReplayFast.packedGroup 6 0x48604d838d0242051c1bb89c4828f003c0148499092e020a04fc09f07fe02b60568a15038e048451e4145838e2712090c4df001e00a41ad834e813f02f44dc809b8006027c09081450136051c24385a51aba10dc0a741478006027c2d281211aba041e21a85ca813f04840a28107013604dc1c68003093a125c32a89371286027c0a3863f08ce07dc1b586670761051e09b809b020e051424b81211286027c24e89370caa0e34249836b028d027e2448497125e000c2d9865103c6077c3278941128e256404f887e828b126424b8951020f0e3424e849b078610bc49a409b871a026c1e1809b0242127424d8107029e10cc49a41078006048404d8d8f088a1ca4524409b893a125c49b865501360e340018499092e0e841d1839f020e05142078df91255051632a8137000616cc32981df03ce193c24b89291bf2339c22d845d0bf6015418589571ea2213a083c38d07460e840018107081e116c22e8137000616cc0ef864f092e17ec02a89570aaa213a083c38d073e195409b80030b66077c3278497020e10a42ee89570aaa10dc4274107892e04dc32a80030b66077c3278165109e155421a8956815b0dac1c6409f8666070204dc38d0006126c24b8cab0b4e3b2c090809f0c72058c008809b073e0f0c6fc89488137026c1c88cd10c45027e001838d19563b2c09081070022027c2d38d5d015a127424b842f123102b60018cab0b4e0e347658121020e004404f8d5d0bce049c1d0843512e619fc2e5409f8932126c24b8e13013e0e7c1e180ac8243105400141078b4e082a064cecb0b4e32ac2798ea3007612c40d18df5062a08e46ab40ad9bf225c204fc003093a126424d8497072a259c4b184311b45025e0e68ee0810706e423e87530e3a0d3203ec9010582264a039c59f02420f62007c0bd133d000e041807d001e000c1c6807304fe0ff419d8a3f135a015c4ea80970d8e1a2416080f4812f0884505408380fa0094041800300fa009404f800f015a015c0648037147e025c5108ee704ee3882041c27f09d20d4438e87530932125c041847b0c6a2832056c00300fa009413f81070159032613f89d501062762056c27f1386020c4e3407d80060e3413f807d07fa032203ec07d001e000c13f80ad147e26440aa89c300ae275401780971442024c57681c5039219245058cc90c660514490415580060e3413f802d06de28541af837b147902b613f80ad005a020c4ca80c386f20e32056c00f00fa02b4061805706cd030e1c680b586f22602056c38d04fe00bc0418379132901f613f84e9000601cc4d889ad07fa01f43a98384801f003c056807300f225f2056c0b50719003e061800300ba1cc41c6807304fe126c0aa816707fa0fdc19d89ad146600dc08481030a0a04b44f781c5103602b4324801d1416346400786331181059e012838d04fe020c1b58a15058233d455a408389d2020a0aac9c7071a01cc4d889f7003a09fc51f83fd006e040c084805d0e62126424d8155146e141420481c5103605c445d83e511710556215827e8187000c13f81370186008419d810782ce041c0aa41c786ee0e320aac1550719059e1608cf519c505561b58a18820f09fc27483510e3a1d4c1c6807d01eb0dac50a40c3826e000c1c6827f067600b404f80b5820e02f44c3409f84fe13a403989b1135a020e0b3807c8007020c1c6814b01060e341bc838d04fe02d41df800306d6030a001c27f016a0efc1c684b30006027c15889c0813f100c671809f01ea1c5a001c27f016a0efc1c684b309d2000c2018ce30bc21c5c20280f58d120b044c7400392fe26f400182c081870e34259827f1376284c50c8403013e025c50740b5804a00b44bf408380e6020c4cc8073005a09fc201838d06d626941af8377135d027e24c8497080a114c4b74097932e1cbc1a9408380e6020c4d58073134609fc1fb8a530e821e2403989b109c633a2041c073012e020c4d3409780e6268c206838d0932125c22982650e8a03d4061899d016a26842d4831f097224c2041c073136214ac4cb87230eee01cc4d8827f13460e246904073812e09fc5188073145618c41b24073812e28c40398ca113a101ce04b827f146201cc0e38a29080a138c04f84990936125c671840301061c5c38e84530e8a1a24378876b12da25bc4fd84210866382c7138a1102aa215a039c09704fe28c40e38a29080a138c24e8499006604a401d8a09053e18cc6608a1d08a61d143fb89fb084209844f08cd1051624e406d855d06b223944f5807312ee0b3440641c7805227220aac30d03be079c327849b038e05546ff8e331bd9071e24e849b0435025e1ce836b072e09fc27489cf00520e945128a1906be0fcc20183fd138e28fc094845309661fdc04b848d091e10940e343a589d2273c0148d250e2e1c7434487531202283c1d2873914290e9624c849708a612cc4a8439d86d600a41bb8379142e29044c98d2519ea0b021cbc27f00520efc51b8d250e2e1a241cb836b14250e5e48082c1146a0dec4c7438d817a27aa1c4c01d133d020e4d48a1d09d2100c0414367817a26e21b2c499092e1ae41fe88b48107020c3978ef486c713a455a87a90e3213143b740c986f22642039c731006628a403980c886bf2ad41adccf512010cee1fe8403138508764cb8cbf04390b0624e849b121d09fe05e89f884a3) (ReplayFast.packedGroup 6 0x1b740a6851b0906112200bc03b07e60c8427980c902a2075c61382ff0032005c09281230e760fd412b8e45185201046c78eeb0c8235ec0c382be8083325c2e585a3086a0da42fd403f8a1e0dfc53c840307f230bc6138285013630040998bf3008200fc1798baa80b329e40128c010eaa1c84357869d00b22c6c0bc800100c90166287837f180229e43aa88ef1756142c02c87170e82009401d821d185e3a8c19084f3082a309c06481d717e638ac749841b0896054400c81231a8e2ea441982670725054620a815302a2363c22341c7838e2eaa10ec5ef06c5086e3b387548417082c09b81d983b221aa105c285184e181c2088d3b1b1e0fe443741b7985e309c1be81b704961e2c5ad41b7984e0fe408e8a79060a30020d9c30b14f200840bc81b304b22d6c37986cf0d360dc40dace65183506ce0e38bab048201066158a7902f22fcc08d813709be39ac65283f907e6231c6178c270b4a00fc1788041183604d602286b28083034c2108e451cce0eb201fcbf3023605e4607802113d200fc09d86a90e060c3a01fc179004206d40d981b7007e1a64382830e807f0194033803f008204d20e3cbf302360bcc1058a79004205e402181c70d2a0192105cbf304162d6c17986f3043a1b1a105c24d18562fcc1058027185d082e287830b0456095c129820b17e60bcc651821a841713cc105823f17560924600824d07f2309c10f85e911e60e2a10fcc2b09be2fcc17984fd043a1db428b421d997613fc10dc3731835082e09b88c7049230041268c2b047e2eac5f9820b09e630a417988f30436177c476421b975630045f982f30236253c2e482cb0b26169447c82dd184e1bdc24a86ad08e23a1a105c137185e10042dd41eb849a0924168828111e61b9a0bfc40502fd079e31a8c0e83c7382450d804d11cd077e2348d230ce9035e47985ca8117358c0458e3a80b7184c5b7801b0546016c06b8e5a839b25741dd8958838f32ec3788e891be10706220843907d906e605e8b1281eb1c2407a41a3988617bc61f4185882205220c0c3c5116105fe6b1808b1a0505c601d84b11b1e054a057c0af1059023605e83e0800b0234002881082df0f8c2e440eb81d60c02079c8f101e625aa086c10d08da3be43e3892d0ff9059e2748862810b149c71b4003800602120b2c00305d1058e001826e82ab000c35a414b800616d20a3c0030ac505160018e22826b000c35f4127800607aa090c0030d21042600186bc8203000c32b40f580061da2062c0030ec9030e6008b1b04da29e460d872d1c6102e61d982aa815b062c05640b5913222243e58583113502b60c48258812f15d401281e881070fac34683e880e709f40d7403393ca201c46240318c9a2b2409a402b820209541968256801f0d140a7400582fe06145584003838e00140018083114a2732001c0b50106025c1b589d1145a2814007800314520fd4424400380060c8404d8033022a0ffc71a400f86d628b405a808313a2138404b8a05001e000c0398a290642026c019811502f2087c01580df006101ce05c803302421bcc72380728137101c1834097816a020c1b589d1145a026c01980b9145221241ff8a2b018a287404b8a3081370dac04189d1001e000c0c58321109232bc51483f51455020e05a805d000a000c06181270106104404d8a1113d600cc05c8a290b4a10847338a1d015a28c204dc00308220014007836b1376279c05c8a130302283c0568a18810702d402e81270186026c0028109010603d2084ca05141228ac0848032824f026c0078003082a015c75186710505042626f8108810702d406184df01360014041836b1376281c501810982f20ffc0dd85328187001408440b5800a030c4c4836b131902b600e85770439026e001800f049208f468480ad1326261c04d8983130a265437485770f4502b6056800f0006342411e8285016a277c05c89dc816b001405a8109942e0dac51640b5817227b405a89e281730fe44ed8754816b137c37586d30aee140a056c00f0006342411e80ad010627144da89b9136e271c26f85770da502b600182ff0065026e0078003047a34244c18987130a05bc4ca409794861cbc4cb4083801e00dc00180571d461cc4084810301622f1203ec0370252347c32580b8806306c473e4005800a00c44f6838d146e0de44c782c10d121db44128377146900c60188003080e169403e84df09f62404344876d00061cdc2e6407d8006101c1c6800f01061c9c34487330e2e38b403e837713ae271401c87311c5101f60018407093a12640168887069a12fc1ff838306ee003c03e8a2280630e3400184d909de13cc01886890e2e38b468d80b480fb060451e403186f201f2002c00507ea0fe41f983cf0062026c039403186aa00c4056809705821a2427d876d138e39444dc4097801e000c24e8499093600dc090814b13fe32ac0938ecb012e37e470980d512c50486007800313f6097451540ad801e051401b80ad0296073c77089fa815b000c51e89ff013f13bc64a4031815a027c007803103120de448189fa815b003c4c6897f0296264204fc3790065001600287170d12020a002c4990936026c1e983d1000a13041a8409b8e861c94041c90101060b0403e83771319020e1bc837d1459003e1c684810966027c00780290932125c056812101060e3404d836b1375)))) (q (q (ReplayFast.packedGroup 6 0x20da045c3f3035a20ac540808b003a0c7419b8a92814f0ffc09e40a189e6173a04ec94b0ff20eec4a4407b91be23841dd87d880e3208c53e4055896a12dc334845500a900fe2d389d28033092403d823f06820d0c0f7865b111600641bc809c803300640388249068207bc1a1865b111608fc03d807900ae0584150824d007e01aa04ecc5b03c6000a01fc03f1772302462f8c5d051d01c603c8019049a00d41bc8373049201c411f82251aa2027201fc65d0d020b0c62b88e7007d02764798d35068201341a182a503da07c432c865d0a1a0ebc04e871303be02e46414019849a092403c837906e6006201fc5751881006600c8d350fba00fc106834902ae1622035c06b173a0934466806b173a02846218c9300f2015c57d802901ee216411f8bc881430df40b0802d19260de41b98c8718fe13ec6218581126501f621f829a80d70864621801d09da3b24364868b06fa324c1bc8373190e39d463f4059814221aa02ac05500b1016e29e88d6800b083c0d28b3b000a0752029c61b1a65014615a86e10565012e553840315b500de62084031641001618c800505ce22b4028804b1b6e07240e78db9038a02ac66480531516015c01b843b04aa0d1c1bb865d12721f7400c4051882a0142002c42d05fe0014028c0a700d600f2002c03700a2072400283470cb60b9c0b480f907020362028c051039200dc1a3865d117d01460588057054610b4058805717d202ac0e781c5039200dc0568347029a196c32c8cdf00a204a4210807d07de332426a805a80a302c402b81c9038a2fa40fd80ab006e20241c0842900a20dc412a402f804a00bc52c414d84be354a09fc02510b104b60fc812c813b0274618413386ae0962044c57302c5005600a8088825b07bc16b412585ee2b2a050c0a10fc5048e1ac85c10d55043e25383a6819302f40de81d8818700ec01b82a6815b00dc0568927133502b63cd814f1dc206ac1238d7880b3043c1f740559e5604b2020c2970b7d00fe1d9858b0fb5009e05e8c14803302f4001401789f615d4499400f8bfe190439f400390ba003c01f8003080a048c064801706e200640204017807e000c202800f019230bc0918c01002e29e460d802704822eac580817f17e5009e01f8003080a003c0648c2f002e29e40918c01185609b42f7878c801f009c01f8003080a2c6c00b800f180206cc6b184211836106c53c81790042015434a80c30d12090467e8baa804f005c53c803f0006101458d800f180206cc6b18421183601140bc8bc116b5003e42e8017004d000e42e800f1636005c53c88c7000630ac120824b175630040bc8e14801f30a400b800f00b202b412c82fd185e0ff40204059801e0162091c03b04d5032609480c8801f00fc204812918522174120800f185e03262d28170801f2eac287801714f20ff40074019985e00ec61583f3007e0ff400c8c288083005c6158003121900fe00b8a79008200fc61784151636048c600817907e603240018c2b048204ca091c017004e032201fc03f019301041f9890c807f309c2cc85b30082005c53c8003004a30ac0db8b1b082630a43a58c2c801f00fc0074041984e010461783f7121a01046178c27002e032458d83f7000630ac616812315a2350438e871b0ed61de409241339c2a2eaa092c53904ee0af460741238496382402b40c9808206dc02cc0170249010661380410246217402c801718020324092c003185503260648bf304822eac1b886d51835048e0208c2705fe01661fc8b1a8083010458d82ff00b2180c06b4059802e30ac001885c8083309c08e801714f200840208c0102f204fc354869700b239ac6154059802e0dc402ac1b514f1010600b884916b6009e001824b1855005e00b824910b9005e60080171636009c42e823f038d009e0f5885c802f062400b8c2f082a0bf46a8814e802f0df4615885d047e09245d58c01004e07ac5f9400f808630ac1258c01004a01046178cab17e60bcc00b86db0d3601940b984150c06003c2e54041808630ac1258c01004a2ad438b872119761a74032804105e60c345f987a90b2632ca020c017185500fe5d58a79004a0bc455a87171976005e27f83711835000e53c80250a1e27a41bf8355002e1d5402c87170e421c7438d86f10e821abc3b58779007e2c6c02085b3024611a402a8bf30f82046c2cd8f17194a3c5414982eb000617b40ba81ff02c901563aa87210d3a1c5c3a08cbb0616009416d823d00aa2eac613821b00863b3c08e82171a0a187c3438065018208140cd41238a1e0dfc1aa801700b229e43aa87170e821c6c3bc803f16360104390869d19760c2c0128c2902460b6c11e80551756309c10d80431d9e085c682861f00ca030422782050dfd048e6148b1b17e6166c0f382ea80ab340c11e82f11d422eaa020c4df185e01042088c0f185206ec1058eb71a1230b413b8bd10c6e0f5a020cc2f050a309c303830b09be143c746859307aa162c48f884502f6245201fc01700b200fc17f8c2e807f005c02c803b04d6309c0c58a790eaa1c6c3bc871d0ed6137c2cc803f0826010201fc03b04d6309c2cc814f007e010661481e70b7900fe0e78c0f15a20b4c61640178a1e0dfc1f9803f163600ec00b8c2f07fa0fdc6148c2704d60066210812907d6115c3fb88d517e630bc2878c01004e2eac06980d500aa) (q (ReplayFast.packedGroup 6 0x1a466885251c321a0c70f821105761e0c152801100821a9405e822909e605244088805121501a63db85250422185c099404199da0dac020856d0a4a02f43db86a50dae14846db8069010207b40fb8149085a0614284845901150206249810f011501a638984650cea022a02fc4930922052406880a080a3024c05b400d8aa6030419f8209149603d42a581930b0601a43ab876300be01843728d2d056a14b4040800d03320144052400d82960484750800d0db50146060819503220142085c1031229041e05a8aa68207363c07f8679087a110c39540ff8c0e286a07ec02d05dd03ee27482d480d30eec03480fa81ef299427d82c881eb0eec07e40db966a036c59040df865606e206dc80f000503666c780b4819b024c1c7894f1a2101561bf83c9030a124a015c02b00a90166015805880af00ac02b40cb80562342064c02b0fd9031e015836c818700ac3f340bf80563cba05dc02b112502e60158e7c816f00ac05b40b5805602ea058c02b0fbd02b601587b8815700ac3ec40a780561f8a04ec02b0f8901e601587fe80df00ac1e6406b80561f3a018c8030057382403c806f00d6027401880bf062206a4722802a80db01b448540a19bfa119203bc03b05ce240a023c2f3008e08c2039c0bd14ed01064798073013e00d411980a11b6e36d469881ed0a42145415382a51a6615742ad8559024613cc02084d71bea16943eb80768143224403980350466027c28a829909e608a40088507050d027e0508035013d028613e809f835e07846768515116e156c17086191b1e37044498e7d0a421b5c33d8d83013e171424780a1044a088c1ed85a5102502866e081e5037e0a8c5a7879f04ea09e4291409f8c923ce401a8514812f02f46028c07012e29d204ec07900620dfa04cc1790afd02562a786e2811730e453d802504763072006c15902b60032042c8f3047a0a8a035c0790062044a024c4910cea02f4609403d80922472018c2151a5601e401888011e5a12940428215068e196469580790062042c06680cb10023cb425285db07960a94668803d065e01ac0e884bd019100f601882a5042a34ac1a080790bb6200470880ff129e00f2018c2150682040c03c8031025600f41888ca8810b1cc441b80bd07960ecc6e0808480631cc441b80bd078e085469583cb07663704018808592122444489825112a900c605e82151a560d040818e1106ee01e439880df103621ac1ae83f300620a844f98907047a1872018ce11042a34ac3988079103621ac1ae83f3017a0ddc06f803080f7123c29a849280df00d401e406d966e20da035c0c31a6d013e06082cd0f55004e28784f10482092c69a82291a7a0d0c1a08e09009a0044009865b03da07bc184804f127e07cc138404f850e02d2024c83f027221ca01ac0490c0600d46de806e806b012401a837d06ee180c2778dbd042a089c67d856705c60444036822d1b0a172c0b787948093013c223860300d6013c0378525006a0ddc1b887dd01b601ec277851f0a1e20dc04285cb041e1f7406d807b067e16cc4ad85f50f2e1d7c3c885450e7e10442168415013a01244c5815f0ba6073410280c1024e063c0fa81d30c1a253c6868a450189021641b833f0b6601bc4ad85f50f2e1d7c3ee873f10d615a410085cb085a0274024815f039a03042808127031e065c0fa895080df10ec2e5404f8cfa013a035c30b1a6a013e29287ed006901263fc87fd0092174c0868ec28093200c3fe846d03b500d605e83770005006e0ce890a803317541868a4c801f13f4194400b805a1abc09d8119022e0454004800b027a0fe420183250da21a8434981370de60214007806f035a006441487f3147208fc01a819d178e13f41188ef10cbe0bc415482ad17d60264035804f0bb21d3c08481fd0092006c04a8183052101ae09b819d047e106c027c01d07f2100c0358c7b009e36b4172406b880604dc41483f9178e13f41b086890eda3944035401988060fcc6b1841b084200641fd8b9b01162dfa00cc2490d4a0062037c00f010a00b4357813b02320454004813d07f20fcc19287110d2601bc124823f006a027c05082490b4a13cc0538d8f0b9a16940e08814814f13cc50d873e814331344fe8bf5176a311427e82311de2197c17a82af1892313c00e8339066e18ac31780f5064d027e27980a11a9e075c65480c702d609a414a406f8da21bcc03786af027a0fe40078085171a00b45c7809f1a4a15d438d89330ef2130c3a68b5c813f0de45c1406f810a1b44379802d0d5e04ec08a8009027a0fcc1928e710136106c0378b69013e2d9a037c6af027a00b409d8115001e0fcc037409f89be022a037c5a5025a39c42d78107018e363c6ab8815031a0254037400f810a1b44379802d0d5e04ec08a8009027a0fe41f983250d3a027c007802d00ca298c53084df1ce2026c20d808b14bd003e34e86af027a00b419280a702760024042809f022a0fe41f984f300ca003c05085a70606363c40a400f95062a142d28e710b86026c0078455086a108c217837f0cd2171c2988d6f152d027e20181ad08060fcc016813700ca2a9441584df1ac6106c2108a95011713ec1b086890e2e221a042c6d10de600b4357813b001204f41fc840307e60c94388869d026e01941be80ab0482092c0458085013e2a0a042c5a5010902ae5308a5b00fa) (ReplayFast.packedGroup 6 0x7413b82991d4602a414f80291832304c1fe81670e3a1c7c3b5827705323a8c00e8c1909ca00ec29c80f9004e30442cc8ca70bca08f45d381e909fa15043604011803a291c14f8072801320dc004843b002a242c6c7814f166e363c00e8277020d00260088649020624546c7802f029e033c00a801d0b66002455380c3007a01941dd8a4b0a9602bc3ad805b02f21e4c3e9807515e100be6c78277005e335c01a8407016a0054008801d001e2b545538ad715a6136c08e82b7159900be3248011805e10446c7802f04ee02d414c84f30452004414380ff1b46173401f8272805f363c13b80b5003a189c6bd87f5002a2b6c025890b080a0a342cc8ad2802b09dc6c78058801309dc06c4001800e003c00a802f00ce00cc1bf80390006000404b80091a9e3022004c63317fd000626d8057006e010478480250e2e1c8438c893303d21bc4357868b098a13e427b85190cda17bc06f81790d6621140058001001230dc23c814707e610846b182df035901065278a81005a17bc2018362806f005475b403380ae29f46028b2109ca346c0bc8721004e0a2400582ed17a900be0078057002a001c00183c100e2036c2ba802102f2349427287210d660024022857f183e3104422800b00fe30ca003c02f001e000c2728007009229f4019823d008100ce001800f09ca346c38e876b0e421abc01289f11d6e015c11e8c41006e2c845d78b531c2a03c40738175006615c42bc8027109a18cc14681090b2e1654080403380ae00dc620800f006603ea024c003001e15d411e80491d6e015c02a8a67051e293a02ac025027e07a45d98633174d0126001857500de04fc55b80ed00a9001e00784e5000609dc00a8007047a0104024806f94ce21ec5234049804a06842618932808329f456b8091175d001e00784e5000615d40388ad7033e001c645402f914a000c0078b610aea00bc69287190d1607a4499851909f213dc02085b30091010633689cb001e0c2c2f98791018a18ac5ab40138082004a033c041115d0196020896080bf01041284055808201e2023c041122500ce6208633004d00ae1518015817a00541508731106e01046988911076601bc3d88913014e0034469401580060054020843b0191005605e802b008e040c6c78d3109e600e42e684d30b4a00542478057005613cc4858047020617342d28032802b363c00a80b6808f00ac16885ca804719241ac802280571cc4485802b017a011c6c7803900ae228c0ce848d100a0154020806f0b0e32dc224865d07ce03540654055808203240014047919200ae48580bd054200e402b80470c920d640d380b9016e0b1403d8041033a04144d9802a808f015c05e8a711145008e0d3807a803f0104064400f80be007c53f823f003e29fc023805715b200a41248c07176206241be8c3f001e17a407281a2803f017c011801f0bd2015411e8c0700ca035a011c01f00be008c0d18c07047a01560118bb1008e017c02b8ad9187e137c02a8b5280cb007c0118047082a068a00fc01f00ee2fea00fc0671886017c0118c3f1e121c643458065180e38bc610804700ae2b6400f8329098a254c5d8871d0ed6137c713885107e60fdc61d8c3502520dac21080d30fee2a3203bc0671886011c02f805715b2007c0118c3f00ca301c19484c500ee0fcc1a54067804630fc02f8f090e321a2c7178c21008e015c56c8ea304ee028c1b580ea80cb017c023805715b2007c0118c3f047a003c5d840238a1e0dc40118c20808f019c0238c3f006a310c591824b19f22d8a023c08b09be011c0338b2314fe008444387170e4232ec36880651062393c5b1808d047a2ec4021800f1d423b3c02a8e1505e20aa40608ad902ee020465681550d0e021c5eb408d96460234032c5b309be011c59188870e421a7438b8cbb0116019c1858a7f004227d40478b6301262ec4021800f027e3a84767805500ca19cc17885d50552030456c817502ee02042f98cad0d0e1e5c5eb8087024d024e033808f047a2d8a047c4df008e2c8c44387210da2393c53f408b80be019c11e808a811b310c07e8c168117137c0238a7f16a62ec2040c11d023630d46818bfa80ff06c43f7809a80cf2c8c0238a7f180e05e4010807f0e421a74732806500ce30840048099188600d461f84df06d603ac422800b186a06c405c809a808f0df45918047005a01fc5b18c3f0e421b4467f404796460df461f84df049208fc6038bb106f20dcc0018c21008e1b6c38f807e808f13f4016804709fe2fec1788d03186a0fe41a887170e321a243458ec51ab235341dc830d0d9501fe591802d19c6310c01a8c3f09be0d3a034c69d1cc9008e61f8045004a017401a8c4309d21acc793834f0e421b440348c0701ba008c5b1805705f101a6125805f914a2d8a02ac4fd01c203a4076801f008627d426f83291a36216435986730e2e32ec750822f02ba16143bf87850dfa049c45e811f00fd014605e849f0b96124c0878c3c80932d8c5ab863316c901063528ced0082027c292852100aa077415080391b6e02ec05b8051011e0cc41e4805f058e241c02440558f6e0104034809f19da14941e4836b1b6e043c05a805504ee0232034c7b70d4a06146db80690d4a33b4020809f0a4a14842b6818107920dac0a4840710d6022c23780cd08bd01a650f858c8083149411981810082))) (q (ReplayFast.packedGroup 5 0x17a005c0470012244451787570dca000c007800b0139003e0238009001e24544888a2f0eae1b94008800b801634b2008c20f0e6202b46a88d2b040e0c2c18880311e7602c2007c0a7008e154c48884a3059a013c3ab8aaf00ba1b9428782b504560092001c003122a0c6c00780030215003e0d883f3122211d4249814f017a01b458f400b84b6001a001c00b0006216c476400b8bd206c41f98050800724442f4804708ea06c41f980030016172c249800f0bde0b64648400f801624441018f3b122d002e4888203008e002423a84af0eb61e4c50080750b6606c41f980228007011c4888203001211d4257875b0f26175417883f30cee3ccc2f8830b0b6616dc001873107310026698801e800f00ac15240038cfe0d1469a872a8003000414c827701b2001a000c00100ae000c004818b0bc9002600182770002015c00e800f0076179414380150826377c6d889031022133451340038616000c003c277003a017c007400384260022000c001003a003c004827700bd0006001827700023adc763801d001e05cc2f2823d002213943598043174e0a7c55b400382e6000400e8003049a092444281b90f8614cc0d885e5059e17f2001c00304960074003836b02e6003c3d9800b150204d4611400b886e000c21f824b003a001c1b5800b02e6209c0098173003a00b46718ca50e4229cc0348bf080270074007827704961ecc527816116222c5c2cd84fb1216067404188051632327c68d400b803a10fc03e801a800700740078173000206e460484e3194a2fbc03e88451805000613b80130006007400780270512000400580c7003a09ec5358bcf09ca0082001c01d001e009c1448001001600e413b8379000602fc00e827b17aa2f3c0168016804f000400e800f025e302c013802906f2050c016823a8053009c26d8073004301140bc86b28003002c1b9801d06d60dc4000400b803a003c0148033006a00bc1b9801102f2008401b8ad7159a136c1b580030aea346c0f48721066a002a01bc01d001e0dcc14f802709b60074007801106d603bc3d04035803a003c0198029006a00dc14f829d148e0de43fa8017000500de01a801d159a009c03984fb06f2050c1274035803a003c0228179006e00d4013403782f2011400e800f053a00d626d86b280670074097829f154d00a600e800f049a0dc43fa84e5002200bc1a787210d3a3974014402f803a2b3c14f8c0a805309041bb837101e61b0c03140258632095a00ac01d04ee0a6401d8ea309ca02a400a8adb15aa0ff429c80f915ae2b4c2cc80290022009478481e903961c7c2a085110d8100a656b823f04920dcc09280f6802b) (q (ReplayFast.packedGroup 4 0x32dc003830b193612ec15c82fb0166345c41d4011808e002400185e9070e000413184a9046e0aa4488890500220dd433f88f3010a08f412282670b8a090a008c7070cee070c307832302da051419981310a86350c2cd8094801f002c488804709461d5c0088003001e004e0098914801f0cf400489110baa2a8c007400b8006002c009c43d1215002e115833d1222011c25187570552000c00489150baa002c0078011862e0132007c0011bca098c0018911008e19dc41a884b107215440a280c51086185407184851079002e2ea833d09461d643bd875b0f261bf435887570cee0c3445e817d0d7600642f5859b023601842898ecf0db61b64356876b0dea05042de82df011205b2000c0011121000e001891100220274104800b0636369448a88771c2e0c2c18987d48017002c1688914801724440018011102a003c023809d09461d6c3c9800b10ca00243e98867120a15941868075045621dc2d9835901c500466c780130b0e354448a830b0022244410489171e761f4c47640119222161c00889148027002c48880ab11ba08241688d51122a0c2c1888f3b119d003e00183f310d6363c239400b80062444005846908d6003c699861b1b1e21c2007c00b07e611ca005c0031222011c33b8009000228bc3ae877d0016217c03585851b1e) (ReplayFast.packedGroup 2 0x69880a70e6220dc00088d3008e002448882cd001900060008469000635446c780050d3d000e234839b00a63afa000c7d311da244402384a30eb21dec35b875b0dfa1d5c10480030016003c3988013046a000400489110baa2a8c008820f1aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20848 : (runProg 6 (evenMask 217) (s20848,get4 s20848 0) p20848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h88 h90 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u84 := (R (R (R (R (R Z5226 u20 20) u26 26) u38 38) u90 90) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4874 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z6447,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2155,(R Z7505 u88 88),Z2155,Z2155⟩,Z3110⟩,⟨⟨(R u1 Z200 1),(R (R Z5163 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,(R Z6805 u88 88),Z1081,Z1081⟩,⟨Z2377,(R Z7828 u118 118),Z2377,Z2377⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z380,(R (R Z5526 u26 26) u90 90),Z380,Z380⟩,⟨Z1381,Z7050,Z1381,Z1381⟩,(R u113 Z2621 113),Z3579⟩,⟨⟨(R u108 Z595 108),Z5963,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1871,(R Z7270 u118 118),Z1871,Z1871⟩,Z2878,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4946,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z889 u17 17) u26 26),Z6615,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u108 Z2217 108),(R (R Z7537 u88 88) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z261,Z5344,Z261,Z261⟩,⟨Z1108,Z6880,Z1108,Z1108⟩,(R u127 (R u79 Z2443 79) 127),Z3380⟩,⟨⟨(R u1 Z426 1),(R (R Z5571 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,(R Z7092 u88 88),Z1466,Z1466⟩,(R u100 Z2685 100),Z3641⟩,⟨⟨(R u79 Z646 79),Z6051,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2006,(R Z7296 u94 94),Z2006,Z2006⟩,(R u113 Z2940 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4976 u26 26) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1000 84),(R Z6703 u118 118),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2284 108),(R Z7565 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3215⟩,⟨⟨(R u15 Z308 15),Z5407,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6932 u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u49 Z2511 49),Z3464⟩,⟨⟨(R Z484 u26 26),(R (R Z5797 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z7168 u118 118),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,Z2757,Z3697⟩,⟨⟨Z694,Z6147,Z694,Z694⟩,⟨(R (R Z2053 u36 36) u38 38),Z7363,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2997,Z4748⟩⟩,⟨⟨⟨Z152,Z5086,Z152,Z152⟩,⟨(R Z1048 u17 17),Z6758,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2343,(R Z7701 u94 94),Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨Z354,(R (R Z5478 u38 38) u102 102),Z354,Z354⟩,⟨Z1273,(R Z6980 u118 118),Z1273,Z1273⟩,(R u49 Z2545 49),Z3524⟩,⟨⟨(R u15 Z531 15),Z5819,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7212 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z2846 127),Z3763⟩,⟨⟨(R u15 Z731 15),Z6323,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2116,(R Z7441 u94 94),Z2116,Z2116⟩,(R u127 Z3056 127),(R (R Z4814 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z6507 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2166 108),(R Z7511 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3119⟩,⟨⟨(R u1 Z212 1),(R (R Z5313 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1085,(R Z6830 u94 94),Z1085,Z1085⟩,⟨Z2390,Z7839,Z2390,Z2390⟩,Z3318⟩,⟨⟨Z394,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z394,Z394⟩,⟨(R Z1392 u95 95),Z7067,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2635 113),Z3591⟩,⟨⟨(R u108 Z606 108),Z5995,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1911,(R Z7276 u118 118),Z1911,Z1911⟩,(R (R Z2907 u88 88) u118 118),Z3842⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4953,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z915 u81 81) u90 90),Z6631,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2241,(R Z7548 u88 88),Z2241,Z2241⟩,Z3182⟩,⟨⟨Z276,(R (R Z5382 u38 38) u102 102),Z276,Z276⟩,⟨Z1129,Z6894,Z1129,Z1129⟩,(R Z2475 u44 44),Z3413⟩,⟨⟨(R u65 Z441 65),(R (R Z5621 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R Z7120 u94 94),Z1490,Z1490⟩,(R u49 Z2701 49),Z3647⟩,⟨⟨(R u79 Z657 79),Z6075,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2024,(R Z7311 u88 88),Z2024,Z2024⟩,(R u113 Z2952 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5021 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1010 84),(R Z6720 u94 94),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z2291 108),(R Z7582 u94 94),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u15 Z320 15),Z5414,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1185,(R Z6944 u118 118),Z1185,Z1185⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3489⟩,⟨⟨Z503,(R (R Z5803 u38 38) u102 102),Z503,Z503⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7172 u118 118),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,(R Z2776 u38 38),Z3716⟩,⟨⟨Z708,Z6167,Z708,Z708⟩,⟨(R u100 Z2073 100),(R Z7397 u118 118),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z3013 u90 90),Z4765⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5103 u26 26) u90 90),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1057,(R Z6768 u94 94),Z1057,Z1057⟩,⟨Z2348,(R Z7715 u94 94),Z2348,Z2348⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z364,Z5506,Z364,Z364⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6990 u94 94) u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 (R u34 Z2549 34) 49),Z3545⟩,⟨⟨(R u79 Z551 79),Z5833,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1817 u97 97),Z7224,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2852 127),Z3773⟩,⟨⟨(R u15 Z739 15),(R Z6373 u88 88),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2130 u97 97),(R Z7472 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3071,(R (R Z4821 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4899,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z6575,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2174 108),(R (R Z7516 u88 88) u94 94),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1089,(R (R Z6837 u94 94) u118 118),Z1089,Z1089⟩,⟨(R Z2398 u102 102),(R Z7851 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3325⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z7082 u88 88),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,Z2652,Z3604⟩,⟨⟨(R u15 Z619 15),Z6015,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7282,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R (R Z2911 u88 88) u118 118),Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4963,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z6647 u118 118),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 Z2274 108),(R Z7553 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3194⟩,⟨⟨Z287,(R (R Z5388 u38 38) u102 102),Z287,Z287⟩,⟨Z1148,(R Z6906 u94 94),Z1148,Z1148⟩,(R Z2479 u44 44),Z3434⟩,⟨⟨(R u65 Z450 65),Z5698,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z7144,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2718 49),Z3663⟩,⟨⟨Z671,(R Z6095 u118 118),Z671,Z671⟩,⟨Z2029,(R (R Z7318 u88 88) u118 118),Z2029,Z2029⟩,Z2961,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5026 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z6737 u94 94),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2315,Z7631,Z2315,Z2315⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5419 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6952 u88 88),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u113 Z2530 113),Z3496⟩,⟨⟨(R Z509 u90 90),(R (R Z5807 u38 38) u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z7191 u94 94),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,(R u63 Z2814 63),Z3745⟩,⟨⟨(R Z718 u94 94),Z6207,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z2104 u33 33),(R Z7404 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3017 u90 90),Z4791⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z5110 u26 26) u90 90),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1072 u81 81),(R Z6791 u118 118),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2358,(R Z7727 u94 94),Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨Z371,(R (R Z5514 u26 26) u90 90),Z371,Z371⟩,⟨Z1341,Z7019,Z1341,Z1341⟩,(R u113 Z2571 113),Z3553⟩,⟨⟨Z562,Z5853,Z562,Z562⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7239 u94 94),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2862,Z3795⟩,⟨⟨(R u79 Z744 79),(R Z6389 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2135 u97 97),(R Z7492 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3092 u44 44),(R (R Z4829 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4938 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z6595 u118 118),Z864,Z864⟩,⟨(R Z2187 u98 98),(R (R Z7521 u88 88) u94 94),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5336 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,Z6870,Z1093,Z1093⟩,(R u63 (R u15 Z2417 15) 63),Z3355⟩,⟨⟨(R u1 Z411 1),(R (R Z5562 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z7087 u88 88),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R (R Z2672 u20 20) u36 36),Z3633⟩,⟨⟨(R u15 Z630 15),Z6031,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1978,(R Z7290 u118 118),Z1978,Z1978⟩,(R u49 Z2920 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4971 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z951 84),Z6669,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2278 108),(R Z7561 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3198⟩,⟨⟨(R Z296 u102 102),Z5397,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,(R Z6921 u94 94),Z1167,Z1167⟩,Z2494,Z3456⟩,⟨⟨Z472,(R (R Z5793 u38 38) u102 102),Z472,Z472⟩,⟨(R (R Z1526 u26 26) u32 32),Z7157,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,(R u113 Z2743 113),Z3686⟩,⟨⟨Z689,(R Z6115 u88 88),Z689,Z689⟩,⟨Z2040,Z7342,Z2040,Z2040⟩,Z2986,(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z6750 u88 88),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2330,(R Z7671 u118 118),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5427 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z6957 u88 88) u118 118),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2541,Z3503⟩,⟨⟨(R u15 Z513 15),(R (R Z5813 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1783,(R Z7206 u88 88),Z1783,Z1783⟩,(R u127 Z2834 127),Z3759⟩,⟨⟨(R Z722 u94 94),(R Z6227 u118 118),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z2109 u33 33),(R Z7410 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u63 Z3037 63),(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5158 u38 38) u102 102),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1077,(R Z6799 u88 88),Z1077,Z1077⟩,⟨Z2367,(R (R Z7732 u94 94) u118 118),Z2367,Z2367⟩,(R u127 Z3291 127)⟩,⟨⟨Z376,(R (R Z5520 u26 26) u90 90),Z376,Z376⟩,⟨Z1364,Z7035,Z1364,Z1364⟩,(R u49 Z2596 49),Z3561⟩,⟨⟨Z579,Z5869,Z579,Z579⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7245 u94 94),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2873,Z3813⟩,⟨⟨(R u79 Z751 79),(R Z6399 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z2145 34),(R Z7498 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R Z3097 u44 44),(R (R Z4870 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4875 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z6459,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z2156 34),(R Z7506 u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u1 Z201 1),(R (R Z5164 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,Z6812,Z1082,Z1082⟩,⟨Z2378,Z7829,Z2378,Z2378⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z383,(R (R Z5527 u26 26) u90 90),Z383,Z383⟩,⟨(R Z1388 u95 95),(R Z7051 u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2622 113),Z3582⟩,⟨⟨(R u108 Z600 108),Z5967,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7272,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2881,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4947,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z6619,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z2218 108),(R Z7538 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z270 u38 38),Z5346,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z6881 u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u127 (R u79 Z2446 79) 127),Z3395⟩,⟨⟨(R u65 Z434 65),(R (R Z5581 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R (R Z7093 u88 88) u118 118),Z1470,Z1470⟩,(R u100 (R u84 Z2689 84) 100),Z3642⟩,⟨⟨(R u79 Z647 79),(R Z6059 u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2007,(R Z7305 u118 118),Z2007,Z2007⟩,(R u113 Z2943 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4978 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1004 84),Z6707,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7566 u88 88) u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z309 15),Z5410,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6934,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u49 Z2514 49),Z3465⟩,⟨⟨(R Z485 u26 26),(R (R Z5798 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z7169,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,Z2764,Z3699⟩,⟨⟨Z695,Z6155,Z695,Z695⟩,⟨(R u100 Z2061 100),Z7366,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3002,Z4753⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5087,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1051,Z6761,Z1051,Z1051⟩,⟨Z2344,(R (R Z7703 u94 94) u118 118),Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨Z356,(R (R Z5479 u38 38) u102 102),Z356,Z356⟩,⟨Z1274,(R Z6983 u94 94),Z1274,Z1274⟩,(R u49 Z2546 49),Z3525⟩,⟨⟨(R u79 Z544 79),Z5823,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1791 u33 33),(R (R Z7213 u88 88) u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u127 Z2847 127),Z3764⟩,⟨⟨(R u15 Z734 15),Z6327,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2119,(R (R Z7442 u94 94) u118 118),Z2119,Z2119⟩,(R u127 Z3057 127),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4891,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z6519 u94 94),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2168,(R (R Z7513 u88 88) u94 94),Z2168,Z2168⟩,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z5318 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R Z6832 u94 94),Z1086,Z1086⟩,⟨Z2393,Z7841,Z2393,Z2393⟩,Z3320⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z7068 u88 88),Z1394,Z1394⟩,(R u113 Z2636 113),Z3593⟩,⟨⟨(R u108 Z607 108),Z5999,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1912,Z7279,Z1912,Z1912⟩,(R (R Z2908 u88 88) u118 118),Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4957 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z6639,Z917,Z917⟩,⟨(R u108 Z2269 108),(R Z7549 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3186⟩,⟨⟨Z281,(R (R Z5383 u38 38) u102 102),Z281,Z281⟩,⟨Z1130,Z6900,Z1130,Z1130⟩,(R Z2476 u44 44),Z3417⟩,⟨⟨(R u65 Z446 65),Z5643,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z7121 u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u49 Z2706 49),Z3649⟩,⟨⟨(R u79 Z658 79),Z6079,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2025,(R Z7313 u88 88),Z2025,Z2025⟩,(R u113 Z2955 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5022 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1011 84),Z6728,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2295,(R Z7587 u94 94),Z2295,Z2295⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u79 Z328 79),Z5416,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1186,(R Z6947 u88 88),Z1186,Z1186⟩,(R u113 Z2525 113),Z3491⟩,⟨⟨(R Z506 u90 90),(R (R Z5804 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z7177 u94 94),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R Z2778 u38 38),Z3719⟩,⟨⟨Z710,(R Z6177 u88 88),Z710,Z710⟩,⟨(R u100 Z2074 100),(R Z7399 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z3014 u90 90),(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1058,(R Z6779 u88 88),Z1058,Z1058⟩,⟨Z2349,(R (R Z7716 u94 94) u118 118),Z2349,Z2349⟩,Z3264⟩,⟨⟨Z365,(R (R Z5509 u26 26) u90 90),Z365,Z365⟩,⟨(R (R Z1285 u81 81) u90 90),Z7006,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u49 Z2550 49),Z3547⟩,⟨⟨(R u79 Z555 79),Z5835,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7226,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2855,Z3774⟩,⟨⟨(R u15 Z741 15),(R Z6375 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2131 u97 97),Z7478,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3080,(R (R Z4822 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z6579,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 Z2175 108),(R (R Z7518 u88 88) u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3139 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z5332 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1090,(R Z6838 u94 94),Z1090,Z1090⟩,⟨(R Z2400 u102 102),(R Z7852 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3328⟩,⟨⟨(R Z405 u88 88),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 Z1426 96),(R Z7083 u88 88),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2658,Z3613⟩,⟨⟨(R u15 Z620 15),Z6019,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7287,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2912,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4966 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z6659,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2275 108),(R Z7554 u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3195⟩,⟨⟨Z290,(R (R Z5389 u38 38) u102 102),Z290,Z290⟩,⟨Z1153,Z6914,Z1153,Z1153⟩,(R u108 Z2491 108),Z3437⟩,⟨⟨(R u65 Z452 65),(R (R Z5789 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z7151,Z1510,Z1510⟩,(R u49 Z2719 49),Z3665⟩,⟨⟨Z677,Z6099,Z677,Z677⟩,⟨Z2030,(R Z7319 u88 88),Z2030,Z2030⟩,Z2965,Z4733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5028 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z6742,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2326,(R Z7632 u118 118),Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z6953 u88 88),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u113 Z2531 113),Z3498⟩,⟨⟨(R Z510 u90 90),(R (R Z5810 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z7195,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u63 Z2815 63),Z3746⟩,⟨⟨Z719,Z6211,Z719,Z719⟩,⟨(R Z2105 u33 33),(R Z7407 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u63 Z3024 63),Z4795⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5111 u26 26) u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1074 u81 81),(R Z6793 u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2360,(R (R Z7728 u94 94) u118 118),Z2360,Z2360⟩,(R u63 Z3269 63)⟩,⟨⟨Z372,(R (R Z5515 u26 26) u90 90),Z372,Z372⟩,⟨Z1343,(R Z7020 u118 118),Z1343,Z1343⟩,(R u113 Z2576 113),Z3555⟩,⟨⟨Z565,Z5855,Z565,Z565⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7240 u94 94),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2870,Z3799⟩,⟨⟨(R u79 Z746 79),(R Z6391 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2136,(R Z7494 u88 88),Z2136,Z2136⟩,(R Z3094 u44 44),Z4832⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4939,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z886 u17 17) u20 20) u26 26),Z6599,(R (R (R Z886 u17 17) u20 20) u26 26),(R (R (R Z886 u17 17) u20 20) u26 26)⟩,⟨Z2189,(R Z7532 u88 88),Z2189,Z2189⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5337 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1094,Z6873,Z1094,Z1094⟩,(R u63 (R u15 Z2420 15) 63),Z3357⟩,⟨⟨(R u1 Z414 1),(R (R Z5563 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1439 96),(R Z7088 u88 88),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R Z2673 u20 20) u36 36),Z3635⟩,⟨⟨(R u15 Z633 15),Z6035,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z2001,Z7291,Z2001,Z2001⟩,(R u49 Z2921 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4973 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u81 81),Z6671,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7562 u88 88) u118 118),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3200⟩,⟨⟨(R Z297 u102 102),Z5398,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1168,Z6923,Z1168,Z1168⟩,Z2504,Z3458⟩,⟨⟨(R Z480 u26 26),(R (R Z5794 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2744 113),Z3689⟩,⟨⟨Z690,Z6135,Z690,Z690⟩,⟨Z2050,(R Z7344 u94 94),Z2050,Z2050⟩,(R Z2989 u26 26),Z4738⟩⟩,⟨⟨⟨Z139,Z5051,Z139,Z139⟩,⟨Z1023,Z6751,Z1023,Z1023⟩,⟨Z2338,Z7672,Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5428 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R Z6958 u88 88),Z1235,Z1235⟩,(R u49 Z2542 49),Z3505⟩,⟨⟨(R u15 Z517 15),(R (R Z5814 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7208 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u127 Z2837 127),Z3760⟩,⟨⟨(R Z723 u94 94),Z6231,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2110,Z7422,Z2110,Z2110⟩,(R u127 Z3049 127),Z4811⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z5159 u38 38) u102 102),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1078,(R Z6802 u88 88),Z1078,Z1078⟩,⟨(R Z2369 u38 38),Z7786,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3292 127)⟩,⟨⟨Z377,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z377,Z377⟩,⟨Z1366,(R Z7036 u118 118),Z1366,Z1366⟩,(R u49 Z2597 49),Z3572⟩,⟨⟨(R Z588 u44 44),Z5870,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1863 100),(R (R Z7246 u94 94) u118 118),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2874,Z3820⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6423,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2146,(R (R Z7499 u88 88) u118 118),Z2146,Z2146⟩,(R u108 Z3100 108),(R (R Z4871 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z6467,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2163 108),(R Z7509 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3112⟩,⟨⟨(R u1 Z206 1),Z5166,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,Z6814,Z1083,Z1083⟩,⟨Z2380,(R Z7830 u118 118),Z2380,Z2380⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z390,(R (R Z5528 u26 26) u90 90),Z390,Z390⟩,⟨(R Z1389 u95 95),Z7052,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2632 113),Z3585⟩,⟨⟨Z603,Z5971,Z603,Z603⟩,⟨(R (R Z1893 u33 33) u38 38),Z7274,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2883,Z3831⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4950,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z903 84),(R Z6623 u118 118),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z2219 108),(R Z7542 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z272 u38 38),Z5350,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z6882,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R u127 (R u79 Z2447 79) 127),Z3397⟩,⟨⟨(R u65 Z437 65),(R (R Z5583 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R Z7094 u88 88),Z1471,Z1471⟩,(R u100 (R u84 Z2692 84) 100),Z3644⟩,⟨⟨(R u79 Z648 79),Z6067,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2015,(R Z7307 u88 88),Z2015,Z2015⟩,(R u113 Z2946 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4988,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1005 84),(R Z6711 u118 118),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7572,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R u15 Z315 15),Z5412,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6935 u94 94),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u49 Z2515 49),Z3467⟩,⟨⟨Z492,(R (R Z5801 u38 38) u102 102),Z492,Z492⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z7170 u118 118),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,Z2768,Z3703⟩,⟨⟨Z702,Z6159,Z702,Z702⟩,⟨(R u100 Z2062 100),(R Z7381 u118 118),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3008,(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5088 u26 26) u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1052,(R Z6762 u118 118),Z1052,Z1052⟩,⟨Z2345,(R Z7708 u94 94),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨Z359,Z5502,Z359,Z359⟩,⟨Z1280,(R Z6985 u94 94),Z1280,Z1280⟩,(R u49 (R u34 Z2547 34) 49),Z3536⟩,⟨⟨(R u79 Z545 79),Z5826,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1796 100),(R Z7214 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2849 127),Z3765⟩,⟨⟨(R u15 Z735 15),(R Z6343 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2121,Z7470,Z2121,Z2121⟩,(R u127 Z3062 127),(R (R Z4818 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4897,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z786 79),(R (R Z6527 u94 94) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2169,(R (R Z7514 u88 88) u94 94),Z2169,Z2169⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5327 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1087,(R Z6835 u94 94),Z1087,Z1087⟩,⟨(R Z2395 u102 102),(R Z7849 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3323⟩,⟨⟨Z401,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z401,Z401⟩,⟨Z1404,(R Z7071 u94 94),Z1404,Z1404⟩,Z2645,Z3595⟩,⟨⟨(R u108 Z609 108),Z6003,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7280,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R (R Z2909 u88 88) u118 118),Z3848⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4958,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z935,Z6643,Z935,Z935⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z7550 u88 88) u118 118),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3188⟩,⟨⟨Z284,(R (R Z5386 u38 38) u102 102),Z284,Z284⟩,⟨Z1135,Z6902,Z1135,Z1135⟩,(R Z2477 u44 44),Z3418⟩,⟨⟨(R u65 Z447 65),(R (R Z5675 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7125 u94 94),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u49 Z2707 49),Z3651⟩,⟨⟨(R u79 Z659 79),Z6087,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2027,(R Z7316 u88 88),Z2027,Z2027⟩,(R u113 Z2956 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5023 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1012 84),(R Z6729 u118 118),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2300,Z7620,Z2300,Z2300⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z331 79),Z5417,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1192,(R (R Z6948 u88 88) u94 94),Z1192,Z1192⟩,(R u113 Z2526 113),Z3493⟩,⟨⟨Z507,(R (R Z5805 u38 38) u102 102),Z507,Z507⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z7186 u118 118),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z2806,Z3722⟩,⟨⟨Z712,Z6199,Z712,Z712⟩,⟨(R Z2080 u102 102),(R (R Z7400 u88 88) u94 94),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R Z3015 u90 90),Z4786⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5107 u26 26) u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1070 u81 81),(R Z6782 u94 94),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2351,(R Z7719 u94 94),Z2351,Z2351⟩,(R u63 Z3265 63)⟩,⟨⟨Z366,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z366,Z366⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7007 u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 (R u34 Z2551 34) 49),Z3550⟩,⟨⟨(R u79 Z556 79),Z5838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1850 100),(R Z7227 u94 94),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2859,Z3793⟩,⟨⟨(R u79 Z742 79),(R Z6379 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2133 u97 97),(R Z7486 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3082,(R (R Z4823 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4907 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z6587,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 Z2178 108),(R (R Z7519 u88 88) u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5333 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z6855,Z1091,Z1091⟩,Z2401,Z3351⟩,⟨⟨Z406,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z406,Z406⟩,⟨(R u84 Z1429 84),(R (R Z7084 u88 88) u94 94),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2670 u20 20) u36 36),Z3620⟩,⟨⟨(R u15 Z621 15),(R Z6023 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1923 u97 97),(R Z7288 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u49 Z2914 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4967 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z949 84),Z6663,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7555 u88 88) u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3196⟩,⟨⟨Z294,Z5393,Z294,Z294⟩,⟨Z1154,(R Z6915 u118 118),Z1154,Z1154⟩,(R u108 Z2492 108),Z3449⟩,⟨⟨Z455,(R (R Z5790 u38 38) u102 102),Z455,Z455⟩,⟨Z1520,Z7155,Z1520,Z1520⟩,(R u113 Z2738 113),Z3680⟩,⟨⟨Z683,Z6107,Z683,Z683⟩,⟨Z2038,Z7326,Z2038,Z2038⟩,Z2976,Z4735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1019 84) u88 88),Z6744,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2327,(R (R Z7641 u94 94) u118 118),Z2327,Z2327⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5423 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1205 u20 20),(R Z6955 u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u113 Z2534 113),Z3500⟩,⟨⟨(R Z511 u90 90),(R (R Z5811 u38 38) u102 102),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1765,(R Z7200 u118 118),Z1765,Z1765⟩,(R u63 Z2824 63),Z3756⟩,⟨⟨(R Z720 u94 94),Z6219,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z2107 u33 33),(R Z7408 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u63 Z3025 63),Z4797⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5112 u26 26) u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u81 81),(R Z6794 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2361,(R Z7729 u94 94),Z2361,Z2361⟩,(R u63 Z3270 63)⟩,⟨⟨Z374,(R (R Z5517 u26 26) u90 90),Z374,Z374⟩,⟨Z1350,Z7026,Z1350,Z1350⟩,(R (R Z2593 u98 98) u118 118),Z3559⟩,⟨⟨Z567,Z5856,Z567,Z567⟩,⟨(R u100 Z1854 100),(R Z7241 u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2871,Z3800⟩,⟨⟨(R u79 Z747 79),(R (R Z6393 u88 88) u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z2141 34),(R Z7495 u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R Z3095 u44 44),Z4835⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4943 u38 38) u102 102),Z35,Z35⟩,⟨(R (R Z887 u17 17) u20 20),Z6603,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z2212 u44 44),(R Z7535 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5339 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z6878,Z1095,Z1095⟩,(R u63 (R u15 Z2421 15) 63),Z3359⟩,⟨⟨(R u1 Z415 1),(R (R Z5568 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z7089 u88 88),Z1447,Z1447⟩,(R u100 Z2679 100),Z3637⟩,⟨⟨Z643,Z6043,Z643,Z643⟩,⟨Z2002,(R Z7292 u118 118),Z2002,Z2002⟩,(R u49 Z2930 49),Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4974 u26 26) u90 90),Z88,Z88⟩,⟨(R u84 Z998 84),Z6691,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7563 u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3201⟩,⟨⟨(R Z298 u102 102),Z5401,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1171,Z6929,Z1171,Z1171⟩,(R u49 Z2509 49),Z3460⟩,⟨⟨(R Z482 u26 26),(R (R Z5795 u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7162,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2745 113),Z3690⟩,⟨⟨Z691,Z6139,Z691,Z691⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7349 u94 94),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z2990 u26 26),(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5074 u26 26) u90 90),Z141,Z141⟩,⟨Z1025,(R Z6753 u94 94),Z1025,Z1025⟩,⟨Z2339,(R Z7685 u118 118),Z2339,Z2339⟩,(R u127 Z3250 127)⟩,⟨⟨Z349,(R (R Z5430 u26 26) u90 90),Z349,Z349⟩,⟨(R (R Z1259 u17 17) u26 26),Z6970,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2543 49),Z3506⟩,⟨⟨(R u15 Z518 15),(R (R Z5815 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7209 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u127 Z2840 127),Z3761⟩,⟨⟨(R u15 Z728 15),Z6271,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2113,(R Z7423 u94 94),Z2113,Z2113⟩,(R u127 Z3050 127),Z4812⟩⟩,⟨⟨⟨Z194,(R (R Z5160 u38 38) u102 102),Z194,Z194⟩,⟨Z1079,(R Z6803 u88 88),Z1079,Z1079⟩,⟨(R Z2370 u38 38),(R Z7792 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3293 127)⟩,⟨⟨Z378,(R (R Z5524 u26 26) u90 90),Z378,Z378⟩,⟨Z1369,(R Z7042 u94 94),Z1369,Z1369⟩,(R u49 Z2598 49),Z3575⟩,⟨⟨(R Z590 u44 44),Z5955,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7263 u118 118),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2875,Z3823⟩,⟨⟨Z758,Z6425,Z758,Z758⟩,⟨(R u34 Z2153 34),(R Z7500 u88 88),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3101,(R (R Z4872 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z6499 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2165 108),(R (R Z7510 u88 88) u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u1 Z211 1),Z5178,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1084,Z6817,Z1084,Z1084⟩,⟨Z2384,(R Z7832 u118 118),Z2384,Z2384⟩,Z3317⟩,⟨⟨Z392,(R (R Z5529 u26 26) u90 90),Z392,Z392⟩,⟨(R Z1390 u95 95),(R Z7057 u94 94),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2633 113),Z3589⟩,⟨⟨(R u108 Z604 108),(R Z5975 u88 88),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7275,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2884,Z3832⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4952 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z6627,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z2223 108),(R Z7546 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3177⟩,⟨⟨Z275,Z5351,Z275,Z275⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z6887 u88 88),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2454,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z5585 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1473,(R Z7119 u94 94),Z1473,Z1473⟩,(R u100 (R u84 Z2693 84) 100),Z3645⟩,⟨⟨(R u79 Z656 79),Z6071,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2019,(R (R Z7309 u88 88) u94 94),Z2019,Z2019⟩,(R u113 Z2947 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4993 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),(R Z6717 u88 88),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7577,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u15 Z318 15),Z5413,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6943,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u49 Z2518 49),Z3488⟩,⟨⟨Z498,(R (R Z5802 u38 38) u102 102),Z498,Z498⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z7171,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,(R Z2774 u38 38),Z3704⟩,⟨⟨Z704,(R Z6163 u118 118),Z704,Z704⟩,⟨(R u100 Z2063 100),Z7387,(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3012,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5102 u26 26) u90 90),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1053,(R Z6765 u88 88),Z1053,Z1053⟩,⟨Z2347,(R (R Z7710 u94 94) u118 118),Z2347,Z2347⟩,(R u127 Z3260 127)⟩,⟨⟨Z360,Z5503,Z360,Z360⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6989 u94 94),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2548 49),Z3542⟩,⟨⟨(R u79 Z550 79),Z5828,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,Z7218,Z1808,Z1808⟩,(R u127 Z2850 127),Z3771⟩,⟨⟨(R u15 Z737 15),(R Z6367 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2122,Z7471,Z2122,Z2122⟩,(R u127 Z3063 127),(R (R Z4819 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4898,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z6571,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2172,(R (R Z7515 u88 88) u94 94),Z2172,Z2172⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z5328 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1088,(R Z6836 u94 94),Z1088,Z1088⟩,⟨(R Z2396 u102 102),Z7850,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3324⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z7081,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,Z2647,Z3596⟩,⟨⟨Z618,Z6007,Z618,Z618⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7281 u118 118),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2910 u88 88),Z3854⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4962,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6645 u118 118),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7551 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3192⟩,⟨⟨Z285,(R (R Z5387 u38 38) u102 102),Z285,Z285⟩,⟨Z1136,(R Z6903 u88 88),Z1136,Z1136⟩,Z2478,Z3420⟩,⟨⟨(R u65 Z449 65),(R (R Z5676 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7126 u94 94) u118 118),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u49 Z2717 49),Z3661⟩,⟨⟨(R u79 Z660 79),Z6091,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2028,(R Z7317 u88 88),Z2028,Z2028⟩,(R u113 Z2958 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5025 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),(R Z6734 u88 88),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2302,(R Z7621 u118 118),Z2302,Z2302⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5418 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1198,(R Z6950 u88 88),Z1198,Z1198⟩,(R u113 Z2527 113),Z3495⟩,⟨⟨(R Z508 u90 90),(R (R Z5806 u38 38) u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z7188 u88 88),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u63 Z2811 63),Z3724⟩,⟨⟨Z715,Z6203,Z715,Z715⟩,⟨Z2083,(R Z7402 u88 88),Z2083,Z2083⟩,(R Z3016 u90 90),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5108 u26 26) u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1071 u81 81),Z6790,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2352,(R (R Z7721 u94 94) u118 118),Z2352,Z2352⟩,(R u63 Z3266 63)⟩,⟨⟨Z369,(R (R Z5513 u26 26) u90 90),Z369,Z369⟩,⟨(R Z1287 u81 81),Z7013,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2569 113),Z3551⟩,⟨⟨(R u79 Z557 79),Z5843,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1851 100),(R Z7236 u118 118),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2860,Z3794⟩,⟨⟨(R u79 Z743 79),(R Z6387 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2134 u97 97),(R Z7489 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3086,(R (R Z4825 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4912 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z6591,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2181,(R (R (R Z7520 u88 88) u94 94) u118 118),Z2181,Z2181⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5334 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1092,(R Z6867 u118 118),Z1092,Z1092⟩,(R u63 (R u15 Z2411 15) 63),Z3352⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z7086 u88 88),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R (R Z2671 u20 20) u36 36),Z3632⟩,⟨⟨(R u15 Z622 15),Z6027,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,Z7289,Z1977,Z1977⟩,(R u49 Z2917 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z6667 u118 118),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7556 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3197⟩,⟨⟨(R Z295 u102 102),Z5395,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1155,(R Z6918 u88 88),Z1155,Z1155⟩,(R u108 Z2493 108),Z3452⟩,⟨⟨Z459,(R (R Z5792 u38 38) u102 102),Z459,Z459⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z7156 u118 118),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,(R u113 Z2739 113),Z3684⟩,⟨⟨Z688,Z6111,Z688,Z688⟩,⟨Z2039,Z7331,Z2039,Z2039⟩,Z2977,Z4736⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5037,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z6747,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2328,Z7670,Z2328,Z2328⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5424 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6956 u88 88),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3501⟩,⟨⟨Z512,(R (R Z5812 u38 38) u102 102),Z512,Z512⟩,⟨Z1782,(R (R Z7204 u88 88) u94 94),Z1782,Z1782⟩,Z2829,Z3758⟩,⟨⟨(R Z721 u94 94),Z6223,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z2108 u33 33),(R (R Z7409 u88 88) u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u63 Z3036 63),(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5114 u26 26) u90 90),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1076,(R (R Z6795 u88 88) u94 94),Z1076,Z1076⟩,⟨Z2364,(R (R Z7730 u94 94) u118 118),Z2364,Z2364⟩,(R u63 Z3272 63)⟩,⟨⟨Z375,(R (R Z5518 u26 26) u90 90),Z375,Z375⟩,⟨Z1363,(R Z7034 u118 118),Z1363,Z1363⟩,(R u49 Z2595 49),Z3560⟩,⟨⟨Z576,Z5867,Z576,Z576⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z7244 u94 94),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2872,Z3810⟩,⟨⟨(R u79 Z748 79),(R (R Z6395 u88 88) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z2144 34),(R Z7497 u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R Z3096 u44 44),(R (R Z4868 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4944,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z6607,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R Z2214 u44 44),(R Z7536 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3162 127)⟩,⟨⟨Z247,(R (R Z5343 u38 38) u102 102),Z247,Z247⟩,⟨Z1096,(R Z6879 u118 118),Z1096,Z1096⟩,(R u127 (R u79 Z2437 79) 127),Z3372⟩,⟨⟨(R u1 Z423 1),(R (R Z5569 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1452,(R Z7091 u88 88),Z1452,Z1452⟩,(R u100 (R u84 Z2683 84) 100),Z3639⟩,⟨⟨(R u79 Z645 79),(R Z6047 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2004,(R Z7293 u88 88),Z2004,Z2004⟩,(R u49 Z2932 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4975 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z999 84),(R Z6695 u118 118),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7564 u88 88) u118 118),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3209⟩,⟨⟨(R Z299 u102 102),Z5406,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1174,(R Z6930 u118 118),Z1174,Z1174⟩,(R u49 Z2510 49),Z3463⟩,⟨⟨(R Z483 u26 26),(R (R Z5796 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2750 u118 118),Z3691⟩,⟨⟨Z693,Z6143,Z693,Z693⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7351 u94 94) u118 118),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2992,Z4747⟩⟩,⟨⟨⟨Z146,(R (R Z5079 u38 38) u102 102),Z146,Z146⟩,⟨(R Z1046 u17 17),Z6755,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2342,Z7686,Z2342,Z2342⟩,(R u127 Z3251 127)⟩,⟨⟨Z353,(R (R Z5477 u38 38) u102 102),Z353,Z353⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6971 u94 94),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 (R u34 Z2544 34) 49),Z3517⟩,⟨⟨(R u15 Z519 15),Z5817,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7211 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u127 Z2841 127),Z3762⟩,⟨⟨(R u15 Z730 15),Z6283,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2115,(R Z7440 u94 94),Z2115,Z2115⟩,(R u127 Z3051 127),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5161 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1080,(R (R Z6804 u88 88) u118 118),Z1080,Z1080⟩,⟨Z2375,(R Z7796 u118 118),Z2375,Z2375⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z379,(R (R Z5525 u26 26) u90 90),Z379,Z379⟩,⟨Z1370,Z7047,Z1370,Z1370⟩,(R u49 Z2610 49),Z3578⟩,⟨⟨Z594,Z5959,Z594,Z594⟩,⟨(R u100 (R Z1867 u98 98) 100),Z7264,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,Z2877,Z3828⟩,⟨⟨(R u15 Z759 15),Z6435,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z2154 34),(R (R Z7501 u88 88) u94 94),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u108 Z3109 108),(R (R Z4873 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20848 ok20848)
