import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563659344281824) (lf 7305739408983605051434) (lf 57349)) (node (lf 1008894837687255184) (lf 981902377450422358) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 68723570745373) (lf 1008926169741606952) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 8117233999950018412552) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 9002902924058358759484) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 9150485859658302554128) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047028745) (lf 1080981565829988396) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 1098953083654602760) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 981868287690801176) (lf 64324987412517) (lf 64324987412517)) (node (lf 925793) (lf 9298239979323086733370) (lf 925793) (lf 925793)) (node (lf 16980549875) (lf 990899676335603724) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 109962102112300) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 8265069172313467502620) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 122608700391436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8560054952304818077732) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3227925) (lf 1098971775352274986) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 702640711002193936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516143) (lf 1135002771930857516) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 6272640657369000624136) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033271307) (lf 3293523) (lf 990899677409542212) (lf 5033271307)) (node (lf 61026049810471) (lf 702645107706527768) (lf 61026049810471) (lf 61026049810471)) (node (lf 58829174300683) (lf 819754092523339828) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584210991) (lf 909817289648668684) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876933) (lf 900809545336029200) (lf 10268876933) (lf 10268876933)) (node (lf 103915996995749) (lf 9150666008041444212760) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728709) (lf 1135039055815114816) (lf 1728709) (lf 1728709)) (node (lf 8121147479) (lf 134148204101644) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 963865988708352046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614280857) (lf 117653515894824) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057755) (lf 105014367191076) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 7231970443788607258660) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 990889781804892210) (lf 10000343173)) (node (lf 100617059360903) (lf 810727101253910544) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1008906378532012076) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 8560090965708674318344) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 1425552) (lf 1116976278524985368) (lf 1425552) (lf 1425552)) (node (lf 6241738765) (lf 9150593965840568942644) (lf 6241738765) (lf 6241738765)) (node (lf 70926084186217) (lf 846770192460890124) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159239) (lf 981874339165716504) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424759972) (lf 927827290380140572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 9150593976835685220424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 7305712375291212873748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221207) (lf 981884785264377910) (lf 221207) (lf 221207)) (node (lf 103916399583387) (lf 1135006070465789992) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1044940129259290680) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 990882085223497764) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 9002893914660080746552) (lf 11208351879)) (node (lf 57728185999369) (lf 8264961079325340647440) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211393151111) (lf 131948912050220) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205353373736) (lf 7305793433487435923464) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 102816619585683) (lf 810731500105793560) (lf 102816619585683) (lf 102816619585683)) (node (lf 999912930287337614) (lf 8265069186607118663734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 909828284765110284) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805780629) (lf 109962102112296) (lf 10805780629) (lf 10805780629)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430052505) (lf 9150666047623862812768) (lf 14430052505) (lf 14430052505)) (node (lf 16712016057) (lf 6567788577942053109796) (lf 16712016057) (lf 16712016057))) (node (node (lf 1318945) (lf 123156241842240) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 131948912050216) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304993) (lf 765686706262343688) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 8560136018197622521894) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7231970447087142141994) (lf 155659)) (node (lf 417827) (lf 1117015863829921888) (lf 417827) (lf 417827)) (node (lf 139100906021045) (lf 1117015860944044072) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3547567) (lf 990895279363031100) (lf 110510650499207)) (node (lf 59927477723179) (lf 8265069165716397735952) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 1117015860944044076) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 846758097832804364) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524332597) (lf 1134990677303099416) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510157841) (lf 1008916274136809536) (lf 6510157841) (lf 6510157841)) (node (lf 16980582645) (lf 1044943972181000204) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 119857706909740) (lf 14698373275) (lf 14698373275)) (node (lf 35737953542169) (lf 9298140883638609985564) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 12818677772) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 6936777502612443775012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 9002839868166017318962) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 79167790317584) (lf 125355399856260) (lf 125355399856260)) (node (lf 11806208975238779568160) (lf 900818886352863276) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099005867796758692) (lf 8117315064743311228936) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11476885643) (lf 3490135) (lf 909835983628353606) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 8264843990133075312664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981897982089117834) (lf 1116991671687970868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110620845065368920025317422) (lf 90167201529868) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147990677) (lf 1116982327450206224) (lf 12147990677) (lf 12147990677)) (node (lf 134702322573477) (lf 900805692213231644) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443400389) (lf 8265069196502723313736) (lf 16443400389) (lf 16443400389)) (node (lf 16712130803) (lf 6789140490831622602772) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730843) (lf 819754099167117364) (lf 121508719730843) (lf 121508719730843)) (node (lf 136351858458776) (lf 136347495268392) (lf 136351858458776) (lf 136351858458776)) (node (lf 68725718605853) (lf 882810541465698342) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 9002857874867945439268) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 7305757431078695960632) (lf 13221666949)) (node (lf 1035923583015338118) (lf 927820693310373904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369576645) (lf 102258876825644) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 1966224) (lf 837753097467297816) (lf 1966224) (lf 1966224)) (node (lf 565261) (lf 8264979114614571089974) (lf 565261) (lf 565261)) (node (lf 16175194345) (lf 1044928579017981964) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 89620667007004) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 1116978477548273692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 9298276015816687157320) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710125199416) (lf 828743702544842772) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319063) (lf 102265520652346) (lf 1319063) (lf 1319063)) (node (lf 138001260109995) (lf 1008906378532012072) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1044942878508122180) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 6936741474914936373286) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 8560280143281303289912) (lf 13356032135)) (node (lf 32438747504683) (lf 8264979093723850162192) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466154191170060422) (lf 963880277192015916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 8560172030501967134728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 7379517368183718068248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794703) (lf 927843783054721082) (lf 794703) (lf 794703)) (node (lf 2007157) (lf 1098979471933243404) (lf 2007157) (lf 2007157))) (node (node (lf 10805780617) (lf 136350381572136) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 860278797419986952) (lf 1843353) (lf 1843353)) (node (lf 8389615723) (lf 7305658340891777351716) (lf 8389615723) (lf 8389615723))) (node (node (lf 6509830173) (lf 138549404860480) (lf 6509830173) (lf 6509830173)) (node (lf 33539064438813) (lf 963880277192015912) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 882780298318807048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8560172046994641551398) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 7305793452179133595690) (lf 1138821)) (node (lf 1466531) (lf 684626312492679184) (lf 1466531) (lf 1466531)) (node (lf 138551150198964) (lf 1135043453861691432) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117))) (node (node (lf 684626317392527492) (lf 3293509) (lf 1098981670956924988) (lf 684626317392527492)) (node (lf 59926403915789) (lf 8855401004873196158992) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 1135043453861691436) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1098959680723648524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 9150485864056349065240) (lf 33538661720085) (lf 33538661720085)) (node (lf 63228026216531) (lf 1008919572671742016) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 1044946171204288524) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069845) (lf 136350381572140) (lf 51129237069845) (lf 51129237069845)) (node (lf 66524279119897) (lf 9298275991627431346204) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 882810540257738772) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 6936804524210208047140) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9002857882564526833714) (lf 2483101701)) (node (lf 30239724216359) (lf 900799095143464976) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806492703664705568800) (lf 1080962874132037676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 6936741458422261956616) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3318163) (lf 1044946171472969802) (lf 24740957921293)) (node (lf 11745452175) (lf 810731499300388888) (lf 11745452175) (lf 11745452175)) (node (lf 614469) (lf 8855337974269622157364) (lf 614469) (lf 614469)) (node (lf 16175194287) (lf 846767993437601804) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 89620398571544) (lf 3691192343) (lf 3691192343)) (node (lf 134702859493557) (lf 1080949679992406044) (lf 134702859493557) (lf 134702859493557)) (node (lf 2007237) (lf 8043744296414825070664) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 8560027921910960783380) (lf 16577880279) (lf 16577880279))) (node (node (lf 846764701413228692) (lf 1008905283517022260) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 33539064422427) (lf 1008901980485435432) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369885) (lf 105014501408806) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606779068) (lf 9002893903664964468772) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 8560136028093227171896) (lf 1006706695)) (node (lf 22542605918217) (lf 6715398548333900709904) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 1080966172666970156) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 828737105475076104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 63225878454323) (lf 981868287690637336) (lf 63225878454323) (lf 63225878454323)) (node (lf 7315628101) (lf 1080963973643763766) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 846774590507466764) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598984) (lf 1134996726765027356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407855638) (lf 6862999529118679597084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843415) (lf 8855446074954330406990) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 846758101054357524) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269903) (lf 981886984287633466) (lf 1269903) (lf 1269903)) (node (lf 9224227824150620029098) (lf 102258876825640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1098986074036666436) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 6936777503711955402790) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666164743) (lf 3391803) (lf 1098979471933669432) (lf 22541666164743)) (node (lf 102816082649227) (lf 1008885487811166224) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259987013) (lf 1117002666804314156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 891787500258377736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286643) (lf 9150404799263056248856) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583948873) (lf 1135009369000771642) (lf 7583948873) (lf 7583948873)) (node (lf 66528306044981) (lf 945859281344233484) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269787) (lf 98966985670700) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1080949679992602652) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 882810539452432392) (lf 16711950537) (lf 16711950537)) (node (lf 8255266875) (lf 9002758795676143108132) (lf 8255266875) (lf 8255266875))) (node (node (lf 4362346513) (lf 1080973869248479267) (lf 4362346513) (lf 4362346513)) (node (lf 35738221977629) (lf 1117002666804314152) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 990866690986311688) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 909818391442309158) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 891806191956049962) (lf 1138823)) (node (lf 55528894308389) (lf 9150269686876188377104) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 95661806960684) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 8117306057544056471560) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609030) (lf 3293511) (lf 8560181070686570725444) (lf 900803498022609030)) (node (lf 11068532865973856059404) (lf 9150593946049359642640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 7600959373956556062766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 828752495148040204) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 783715955024183312) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447603) (lf 9150512885654113337368) (lf 103916265447603) (lf 103916265447603)) (node (lf 16309248211) (lf 1080987063388209216) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 1044956066809085964) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 837765199141748782) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524279021593) (lf 102258474057768) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 860288694903832612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8117396144929766834212) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 882803390747803698) (lf 4630618117)) (node (lf 30239724199943) (lf 1008885487810969616) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 100059853537324) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 6789203534629336137736) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 1099005860212736104) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 927825091356852248) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241738821) (lf 8855364995867386429492) (lf 6241738821) (lf 6241738821)) (node (lf 16040911023) (lf 1044926379994693644) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 837759151089598488) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 819740897712635932) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 8265123239698251857992) (lf 14832672917) (lf 14832672917)) (node (lf 9150697582724241866934) (lf 8560036929110215540756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 990895282651873428) (lf 100066497396790) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558541550600218) (lf 963869282075574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 105014769844266) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 9002902910864219226148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 7453367412465659838520) (lf 9597689991)) (node (lf 57727112241161) (lf 6863008529720864587792) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393167559) (lf 113254932676652) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 8117414143935113560072) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892968591) (lf 3342701) (lf 13892968591) (lf 13892968591)) (node (lf 102816619602099) (lf 1134990677302935576) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 7896107283534492270646) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1098976173398310924) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462601) (lf 4295295011) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 819740898383806492) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101255881) (lf 9298239990318203011150) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 9002902902068126203924) (lf 16712114361) (lf 16712114361))) (node (node (lf 1564823) (lf 113260637044800) (lf 1564823) (lf 1564823)) (node (lf 1548349) (lf 109955995140136) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 134153237332076) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 8560118003799113007142) (lf 2023615) (lf 2023615)))) (node (node (node (lf 40134926016521) (lf 3244349) (lf 8560172059089269456956) (lf 40134926016521)) (node (lf 1053944579064422562) (lf 7600959357463881646096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729259986953) (lf 1080977167783411756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3539321) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 9150422813661565763608) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583948817) (lf 9298059835337991585850) (lf 7583948817) (lf 7583948817)) (node (lf 13724936103172250566708) (lf 1098981670956531724) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361555) (lf 102265520603180) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136309) (lf 8043681221830785957916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 122606686879756) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7231889378995314442276) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813393) (lf 1008919577168183374) (lf 10805813393) (lf 10805813393)) (node (lf 68723839311901) (lf 981902372551442472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 6051198663690790535176) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 1098969576329019430) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8117396148228301717546) (lf 155653)) (node (lf 303139) (lf 1117010366271782998) (lf 303139) (lf 303139)) (node (lf 95509714816837451367415836) (lf 1080983764853276712) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990819) (lf 8559955857719852957704) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 8117477222917199183932) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 9298059812248247402512) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 1135024762163740716) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943787) (lf 738671705165299724) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 1008889885857677336) (lf 64324987412501) (lf 64324987412501)) (node (lf 794641) (lf 9298276008120105762874) (lf 794641) (lf 794641)) (node (lf 139104664576181) (lf 1044942872669356044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14698111123) (lf 109964249595948) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 8855364982673246896156) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 120952655151116) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 765702103854563364) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3277077) (lf 6936804531906789441586) (lf 1335435)) (node (lf 125906229436549) (lf 7379400270195359711248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564859) (lf 819754091852234796) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3342675) (lf 1044942872938086468) (lf 2885804043)) (node (lf 61026049777679) (lf 6862891440528599253016) (lf 61026049777679) (lf 61026049777679)) (node (lf 129207314800843) (lf 837768491032854580) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 945846087204503564) (lf 7449960527) (lf 7449960527))) (node (node (lf 12147957909) (lf 927831143100301328) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995733) (lf 85764860084252) (lf 103915996995733) (lf 103915996995733)) (node (lf 2007251) (lf 1135043453861691456) (lf 2007251) (lf 2007251)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040857240) (lf 119852807585832) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555816989) (lf 860285396503117862) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 7305757420083579682852) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 1044932977333436466) (lf 11074084997)) (node (lf 127005875364007) (lf 819734300642869264) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1080963973643681836) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 801715507710803976) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154239495) (lf 3195235) (lf 3154239495) (lf 3154239495)) (node (lf 1966254) (lf 1134990677302902808) (lf 1966254) (lf 1966254)) (node (lf 7315480589) (lf 9150666023434607001652) (lf 7315480589) (lf 7315480589)) (node (lf 7584194665) (lf 882798990016725004) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429905047) (lf 1008895936929988632) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 963856087935975452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 9298167929425630068808) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 9002812830075578630164) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 221199) (lf 1008906383028650038) (lf 221199) (lf 221199)) (node (lf 138001394393259) (lf 100059853537320) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 882810542942093372) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 1044925280752042020) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 9150404794865009737744) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466157489772093634) (lf 136347495432236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 7453367386077380771848) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956873) (lf 3539313) (lf 9731956873) (lf 9731956873)) (node (lf 133603213631667) (lf 7379508360984463310872) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998050958) (lf 8265105215404137693238) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 990893079265738764) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 113260637044776) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711868569) (lf 9298240000213807661152) (lf 16711868569) (lf 16711868569)) (node (lf 9445854497302812360888) (lf 6789149506826970382372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830105) (lf 123158389325888) (lf 2214830105) (lf 2214830105)) (node (lf 33539064504365) (lf 136347495432232) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 801715503818178568) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 846767996659007526) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 7305757423382114566186) (lf 548875)) (node (lf 1351843) (lf 1135030262339436640) (lf 1351843) (lf 1351843)) (node (lf 139100906021021) (lf 1135030259721961512) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 6272631650169745866760) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3178821) (lf 9003002003250161090620) (lf 84122371432581)) (node (lf 59926403964941) (lf 8855364976076177129488) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012103) (lf 1135030259721961516) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 882786895388639244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 7600959361861928157208) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583899665) (lf 1080973869248479296) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028021) (lf 108858899480588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8043618171440365453450) (lf 123156241842220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 8855446047466539712540) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139035) (lf 7248535564) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7305712384087305895972) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3424537) (lf 7231970451485188653106) (lf 1089541)) (node (lf 1026919682161262724) (lf 810727101253877776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664705601592) (lf 927840484519739436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3359067) (lf 1044943972449714246) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 9150287705672744402968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053955576127045770) (lf 1135006070465888308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 1098968476816801804) (lf 16175194347) (lf 16175194347))) (node (node (lf 6641530511650192507012) (lf 734172511369134104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 963856087935942684) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810629) (lf 8855365006862502707272) (lf 1810629) (lf 1810629)) (node (lf 16712130791) (lf 6936714443421567451156) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682645) (lf 98966985769012) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 138546786959400) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 945860936248999974) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 7305793448880598712356) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 7453331383668640809016) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1008885487811002384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495621) (lf 900822184887795756) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3178857) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 83567179038744) (lf 1466419) (lf 1466419)) (node (lf 893021) (lf 900819985864589366) (lf 893021) (lf 893021)) (node (lf 17248952553) (lf 93465736462348) (lf 17248952553) (lf 17248952553))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 9002839851673342902292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319055) (lf 900822190994817082) (lf 1319055) (lf 1319055)) (node (lf 138001260109979) (lf 1080963973643681832) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 107764958199876) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 7231889380094826070054) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 990893080339775544) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 9297996761853464100880) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 981894675969933356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 882780301003620360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 7600878297068635340824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 925775) (lf 1008908577555349562) (lf 925775) (lf 925775)) (node (lf 68727597867123) (lf 882808885621522444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416458905) (lf 136352529055784) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 900805692213428252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 860288693024784392) (lf 2040009) (lf 2040009)) (node (lf 8389615707) (lf 8117315080136474017828) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797329) (lf 138546787147840) (lf 2214797329) (lf 2214797329)) (node (lf 68723570860077) (lf 981894675969933352) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 891787497707765768) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 882796793678037030) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 8560172049193664806954) (lf 1204357)) (node (lf 1351717) (lf 7600743184681767469072) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913244) (lf 810743593928343596) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7453376426261984362564) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 8265123208911926280208) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490495625) (lf 8264961095818015064110) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 747687700647411724) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268876947) (lf 10939293740) (lf 10268876947) (lf 10268876947)) (node (lf 64325524299813) (lf 9298059816646293913624) (lf 64325524299813) (lf 64325524299813)) (node (lf 12470512451469747699730) (lf 1080977167783411776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 111057922768908) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 136352529055788) (lf 33537319477269) (lf 33537319477269)) (node (lf 35737953443865) (lf 95660598984744) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675210) (lf 105013293449236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7231952429390097743908) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 7748515314347014651954) (lf 4630585349)) (node (lf 25841275035655) (lf 927820693310341136) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 1116991671687872556) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7231889363602151653384) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3375457) (lf 990907373990936658) (lf 1946296333)) (node (lf 16040452267) (lf 819738698689347608) (lf 16040452267) (lf 16040452267)) (node (lf 761931) (lf 9150485879449511854132) (lf 761931) (lf 761931)) (node (lf 16040943823) (lf 882796790993436684) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 107212584615960) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 1116978477548240924) (lf 101716973625493) (lf 101716973625493)) (node (lf 1613973) (lf 8265105225299742343240) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 738671709997269012) (lf 16577880247) (lf 16577880247))) (node (node (lf 990879889489084564) (lf 1116991674574110772) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 32439015923739) (lf 819754091852234792) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 122606687453222) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054572732) (lf 7453376408669798318116) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 846777892263657528) (lf 2617319431)) (node (lf 57727112241189) (lf 810727102059282448) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 1116994970222805036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7231970428395444469768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3342697) (lf 13892706443) (lf 13892706443)) (node (lf 32439284424723) (lf 1008889885857513496) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241689613) (lf 1116992771199598646) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 882803388063301644) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345582600) (lf 10939105320) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730989123407757334) (lf 810733699129049116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761481) (lf 9150593980134220103758) (lf 1761481) (lf 1761481)) (node (lf 141303956283625) (lf 9002857866071852417044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564827) (lf 1008908582051905594) (lf 1564827) (lf 1564827)) (node (lf 9224227824150620029082) (lf 900822184887795752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 120953527591004) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 6936804525309719674918) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666164741) (lf 3440955) (lf 7305793462074738245692) (lf 22541666164741)) (node (lf 129205167055019) (lf 1080943082922835984) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 1135017065582231596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 909801898767892488) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579237) (lf 9297978751853001097240) (lf 31339638579237) (lf 31339638579237)) (node (lf 5302198289) (lf 7600959380553625829434) (lf 5302198289) (lf 5302198289)) (node (lf 112434676557187077582389300) (lf 990895278289027084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3959660571) (lf 98960543219756) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558581) (lf 1116978477548437532) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101141145) (lf 1044940126038065160) (lf 15101141145) (lf 15101141145)) (node (lf 8255135803) (lf 6567806592340562624548) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830161) (lf 1080973872671359048) (lf 6509830161) (lf 6509830161)) (node (lf 68723839311925) (lf 1135017065582231592) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 1044909887320064008) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 8560280133385698639910) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 909820590465564714) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 702640709391581200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 900815587817930796) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609028) (lf 3342663) (lf 891820485607211076) (lf 900803498022609028)) (node (lf 11068532865973856010252) (lf 9298167898639304491024) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 8265042160611307880494) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 846766893925957644) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339658901) (lf 819744752043212816) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 8265123213309972791320) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1117015860944044096) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040563618513076) (lf 120953527566348) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 51131384569869) (lf 95668450885678) (lf 51131384569869) (lf 51131384569869)) (node (lf 101717107974297) (lf 4295327784) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 860290893927120932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 8560118002699601379364) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 891810590002561074) (lf 2483200005)) (node (lf 56628540203047) (lf 1080943082922639376) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 900819985864507436) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 6936777487219280986120) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 981868287690604568) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315480645) (lf 9150512901047276126260) (lf 7315480645) (lf 7315480645)) (node (lf 16040714415) (lf 91266713174028) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282175639) (lf 89620398735384) (lf 12282175639) (lf 12282175639)) (node (lf 134702859460773) (lf 837755296490553372) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269451923604) (lf 8855419050058031251528) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2039929) (lf 765693307761541140) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224596) (lf 900819991971561526) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103916399648939) (lf 981883680853491752) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 882810542271004722) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 909817291930681380) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 8117450199120411656248) (lf 10134560903)) (node (lf 31338833158153) (lf 819734301314039824) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007486189767) (lf 117653516058668) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 8560136001704948105224) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842263877932630150) (lf 3211631) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 783709902341521432) (lf 100617462112403) (lf 100617462112403)) (node (lf 7449731143) (lf 8043681236124437119030) (lf 7449731143) (lf 7449731143)) (node (lf 16443662515) (lf 846777889042399244) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893321) (lf 10939269160) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 8264961085922410414108) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950551) (lf 8855446079352376918102) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 990873289130475540) (lf 17249018089) (lf 17249018089))) (node (node (lf 1826967) (lf 113262784528448) (lf 1826967) (lf 1826967)) (node (lf 35738222026805) (lf 113254932676648) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 666607512983797768) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 828753598149492774) (lf 1958111) (lf 1958111)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 882808888305942588) (lf 40134926082057)) (node (lf 1053937981793255562) (lf 8043681215233716191248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7047028805) (lf 1117005965339246636) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 990866692060708872) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 9297996766251510611992) (lf 33538661834773) (lf 33538661834773)) (node (lf 794697) (lf 8855446063959214129210) (lf 794697) (lf 794697)) (node (lf 139104933028083) (lf 891820483057057804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 4295327779) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558569) (lf 8265042150715703230492) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 107756703440908) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 7305676355290286866468) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100813469) (lf 1008919579315667022) (lf 15100813469) (lf 15100813469)) (node (lf 33538661785629) (lf 1008923970718318632) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 6124985639985762959368) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 801734199408476202) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8560118005998136262698) (lf 286725)) (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 95509714830349899516968988) (lf 1135026961187029032) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8929278100447367282850) (lf 666607518889443336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 909830486070214716) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 7896134284241535614992) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512069) (lf 1080983764853276716) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 765693303332175884) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286629) (lf 1080947480969347096) (lf 33538930286629) (lf 33538930286629)) (node (lf 925713) (lf 927851479636181056) (lf 925713) (lf 925713)) (node (lf 16443662517) (lf 107759387836428) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550627467) (lf 113260637044780) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 8265123215508996046876) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 122610311200780) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 9002776810074652622884) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3293461) (lf 7231952437086679138354) (lf 1597579)) (node (lf 98967120789636) (lf 8264843985735028801552) (lf 98967120789636) (lf 98967120789636)) (node (lf 1564855) (lf 837768490630152236) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 6936723444023752441864) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3359063) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 702645109048705048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410416439435) (lf 9150422829054728552500) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 990882084149297164) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626117) (lf 963859940119330832) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460787) (lf 837755296490520604) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728661) (lf 7896134315027861192776) (lf 1728661) (lf 1728661)) (node (lf 7986896983) (lf 6272631656766815633428) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136351858475188) (lf 123151745122344) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369947) (lf 860288695038050342) (lf 8389369947) (lf 8389369947)) (node (lf 139105067049149) (lf 8560136017098110894116) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 1098976173398786098) (lf 13221568645)) (node (lf 819750800901554310) (lf 79169132527632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6778593349) (lf 1116992771199516716) (lf 6778593349) (lf 6778593349)) (node (lf 16577781927) (lf 9002812823478508863496) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3260771) (lf 5301723143) (lf 5301723143)) (node (lf 16107552912) (lf 810731499300421656) (lf 16107552912) (lf 16107552912)) (node (lf 761925) (lf 9298276004821570879540) (lf 761925) (lf 761925)) (node (lf 8657969261) (lf 891806189405683724) (lf 8657969261) (lf 8657969261))) (node (node (lf 7896026202252887867526) (lf 1116999920173121560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 1008892084880769052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650887) (lf 9150666034429723279432) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 6936804515414115024916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86441664369572614215221262) (lf 1116992774085738550) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138001394393243) (lf 900819985864507432) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353181) (lf 909834889686761540) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 1098968476817391652) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 891813888537444408) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 837748699823554576) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7896134315035445444742) (lf 138546787123244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 7748515291257270468616) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715081) (lf 3178869) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 9150395792063801491480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998018190) (lf 9150593966940080570422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1044936275599491084) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876937) (lf 123156241842216) (lf 10268876937) (lf 10268876937)) (node (lf 135801968320663) (lf 8855274910680699322396) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 105014501302310) (lf 1843401) (lf 1843401)) (node (lf 2056315) (lf 6936723459416915230756) (lf 2056315) (lf 2056315))) (node (node (lf 2214830097) (lf 136350381572160) (lf 2214830097) (lf 2214830097)) (node (lf 33539064504349) (lf 138546787123240) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 828737101985054728) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 9002857875967457067046) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8560136020396645777450) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 684626310882066448) (lf 1368227) (lf 1368227)) (node (lf 139100905971869) (lf 1117024657037197352) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258181) (lf 6567779555349635563528) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3195205) (lf 1044938474891575356) (lf 110510650499205)) (node (lf 33538124849165) (lf 9150512881256066826256) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 1117024657037197356) (lf 13490512009) (lf 13490512009)) (node (lf 7584194667) (lf 990873288056143884) (lf 7584194667) (lf 7584194667))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 8265042148516679974936) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096273) (lf 1117002666804314176) (lf 7584096273) (lf 7584096273)) (node (lf 16712114405) (lf 1098987168514752524) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 123158389325868) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 9298167905236374257692) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 14966161420) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 801730900873592868) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 872488965) (lf 3490073) (lf 8560136024794692288562) (lf 872488965)) (node (lf 1026919682161262724) (lf 819734300642836496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228421268288241696) (lf 981883680853491756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 747672312182259720) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3391835) (lf 1098987168515063878) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 9297861658262689251352) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1053962173196812426) (lf 7600959377255090946100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 765703198936973324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 89620398538776) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 981870486713860124) (lf 103916265447589) (lf 103916265447589)) (node (lf 2007261) (lf 9150512912042392404040) (lf 2007261) (lf 2007261)) (node (lf 16712130775) (lf 7231862348601457147924) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719763613) (lf 900818892459933748) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064487979) (lf 95661806960680) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 990896932522786854) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 8560172045895129923620) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 882795696851320965) (lf 3375405) (lf 7748479288848530505784) (lf 882795696851320965)) (node (lf 8486322024707295297670) (lf 1080943082922672144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 927843783054671916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 8117396129536604045320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 32439284441139) (lf 900803493190008856) (lf 32439284441139) (lf 32439284441139)) (node (lf 761869) (lf 927841584031465526) (lf 761869) (lf 761869)) (node (lf 140753663541480) (lf 1098971775351734284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10330428900450345598996) (lf 837759151358033948) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772796967) (lf 783712101364776988) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130793) (lf 7305757411287486660628) (lf 16712130793) (lf 16712130793))) (node (node (lf 1564833) (lf 927843788759089210) (lf 1564833) (lf 1564833)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 107759388057668) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8560054953404329705510) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3522871) (lf 9003002001051137835064) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 900799095143661584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1008916274136809516) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 9002893888271801679880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5570207763) (lf 3342709) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 647185) (lf 1080966172667019322) (lf 647185) (lf 647185)) (node (lf 68727597867109) (lf 891816085010481164) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416393353) (lf 95668450738220) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651826838) (lf 927827290380304412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1646745) (lf 860290892048072712) (lf 1646745) (lf 1646745)) (node (lf 8389615675) (lf 8560036937906308562980) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346521) (lf 927851485340483656) (lf 4362346521) (lf 4362346521)) (node (lf 68723570860061) (lf 1008916274136809512) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 909801896485683208) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 8560181054193896308774) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 882798992701292586) (lf 1335429)) (node (lf 29140078370853) (lf 8264825971336519286800) (lf 29140078370853) (lf 29140078370853)) (node (lf 138551150198940) (lf 819750793317302316) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3162439) (lf 7748524331441874059332) (lf 900799099506311300)) (node (lf 11068316684945203691532) (lf 9298140877041540218896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1008901980485582894) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 765702099425329164) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516339626131) (lf 89619861667856) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299797) (lf 8265069170114444247064) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470512453668770955282) (lf 1117005965339246656) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664461493) (lf 990907372917112844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537050976269) (lf 138549404860460) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023593) (lf 98959536521256) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 860278799299035172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 7305739405685070168100) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 8117450195821876772914) (lf 1409392645)) (node (lf 56628003282983) (lf 963849490866176016) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 1135006070465789996) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8560054936911655288840) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020038157) (lf 3408225) (lf 1044956067077619804) (lf 3020038157)) (node (lf 11745419407) (lf 83567179005976) (lf 11745419407) (lf 11745419407)) (node (lf 893003) (lf 9298059832039456702516) (lf 893003) (lf 893003)) (node (lf 16040943791) (lf 891803990382395404) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 783715955561054232) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 1134992876326158364) (lf 134702591025317) (lf 134702591025317)) (node (lf 2007189) (lf 8855401035659521736776) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 9002749779680795328532) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939732) (lf 1116999922052169780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 67623924949035) (lf 98960341893160) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1098983323579875366) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204125884) (lf 8560181053094384680996) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 9002857885863061717048) (lf 4764803079)) (node (lf 31338833174537) (lf 8264952072126085890064) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1135009369000722476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 7305757404690416893960) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 3178861) (lf 11745222791) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 1080947480969183256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315431437) (lf 1135007169977516086) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 891810587452260364) (lf 7718199347) (lf 7718199347))) (node (node (lf 84122774184073) (lf 4496654376) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 9150395794262824747036) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 9298167932724164952142) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 8117450179329202356244) (lf 16712114409) (lf 16712114409))) (node (node (lf 1826971) (lf 1116994973108994106) (lf 1826971) (lf 1826971)) (node (lf 9224227824150619963546) (lf 1008908577555300392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 122610311331932) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7231952430489609371686) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 7453367414664683094076) (lf 22541666230281)) (node (lf 129204361715851) (lf 1116971880478670864) (lf 129204361715851) (lf 129204361715851)) (node (lf 7047028807) (lf 963883575726948396) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 945830695786921992) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 837753097870065688) (lf 31339638579221) (lf 31339638579221)) (node (lf 7584096335) (lf 8265042167208377647162) (lf 7584096335) (lf 7584096335)) (node (lf 13724918087124272316468) (lf 1044938474622779404) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107144219) (lf 100066497314860) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813353) (lf 1134992876326354972) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950489) (lf 105014366601228) (lf 16711950489) (lf 16711950489)) (node (lf 16980599027) (lf 6789167521225479897124) (lf 16980599027) (lf 16980599027))) (node (node (lf 6510092321) (lf 1080973869248479299) (lf 6510092321) (lf 6510092321)) (node (lf 35738221912093) (lf 1008919572671741992) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 74774038544392) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 990883184735125542) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 990885383758381098) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 702640709660016656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516155) (lf 1008901980485435436) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 738665112927502344) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3424585) (lf 8117477227315245695044) (lf 1138699)) (node (lf 1433647) (lf 9150666003643397701648) (lf 1433647) (lf 1433647)) (node (lf 6107553867) (lf 8855337970971087274030) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 882795691481792524) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537345173) (lf 837759150552727568) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740181) (lf 8855446045267516456984) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929206034056095482002) (lf 1135030259721961536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1098999263142838284) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 900815593925050414) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136901614297269) (lf 109955994976296) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 882810541331480612) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 828752498637864996) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 9002902918560800620594) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1116971880478474256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 927841584031383596) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 7231925392399170682888) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1008889885857480728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5033730061) (lf 9150566944242804670516) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 801734195516096524) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 107212584779800) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 85766202294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9298140907827865796680) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 6789203541226405904404) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270363) (lf 927841589735833654) (lf 270363) (lf 270363)) (node (lf 103916399648923) (lf 1008905279020367912) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 860290895269298232) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 945846088949710884) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 57728185999397) (lf 7379517363785671557136) (lf 57728185999397) (lf 57728185999397)) (node (lf 113812943986823) (lf 119852807749676) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751456828358694338600) (lf 846751503984590856) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 8264925054926368129048) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 8265042165009354391606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 882806686598234124) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393367) (lf 4496818216) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 837755296893321244) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255833) (lf 8855446081551400173658) (lf 15101255833) (lf 15101255833)) (node (lf 141303956185273) (lf 1098959680724369428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564815) (lf 117658683621440) (lf 1564815) (lf 1564815)) (node (lf 35738222026797) (lf 119852807749672) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695200) (lf 738665108095467528) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 7231970444888118886438) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 8560181066288524214332) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 8265042144118633463824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 4899512329) (lf 1135020364117164076) (lf 4899512329) (lf 4899512329)) (node (lf 7315742795) (lf 9003001974662858768392) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 900803493190172696) (lf 64325524299827) (lf 64325524299827)) (node (lf 925769) (lf 9150593969139103825978) (lf 925769) (lf 925769)) (node (lf 16712114419) (lf 909834881834975244) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 10939269164) (lf 12550643867) (lf 12550643867)) (node (lf 35737953558553) (lf 8855337961075482624028) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694811) (lf 107764957872140) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 7748398213060121411620) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780625) (lf 1080977171206242382) (lf 10805780625) (lf 10805780625)) (node (lf 68723570810925) (lf 1080981565829988392) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 6936804527508742930474) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 828755797172748330) (lf 155655)) (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 103916399665309) (lf 1080987063388209192) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 9002677715489687502856) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3522881) (lf 8117513251714218213436) (lf 84122371432583)) (node (lf 33538124898317) (lf 8043708236831480463376) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 1080987063388209196) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 828743699054886924) (lf 16846250155) (lf 16846250155))) (node (node (lf 29138736029701) (lf 3359103) (lf 29138736029701) (lf 29138736029701)) (node (lf 33538930286613) (lf 1116976278525181976) (lf 33538930286613) (lf 33538930286613)) (node (lf 7584096329) (lf 981894675969933376) (lf 7584096329) (lf 7584096329)) (node (lf 139104933028069) (lf 1098986069003108364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 117658683621420) (lf 14698111115) (lf 14698111115)) (node (lf 35737953542185) (lf 8855419025868775440412) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 127558314950668) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 6789203550022498926628) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3326229) (lf 8560118010396182773810) (lf 1335443)) (node (lf 125356406513826) (lf 9297861653864642740240) (lf 125356406513826) (lf 125356406513826)) (node (lf 1564847) (lf 98960341893164) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3424599) (lf 1098986069003436100) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053962173398212802) (lf 900818886352961588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 1044925280483049484) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 1008895936393117712) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 85766202261532) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832787653) (lf 8043708267617806041160) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 6567779561946705330196) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 121506572230805) (lf 121506572230805)) (node (lf 136351858475160) (lf 131948911886376) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869853) (lf 860290894061338662) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719037) (lf 846766897147379748) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 7231970454783723536440) (lf 11074183301)) (node (lf 1035927981531652258) (lf 900799095143497744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940559313576148996) (lf 1135007169977434156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 6936804508817045258248) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 16107552912) (lf 819738698689380376) (lf 16107552912) (lf 16107552912)) (node (lf 892997) (lf 837769590544482358) (lf 892997) (lf 892997)) (node (lf 13577380161132323242088) (lf 990885382684229644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1080949679992438812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 9298239987019668127816) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 8560117993903508357140) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 1319067) (lf 1319067)) (node (lf 102816351084699) (lf 927841584031383592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 945863686705791044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 6789167522324991524902) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 909828287046959160) (lf 13355901063)) (node (lf 1400875) (lf 7379535378184181071888) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 927851479636181036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 8117450172732132589576) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 87970662170760) (lf 3228021) (lf 87970662170760) (lf 87970662170760)) (node (lf 8929061901273753084066) (lf 819738699360550936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 647241) (lf 900822184887844922) (lf 647241) (lf 647241)) (node (lf 9224480056519836713138) (lf 101162317971468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416393365) (lf 131952334995496) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 860277697908342792) (lf 2040033) (lf 2040033)) (node (lf 8389615731) (lf 7231871364596804927524) (lf 8389615731) (lf 8389615731))) (node (node (lf 4362346525) (lf 136352529055808) (lf 4362346525) (lf 4362346525)) (node (lf 68723570860085) (lf 927851479636181032) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 846751500762972168) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 7453367402570055188518) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 846770195682263082) (lf 1106053)) (node (lf 1400995) (lf 684626311150501904) (lf 1400995) (lf 1400995)) (node (lf 103916332548252) (lf 1135039055815114792) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047258149) (lf 6789140484234552836104) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3260741) (lf 9003056046445689634876) (lf 110511187435657)) (node (lf 59927477723173) (lf 8265105194513416765456) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 1135039055815114796) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389533805) (lf 81371108376588) (lf 8389533805) (lf 8389533805))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 8855337958876459368472) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1135017065582231616) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 990902974870536204) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025429) (lf 131952334995500) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119913) (lf 9298239962830412316700) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 9002812838871671652388) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 846774593728774194) (lf 1409359877)) (node (lf 1368103) (lf 79169132494864) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601568) (lf 1008905279020367916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 6789167505832317108232) (lf 7986815079) (lf 7986815079))) (node (node (lf 909820593553129611) (lf 3490139) (lf 990902975944425546) (lf 909820593553129611)) (node (lf 11745452199) (lf 83565836828696) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478159274122) (lf 8265042163909842763828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 828753594659684364) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910035) (lf 107212584583192) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447573) (lf 1008892084880736284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810581) (lf 9298086864632337252424) (lf 1810581) (lf 1810581)) (node (lf 16712130743) (lf 7305649324896429572116) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730837) (lf 927840490224205876) (lf 121508719730837) (lf 121508719730837)) (node (lf 67624059232307) (lf 900815587817930792) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057693) (lf 1044940128051331110) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 882795694166409252) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3391789) (lf 8117414170323392626744) (lf 1105927)) (node (lf 31338833174565) (lf 1116971880478507024) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1008908577555300396) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 8560117987306438590472) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892722831) (lf 3260777) (lf 13892722831) (lf 13892722831)) (node (lf 32439150206995) (lf 927825091356885016) (lf 32439150206995) (lf 32439150206995)) (node (lf 892941) (lf 1008906378532094006) (lf 892941) (lf 892941)) (node (lf 1990771) (lf 828760191729549324) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 89620667170844) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855654) (lf 8264925057125391384604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8265123242996786741326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 8560136008302017871892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269911) (lf 963872585778118714) (lf 1269911) (lf 1269911)) (node (lf 7010609527555859234970) (lf 1135007169977434152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 122608700719172) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 765703203366191142) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 1044936275868319800) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 927820693310537744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4899528773) (lf 1080973869248479276) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 8560181037701221892104) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3252619) (lf 5570453523) (lf 5570453523)) (node (lf 1482805) (lf 8855256894083166552088) (lf 1482805) (lf 1482805)) (node (lf 6510207049) (lf 1116994970222854202) (lf 6510207049) (lf 6510207049)) (node (lf 68727597867061) (lf 909830483788398604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6789122479188201341064) (lf 95662008287276) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 1008892084880932892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2039961) (lf 846751503112175624) (lf 2039961) (lf 2039961)) (node (lf 8255332411) (lf 747687705345048612) (lf 8255332411) (lf 8255332411))) (node (node (lf 6509830169) (lf 1008916278633300040) (lf 6509830169) (lf 6509830169)) (node (lf 35738221977645) (lf 1080973869248479272) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 945830694041518088) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 891803992932794406) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 8560181056392919564330) (lf 1597573)) (node (lf 29139809902597) (lf 8855121781696298680336) (lf 29139809902597) (lf 29139809902597)) (node (lf 138551150149788) (lf 837765192095219756) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852564549) (lf 7453223270889304653832) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3260743) (lf 8117459212916736180292) (lf 900803497552822404)) (node (lf 11068532865973856059428) (lf 8855446040869469945872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012041) (lf 1135002771931004974) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 801730896981164044) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312403) (lf 89619861700624) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 8855364980474223640600) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698602707) (lf 1008926169741606976) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 115455969345548) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 810743601377476654) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524816023577) (lf 100059182366760) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 7453313358275015016484) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 8560172053591711318066) (lf 2483134469)) (node (lf 30239321546759) (lf 981863889644093456) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 837769590141796396) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 765686710691774472) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3440993) (lf 1098999263142969436) (lf 3020136461)) (node (lf 16040452263) (lf 900803493189976088) (lf 16040452263) (lf 16040452263)) (node (lf 614413) (lf 8265069185507607035956) (lf 614413) (lf 614413)) (node (lf 16040911055) (lf 909818389160312844) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 819744752580083736) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025301) (lf 810733698323677212) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482309) (lf 9298122893429356281928) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282853224602) (lf 837769597188259894) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 94905178124558541550665754) (lf 900818886352863272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 882810541734133802) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 891802893421166628) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3440943) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 57728185999399) (lf 9150395787665754980368) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 109955995140140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7748479262460251439112) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 1116976278525018136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315628045) (lf 7600959378354602573878) (lf 7315628045) (lf 7315628045)) (node (lf 16577896691) (lf 97863783038988) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893333) (lf 100066497314856) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761433) (lf 9150666037728258162766) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 882786898073387028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237135) (lf 1135009371618508858) (lf 1237135) (lf 1237135)) (node (lf 9224227823600260169882) (lf 1135009369000722472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 127558314983528) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 8117396146029278461990) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40133852274697) (lf 3178813) (lf 8117450201319434911804) (lf 40133852274697)) (node (lf 837765199679471754) (lf 1134986279256588304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 4899528713) (lf 1008919572671741996) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 9002956938666584981512) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 8264979098121896673304) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510206993) (lf 8855337977568157040698) (lf 6510206993) (lf 6510206993)) (node (lf 13724936101522781798452) (lf 103361341259788) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107389979) (lf 100060054863916) (lf 6107389979) (lf 6107389979)) (node (lf 31339772813337) (lf 7600959364060951412764) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867253129368) (lf 105014500835340) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 6936741473815424745508) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813401) (lf 963883580894396494) (lf 10805813401) (lf 10805813401)) (node (lf 68723839311917) (lf 1080977167783411752) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 1098953083653816328) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 1044926380263669798) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1044928579286925354) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 6862891436130552741904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 1116988373152940076) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3162451) (lf 909834884116725828) (lf 2885787659)) (node (lf 25841409253391) (lf 702645107438092312) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107521035) (lf 9150593962542034059310) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 891802890870751244) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190661) (lf 89619861864464) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 9150593950447406153752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 1117024657037197376) (lf 1810643) (lf 1810643)) (node (lf 8121147507) (lf 127550597431308) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 927837191689322542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297241) (lf 113254932512808) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321755) (lf 1044940127917113380) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672121417788) (lf 9002839860469435924516) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 945853785531105330) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 1134986279256391696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 963870381587218476) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 7748434226463977652232) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 16174669969) (lf 1080947480969150488) (lf 16174669969) (lf 16174669969)) (node (lf 7315628107) (lf 8855446060660679245876) (lf 7315628107) (lf 7315628107)) (node (lf 62129856946281) (lf 828755793682972684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 927831143637172248) (lf 12282159251) (lf 12282159251)) (node (lf 6936804533563976614036) (lf 900805692213264412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 8855446071655795523656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 6936777493816350752788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270359) (lf 963870386754863158) (lf 270359) (lf 270359)) (node (lf 138001394393267) (lf 1116991671687872552) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 882810542673657912) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 8560280132286187012132) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 882806689282687032) (lf 13355786375)) (node (lf 57727112224777) (lf 7600878292670588829712) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 123151745286188) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487591464) (lf 9002857859474782650376) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973577) (lf 3457393) (lf 1140973577) (lf 1140973577)) (node (lf 133603213615283) (lf 6715425574329711493144) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998051014) (lf 9150485880549023481910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 891813885987192844) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954912905) (lf 13086752808) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669463) (lf 7379535384781250838556) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711868617) (lf 9298167939321234718810) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 6272640672762163413028) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191210140627507527822) (lf 119857706909760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738222026781) (lf 123151745286184) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821469) (lf 747672307484426248) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 8117414160427787976742) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 891816087560699964) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 8855337954478412857360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 1008923970718318636) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1044909887589253128) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161436819) (lf 3391869) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 927825091357048856) (lf 29140480991253) (lf 29140480991253)) (node (lf 598033) (lf 9298167921729048674362) (lf 598033) (lf 598033)) (node (lf 136905641320629) (lf 945863679390810124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14698127515) (lf 4496818220) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023607) (lf 9298059818845317169180) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 107758515421196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8117333094534983532580) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813457) (lf 1117005968225271886) (lf 15100813457) (lf 15100813457)) (node (lf 68723570810909) (lf 1135024762163740712) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 6936642379230459625480) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 7231952432688632627242) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p33856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f48dc51b5873e46d28b7c20f22dd0cf6312833c8457082c11541bb842206ea0afc42502bd03ce10680f2a3ab03ac16a915f0219474e0a691d1916e20ae47a882a8493191c12451cf807a111a8e6c10d22ce111a8e5c0ed1799211e47a8846a39321ac454c8bd1151219e47a8866a38f1bd48e2c4472387224447551c181d62f328dfc2b1014a09ea8dec82511d546ee322863d0ec50aee3ef82bb03bd46e6034864708d546de108877b0eea0bb206ac0d501a200a2223c433088d17c600b85f1045117e62fc801f228146d6212872f02760daa8d9c5c90fe61772574d1b315d22adc1be8bc495d30e4c57451b395fa332c1c08bd8a363082c31e90e7001e092a8d7c1e707be05cc0cf51ad830e03240ef4831911220c28c9c1f5232546ae04791a983fa05ba8d3c77b07a1469613983d0a34718f433951a18d5a1aac302519f884a04ec1b3519b82f200a24afc8b711e723d4479493d927a257c55a837f1565257e1cb8385178524f61cc8383072a2b9a497c93d125e0e5c4af493d87320e5449e4e039cb637cc0ca8e029c03466c70081990336376a700ce01032a37c28cec63d0cdd466e6ff8de7032e39628ccc05d008202428cbc2af04f145963139164a32b21744454c538f8e1f3c3d54bcd886600f40859167088d2bc65e68af093cf314c5b98b6707ba2d224b5c7f7225e4624302494592d6279c1c98944a32717243f985dd2272435a8c2c43f0d121812629d18518c60f7c62943d388460f4a8c8c1c7039e05ba669c04300ba02425e6ccd307260df45e64cd397c60e046694af195e22b041bd8b06a31f46248c5518d8f921ec28c5c05d0495462632286410fbd0b5610482d4a30f07dc0b7518587d20fd467751838ef60f4a897c7f7225d2ba6574837b15f9460631880550cba02048bfc8d1102b22c440a517d8082059404b517b86da04ec0a08096a2f310f4245863b08cd45de106863d048d45d605d82aa87ab108c1ea517388461dec1ea517182fa06da8b7c689015a09f28b6c7e30dde1e72260c6b90d6a181225fc207013e09ba25cc4c109723c0425d8f1a8973130425f84b91e093c3e23f860d088d12fe25f84c19e263c3c2688efc897b130425e90a0912322c4448422b8c4e012c115516b8c4a1c6a412c8b1104945a636586c90fbd459e449882790f6209a8b2c04b0451458e2f685ef0f0d436632390d889c7174406784e2885f1f9420d81f507ee10ba8abc7e708590cf6105833d22ad09b630a867f040e027c888826d22c3212441c515f90ba20728aed1430fea1f7a3aec74f0eba1f7a8adc2bd014e0364255485d91f621728acc20b0666455e023822aa2ab07f48a9c0cf01cd45468a8825b04aa3d9a8a8cfd504a23e4a7d8cfb10c3218548534fb19f5e18447d8514f81fe14721a8c41f06a144d620d9134a29b10f403180d908d509261068069056e09228a5c35521b145260bf817b0951451e43e88539212214a8a2c1cd03ba039a8a1c7770eea18128a0c20d0491436610690d8a27f1a1425584a700461df4302513d82ea16023dac5d701b21ed289dc77d0a32165a89cc885117722f445d5137883e0dec89ac1f5086144ce3b98177076d44c62118783225f1aac3ef512d80921132895c7090f5d06ee37280ff05d106e60dc81c7037544a618180eb0219449e307821e88ab18d402b8454a24b02a42fd85f90bea09fc0c08028a247094410e912180fe447e41d881191fa204288ec77b0fbd446e3fb87aaa23322944848828a22f097c10e5115900a222a889c7930ded4446101803705220882887c3c103bd235e47788d6a21b17cc2f6827aa2171e5437b480b901623a437b415f8e6e050c1b5415582be05540ef510981da0432883c619062e0882882c4390da203b428a5103907a208e46e88228e971d2c3a987dea20304cc39090ff82a21d1c87ec82d117a23da87dc497013143e620f81310e460d4c87bc74710ca242447850f58ef2165a879c621044d026e105820f1c15026604d800f013143ae3a6875b0fbd001621f800481e718f41ad80650495001634480ad0955000e002800321e503c607980f103bd210e87588428f6b1aec27147b38f661f143da50cf84220cac86750f38da60b52878c13b073605ba877c5d709c522664588898912b18941164805900a2252876c89521d723ec465484991f62122874c13d03bd2336318845290132024466422584160ccc11250e78c4208a2422c8fd108943961058224a1c71fa43a14229841608a2870c5331d39437e47d8842909723bc425422d841608b286ec141027e00a209bc139026e00a286dc77902fe165a86cc0690495435e20d842ea1ab0294158827ea1a70c7407a82e8a1a343441c58373070e2f32868d0d119a60dd45f150d186f20e3c5e150cf81ea1b6c17450cb8392073c0db50c982f605fc2565059a192419c26a9058a193130c25e905ea053072c0e881b6843b080c10e42f185e243248658fa905e640c2178d02906120bc41828f8ea19b1f343e2817d07a5432e17b830d1f1143268649029a0520bf41898f86a0533e7c17c9028a1933e44811830120a9431e82886c320a5431669f850314fd430e27d84ff09ce2a22860c4fd0a0213ac69447cb8f9a1f2c85fc06100ca077a85ed0bd217e00b40188e82a17f42f46fc80371bb542f601780350076377285dc1f50859) (ReplayFast.packedGroup 6 0x15a487d8bbf07522b9492883931c8d465e2869196a4bf3bcc52b850324bb16fc6604ef394ae32a45aa84e3198a0fe492e80b30b623bca8cbd1971981497692e8cc116aa32a40f39209110a20bc1fc859d016606840ba85b3197949765aa8ca903ce482444288bb0b5e46ca92dc0b71ded49660bf85b7036d495e0ff91e38ff2478a92ac625044d4436872822700224432929c45d09c9481e0fd87ff240d494603a807915ca15cc659524fa1ae0684926c82f1109489e9138446a49709041708028a4931884339524782f205ec014524582620542921c1df06c20af28b9c17d22e549063e387cf0f6148fe3bd87b08dbf1b7c3ef523d8d4e0aa232ec65d2477202441d52398ef216d43d8523782e60f7c0d0520987f2482291ac04702dd48ce1fa8c32a4631ffc2f150e98baa43a2917d0d70f3e48b6474887ea45704640878028a45309a41dc51df8ff2477a913c841112548960eb816e893b1dcc24e8580a44710b4910c82d02a1487e86e836ca4371e142cd490582760daa418c79f106224128f6c1770ee60ee2271c4e3198247d490d87f709f6140c65991ed14ad487638087aaa43732a466284e319820f642d59192a43304ec1b652178c7a485602e9140a42706f41dc51e58ffe4792908c6b10d99483e31e9140a41b05b404c520b82660542904c7e721ad138e8fa87ff2412477c90491f50ffe17442b28cb309fe139c52b8cbb03fe1abc27180cf0bc613943d285b50d9a18ec2078673084617b43ef84ad0a8a00642345209a3ea1ffc20b81fb240f17042f1520582fe1662901c64708d148060d9817d082147fe0d991fd83a2039a8cbc50b232d47ee0ba85a90ed616028fcc4fd232d444e04791549207444c48151f5998647d427e8cb2a3ef079c8f951f5998615942808cc0a3e71fc486b51f184d20aa214ac1f50fe6435c43f884f052a133c14b51df8b86477a14dd0d70536214444151ef8fe6435a8f6c4e90a0232ec66180cf0d5e13948f5c48b0d9947a630e867291c7221c47151e783fe178a8f2c1ff23c716fc2f1517b808645ea8f0c1f7023a06ca8efc1fb0bc520b64168884a3bb45d404a51dba32632a28ecc5c10365475e35382aaa38f18f48c551ad8ed615fa8d2c5dd0f3e23a445a51978aca32ca8c7c885117646ca8c0c891106945ee310822ca2eb016402d81dea2b7003441a5157838a232289fc6af09c944f600c8090a26f185c8e345e991ba17a2897c2311ec544ae35786cca253010c87251278fca448e2d785dca22722ec2ee496b841a25aa15dc4270575441e212917aa1f311e48c050bb841a463a787c43f22b52bc60189122928b1844889492f870a43e2488c5d32359243e21391a4897b130c25e490d80663c3a485c777225d24264978944920f08348cb4901884245d247fc93d15e123f620d915684db0a4413648fb8b9644f2466c435119923d601d910691df080c89348e18fe644da45ec43f227d22c601e9128915f1fd4895421b8406086a218c41b08610aa621082a884df081c1374353883e0d4a11fc205047d08f6102823c8557108415542a588420a921a7c41f069d0ab621082ac854f1084153421f8406087a110c20304410b5e10482d69113106c85d442d883610b2215c41b085510a620d84288a2710e42894453886a114a22bc43508ad16062e585809067222441948879112221a436c88910d9071645e81c4905f22f4417487b917a22ba416c8bd1059210643d8840903721ec40d481790f6205a431c87b10c50036458800c903322c440c48a19162228246fc8e111bd2166470885890a3238442848a791ea229a44ec8f5113923a648088fe915b24044564871920221c2427c901109d231648488c4901b242440648ab921222aa452c909114921be484886e90cb242443248dd91ba23a243cc8ef10f11aa647e86a8918323ec460480391f6200a44fc8fb113d1f0e48887c291b7242c3e148c9921e1f0a463c90d0f85231648387c28d53236c35445e9918a17a2461c8c30bd1230646085e8906f23242f44835918e17a20e2c835038920ce41b81c4901b20cc0e2400d901a0032403c8070019200e401800c876f10741db43b9883a0ee22bfc5cb0afd14fe2e6853e8a8317342a04515887214522eec5c90bb946fe10791bea36707d48d951a78846469a87ac5d321e946363e8918ca31708348c55185841e46128c1c4232305452e323914aa26b1fcc89a5149887e45228a7c6e5229d444630a9110a267107489950f3841643ca22ac43508a944b621d912ca277174c89d50db8b7a436a112c04704490af621382bc844f082c1134277841e09da13dc20f04f509e61078278889b10ec22645938ba6164a257c43f095d12a621f84a8894f10fc25350d38422434a270c5d709c1137e2eb84de89cb175c2724369884a0da21b6c42506d90dbe212836e87af108c1eb43d188460f421e7c423079d092e106824a848f0834123424d841a093213ec20f04f9435610790d485cb084417242e984220ba228ec4410a390916106824488d310f4234454f8baa153a1b3c42506cd0dae212836a85db084417642e784220b9a175c21105d509fe107827e88d710f42354467887a119a231c43d08c5119621e8464895710fc25544ad887e12b22cdc5d30b35165e2e985968b2b174c2ca45998ba61662864c43f2191178e2e885e2a373)) (q (ReplayFast.packedGroup 6 0x3694440831910ce368c93482d48187030c95249eba53636540618dad0c3618646d485371b690cf619e929b1b2a00ec11682ef21f20882061d29b1b2a080c4f58db501860cf447a40c393d636d46c7929b1b2a18646d5803b045a0bbc41f883d104a23740614bb9892204824f5c5311b5213446d840c3821a1bdc3c480c290d70fb46244419884e2ee205fc0bf067b4a6c19e8d94817f4a6c6ca90f9017d030e0c68423033210546d340bfa53636546bb803b045a0bbc110883f254236d49518825045a0bbc94d8d95007636ac086810b03c6080c6b284230832109421387110e2e348c4f58cf119aa325c9348173026221ac0e280c3017e0032952c52d1b594a8e9508db52536365411682ef1aee00ec110883f104a36ac086852d0b6236b2950d29b1b2a08b41778d770076088441e88dd107e20946d584251b1e4a8461c4d8f8da6363c6d14dab81da03ac6d586e51b454a8611682ef0dea4a6c6ca803b02164a841c28da4a5434a6c6ca803b045a0bbc21286f502161cec0a383a68dcb108c21280ff81fe1b941764495892a4a56022844c9b1f108c21286cf0da20bb407f8daa9aef363c6d88d7709ae4a546d6529f84f209dc94ec5ed002208a294dcd77253645946d4529b89aa36c294cc10b237a1bd294bc6db05cd4a5626a85391b51440e01d810b2206087a8e4c5310ec536be31d846885eb1b540778512845b08b46d1929505e9104e46e883c845b08b46ca8425084e0bd417f82f31b1e36941d18163228a0b0217ac42505ea08b46ca8c23067b36c41488d76845b49541168da3045636a46d782f5084a36d42098d8f067a00f48e48ca10da60b54430885d104a239408586f5028e0e5c1d18da4845b108c21282e705ca17bc009822ca3934a541818da2882736d421184251966011c94b8da3045a0bdc3108da508260e926d7d1c91b6a186430b8daea3934a648e48d94a533181c11351c98c3614c46d450f98c2a36c26d7cd95045636a26b4c6d30de92ee636682c2867b108c21280e901d60b946d142f5884a4a6c1d1814706e20cf46ca92990e760bd40b3876102da158c6c78daf1ad200ec307825f21f22ee4393813524ea47242a0529b85ea36943ec856f25311f663ec837b07022b823eccab106fa2ed219ed29905ea07640e687d9067a18946c7822d008635a43ac929b1b491f6694c84250fb215bc1d147d985ea4a5c6c7929903b21f340e687d91b4a1d8c310822d008635a494dc16f02962ac41bd8ae0a5330bd421284e3074a36941bf838317694a5e6da8425008e08b43108daf0826138c1d2873f1b49104e3e684250fb24a5c3b142f5a52a368c211842505ea365417982ff06020be46d28d8f1b6a369c1d183a5023a1c2420942f5a52a368c21282f51b6a0c0c17b8d8f1b4a4a5e0b383a285eb4a546d18425067a363c17a8da50eb20e9244ac04311294a56211842505ce0b9465985ef0db6004c6c7822d1b6a0c5c6ca5293884a109c948c05d04894a3e1f988fca51b10743b688c4a517219443e5289910e1f0a27cd289251634a427c8a7ca517143427a8a78a51329fc69584f71a7d1b7e37186dea50f1ffc8f352858e021c4c26052838bba257c3a4528183f206da93fc1890f0a165a93ec0c9019600a20bcc17b02f249ee0458087005149e60b9876d076d49de39a836ea4eb1c9c09a8352a4e704cc390853ea4e313d4567526f8c36111a418c3ed106149b628384ef170549ae27a8b7c8ceb07a433a5269870a04c439183529823194460852678286153a932c1ef02a1498e0f7920aa4c31c843a14c3f826204cc61f509d897212f484e84d5215d03e607e80f903bd2e262d585ad0b3e2e2292fc129036149760be84070361496e0f683f30fce0e242165253a4a62a642748a8ca4a7140c2768d52a4a3108c0be81dea46716dc2f1522181ae1abc92951f982fa0f52779c27b0d663bca8fac6bb01b213928f7c3dd04d247b28b9d1470551220e205917290a307d48f7484d84d20f7414c884d10a2214c44182a90f76435a8cdd0291532354c2798d40a05340a454684ef150140a628484f71a5926d6274850309f629e233bc17d230519d60b987730b4606861dc89b50341048633a85eb0ced044e089812100513316029823e99871a1c13e479f8ed61e7a660c041012532f60bc8117036532ee09981c4996703d4172486d90da1f0a5dfc17d03692b960c181de94af16640e890ee936b20bc43a483182e61db441881a09367202444644e395ca2efc8fa8ca91982138c4da89b314ae330c65d86af09f632cc06781f922a606e486581b70082074c0bd8cbc99872b940fc8bbf23ea32a466084e3136a26cc2778cb3186706e481481b71866039a52bca5715ca2efc8fa8ca90a06330265ec5d709ca077c22e919a995307ec9184c33808202249234bbf95ca30cc5df8ca898672b946198ca98b8a3312619cc3319522b942ce87e70d2a330c66081f5245e1dac2dd8cbca3b748842184cc38b822b925dfcca907ee30ca5aac04122ea00a2572cae5177e2d5466081ff0bc61ffc8fc8cc296ab32a45aa85ad23b52efe5df925d0b3a32a45aa91dba466476a8cbc82b110210c25dfcbbf19893bce34490ee994b190c2344bbf96aa32a41fc84e318661a5492d4ae59de6497c52b8ca916aa138c8cb8cc30fee1ec43e8877b0d9a140c6528cc107be) (q (ReplayFast.packedGroup 6 0x17c233537f8da603ac16b537d97ca1004593537b81d64cea9a9cbab16460fe45cd534b803209ea952c0a904f5492e108924a9b930c046e452938c224a9285dd29321753c3e2138f0ea67303ec9a9533183d24d2a990c60f26414b4e01d9330a23b183499c47578846447219bc3370ead4a8601a92d2992f1824950449d8842325a0bbc1770939499e39b9266a6f30fd48fb51178062445a662c259198935ce01f8d72a4f30fb493c523383f648ca904c1e7241149660fd9258921f1e0c487490d8866243247ac20311e922263f98888a6ef010c87350db819e44fa2e9c5d321b526b64d789b109de26b29bad37526ee275c1ef8950a6ef0f841fc894ca6eb27244f483ed129d3eae23a847b1f554dce108820f26e310449b7c41726db05f41eb536b802a005c8d04c3383f230ca9b4c05f091a45f29b3c6370c721f7a96ec63d25b9125630f8494a6b316ec9ac53658e460d429b1c5b719514d6628b8d4e950f2a1c69c8a7b09ee349a27cd35909f1353e0bf8596950f2a1c28484f31a9d2a1e54984ef150d4d8603d838124c94d7e3eb87d10dce46829aec1cf039206ca9acd35926ba13cc2858d50a6bb4d6454484f1152d4d6e34084aea6b3142428384ef15154d5e31f8466a6ab018c0ef509989f613fc27e8a969cdf34442798d0899c333842798cdc9cd307e406581de9cc342647308e6f08ea39a2730ce61213311f484c4e619cde398281ec39d048d3d66319823c9e833d0418082ff1eb13d067a08317207942662408477213139be23d846f1cdd370605f8253049e37029a9c1d503a64d4636f82eaa69f175c06781dea69b07b40a652678a46499a9a5c5a30bb94d2664f80bb15314d1e3598604a68b02ac2c484aca6871f243e887aa95cb07f4488927b0ba62b929a0c1f922a54cfe0f4819ea46f079c91b533d8fd6498299dc6d305a94ce623891ce9bab133c6ea53378db61c6a99ac6250676089a452c8a511e14cce3128335044d4cc6185821ea65f0cc41d44db38ada02426bccd79099e36ca996c4eb17e94cae3129328a6470c549915329808608a244ac33511294c9e60384ef17ed4c960b68493008a4c2a991c1990f2e375a990c25f043d2f3601e84471116217407582d524d22f32209c413043d4c7e86f880ea38b1bdc01f91c49137205c44d433d840e182419e531d87124c6e0a6882d08594c6619690e4a62f011c1144af180a62bc298ac0f502554c4e319805304b208f288bc60f222d4c461b682e8a61f0cbc20b518f83ea1fcc8c78430a61b113c24c41638082058c985c05d012d4c2607a82eaa60f011c87252c18c364b02463c8f3118d4c1602b863508a5375e36891bd2211361e6c384cf1bad4c0e0f7895f8fd617744af8746a3a704cc0f787e523a61772405c80b111d4c060568689095d4bfe36d82ea818b140458b40c18182031440152fd8776103a97dc10b237b46f437b52f98f620cc43d552f7825206ca568cad10b422b6291ec0c724794bd638b87aaa5e7031c3539172a57f48b43ce514f8da603ac223888b1126223c42e8827257d1106220914ea5e30cb411352ef862e087a976c05f08c91e863f287a0a5d71c8409987ed072e10c4440882b114e23cc0a892e98a8211e43a352e78f0a06241ea52e587f20fb457a40038c2e2394475885d1122000c223522f8fce1dac91752e38b561d0c4af85dca40701a4901526d8812460a935d26d24d62dda88ec7f72239457e8af82d6a3fb071c8fe52e18ce219cc357875ca5bf1d8433952dd855e4502706c2831c6d37f66fe8301060637e26fecdfd062e383296dc63b08cd4b662fe827ca5af227c40e48a19142218296ac7d70d994b4e18a819522114b4613d85f522814b3e34484aca59b05ac0ae81dea59721b41a952c98c6211e402a8452a54b0c54952819511d6209488444bf8cfe0a2c25f4cc58c663312403c845100d4b1e3e787c7258b1c543d652c38e6e499a960c03f044135ce01b80311bd11d5e05f842504a609441d183a502c61d5c6b952bf91ba4af616b88b107da1bda6e4c6190da6087c16a885d107135c605f824f04a609446df8dc9254e35c2927c1e7249d4aee07786d50a294ae664b88c88013002416b52b787c2309a95ac88711f1218e16b883790c620da43bc85d10ed4ace3f6874311f2221c21852b18fda10c2957c3f918a94ab624b816501314aae401881c9b1336242638d7ca553123c23452a7884a05b43b083a6a54b1b4488552a3847609ac46044198cfe1a5a05fc7dd0f9a02fc20c52a18c621b0c23a865aa53701fc94bd17f0cb543e6318865aa187027c0508db71b1e371244cc51f0b3120d644c8834912f202c44b4db5824605ba6d8c385072e30e26d6c00f045108b613c822d04ed36ae21382c09b53108c2128da781ea0bb26d2d0fd02991f663ec8bb29b4717f438d4d95884610946e892971b750876913821c9b1f108c2138d778d1202b413f49eb93d6144a19ec67f118102fe19e80be91df003c226465d8c1e19744774d65a23e020264bc5cf018e07124f5c8a1107d26d6006883e8deb26d48618d2909da29f219ec425084e45da116c5f50032093205fc0bf1aed030e02f8468817f36ac19e883910ba20f446e822d05de4a6c6ca803b107e2094086810b13d602fc0618db4817f02fc0f3822d05de363c37b86f507f21f9c1cb8da7085a) (ReplayFast.packedGroup 6 0xdbc0ef93f327594e460be939107a54fce3ee87db01ee4fcaa48d06f291f3b9426a905c84ff02a413f548da7ae22244a1548b8fda10b2a44cb6f19d60fb468e54878c7e11aa44cc8990b35521606784e0a9071fac3f68d18a90313ac5c053b58fda4ed2a3fc0cb00d54ede3f693b6a8fb00c4890821aa2db0e448b6547b9a1635141cb8b0e970f16b42cf8b86a8f307d40f481ef154909fe341827ea8ef18fc23154758196050403554739a422dc41f68cec99b304cc0988cd882ef1c840bb54499606078c5b7531b82664c6a926c7ed0fe235120d2c3f1289249340d253c5a78a14042758d10a8e31c4c9a1538d87e64e328b5c68109551b6e36d916a9467140c2748a32a21f1f743ed94592842443a06dc00f0022036aa37ca3909de28caa36c06308cd51ae341827aa8d3158423554678152077a974c13725d200a2a32c7ab06761ec2a31c32107ad49b616c926d283b073c1b549e3a83a34442738d0893b7278c27489da804b1aac13c827b081202a401254618a5a147c9af545f83a20f5aa2ec20f0422277c9e189c8a8b71f8c2d585dc915b170494345c38b864a1a3b8c39711591dbe00c84668bd304b41b7423b8e461084063849d10b623dc46482ad27261d0c3b787710476182c2f454598d0609e2454c8a91109369639081331b4a1d1aa2bc05b0289515627a8b0a8a3316ec28c54538e061b9a9b2c1310e464d924c1c7170f5926064c189810c0951464418b98a89f0f6c5cc544d8c6e19c2a25c50928453d060b78111023e49f26fecdfd08ee3d02a24c1e707e210b2974c11102dd22b6099872103da1fb41fc88fd2446220445388f325d105de2e781770ee622b20cfc1e3085a2204442882b105e067a43bc38909c51ebe38b87ae880721dc2014b3b96762cdc1ef8c24a88f1f743e887db0fae46844b5820f04220b7a59dc3f107b62ceaa22c36b06d205048a052a5a54a0f4aa21c18504f5510645b85dc85bf51041b740258d561f441e983d504220b7c13d8025234145b63f181e922d947468e885dca883073c1eb543f82fa101ca1ec2d907a550ee38b9398a87308341088368a86f1f443e487aca2db0ffc8b6419f833e05328b6c5af0dde45b42ee54358fa21f2420687ac915b22b446d543386421eb2a18c6370cdd445e0189121222d4d1e35b9346a85f2d1c1fc8c8ea85b0ffc59e45198a32353aa15c189082943f687e934ca63707b498d5429866a1eb298dc10507e24c6a432c86511e124ce49889330c09264e4c889930c0926364c5898d0c09509e16e836a8f730dfc9c947498ca2195c5d347458e921ee43a25425816e48daa11ca4909de291a8b6c8b7116a23cc47487430f7a45b2a10c0a504f519d613480b70ce94d860989360a2334464932541f8266488aa0ec4e909f63412986c06d2619504647988e90dde5042961d2c30aed506ea0a84fb09ce31daa0cc5210a9d505e1fc8b44a82b31b42748c66a587145c9615413877609e29dcc2d902bd240e0a1836e8f43078c3f185af12061e8209ac1350a7d226e44d807e9bfb37f49dc54118f361ef43a1540f88de3eb2436c41f0e4e21b493a540d85b20d1aa05c1f9269d11460998451281344640a854078b5e0fe444447af8b8a1ebaa02c4f118ed11460998450a8070b64936540185b249b49ffc1cf06dd4f3e6ab84e91ac1114622885418e421502916c13102993d067a093ce8bd317a437b479f91fa48b43cf517f80aa45fc87c53fd81e205129fdc4f11a214fe639183850e8d4fde22487198e3218a29fac7e724454fce07d81dea7e311bc85153ef89e2141c63b50ff8e4604c487f5059a0b23b9c76e84bb1dc11e663cc879520d94fb63f5815121fa1d0a9f5c03f006e3c129f4c14306d94f9e2838a4aa7cb00fc10f4471a03e40542389018a7c73c7c78284711e154f8601880371be943de87b9274a7bf03ec9d653dd915a21fa9d3c4f517494b163b093a69c0f1d840904dfd842637f470382ff1c8906fe24b8096837b0eec1a241a3834606f40d241538fa21f24962414f82a606fc0a7419f8382067a9edd3c100d21aec9ab53d98aee147c2a7486590ca49d29ebc7ed24454f561cc8b04a7a701941254bcb957e2f841be8bcaa7a314f40a2522383da488a9e7cfb91e5e0c0c7c553cda7164f2e7d793c989923aa29e3c32d22514a263b59288a78b34642748d12a78706241eb53c180d245029dfcd1309de3462993d32717dd4ef619893bb8eb20ea2989c6332626210c32d53b99bfa387a945c7ed03da4a2a54bca8b09d22a5a9dbc1ed276b10b49d9d2b50e8d4e663e887c927314ec63779260a75f019c2a38468a75b0ef417553659056219c4799365029a0c0c3a153ab8fc61bbc3a153a98022006404b51578e4604c48ab53a78eb218a29d2c05d00b60dba89cd139188a0dcc63153a387122e6a9d0cfc31f6e11c47d7539f82762414191816ea51749a4945842ca73b23c447c8865110e0d4c0df842ca7370f0413e513986f20e2c61c412b81e204aa444d1b3227222228bfd17f00fd4e662df87aaa72f0db45cb539581f214729c9c7230e8d4e4618e81b0a71f123c02f92da918f231c3a3538d8dde0e2c82a43e787ce0fcc1ed8c5487cf31241f38c64a717131c2678e9ca5574aac0865389806611fc0299313263f4c7c03f538796464e160fc81b0a70700f43699136a703)))) (q (q (ReplayFast.packedGroup 6 0x3743eb94cf058654d414e8f41271315aca8e4f4188da0bbc7a08e0f1bca09b47174f419e82530489bc4cf1d5d3fe6a638f41899e3a6249ece511fb6417c9c4906e8cd71884a18433baa66082c2f8944328660b0ca3c833b0fae533c1b4916508da0bbc7a095392a6e547449e91830cd6439c260802b0d9e3fe412a8e6b226e3a027fccfeb226e3fe2a9cd53328860b0c06686bb299e459462895379dce132482f54338fa21f241949432aa6754cca9ac2b3058554cea2194cf05861aec06695352a6e38b67168f9d2a663872716d5392a66093c71655399ca209447ed553781ce07fc9d3d3a7174d54d6a2182c3019a1aeca678e0d2a6254cc628c0e703c207fc0fe8c50aa67096c12a8f6eaa6354c47ce4c518fae41d41b687d10f921a64a8e870b23061eb432583d918a154c67738283200d531614894c4a98f0a44a63552f86320dbaa14c7d10f920cb4a1454bb8fa21f24a5d552d85160a4c7bb552b851653faa5dc68328b21024a5d9076aa4b533c7fb54c9aa4a5322a62c251298954a61418fceaa4f2fdc2748c06aa4b0a2c1488e0aa74f4e9c5cf54fb89d6354aa21c56b19d7533c3eb8ceb28853fdea7d8ff71f86094473f54fba9f638741298e2ca9f7097ca7d55238a860402a3ec05328f933ae83a831905860dbc066951b074d0a9e11882a695ef2bdc67551ef96620fd45d348e391c647baa90c1ff05860334073551f97be2cbc1fa8ba4aa3b41d4161836d019a23fca8dc1fd01cd54665ec8b9d07ea2ca2a8bcd1b0706333aa8acbdf17920dfc6045327a64e544e278850717e95446a2a8b0ea5d707b4975550f8aaa118aa86cb1b18c1542e14682811d5954265cd918f1749541e7148e1904a639e2a82cb4709ea2d02a81cea704a23ae298fc3a71c11456e029931e98a32f2c6288bdb09ea2f7a02bc05722b554066ef82531be553fe75382591d2553f67df82591ed5489e960861b007e489a715ce2b074d53de3e887c929ed53ee7b782591f8553ae1ca838318713f661a48e2b86aa0d1a704cfd91c56386c70482571c1d38aea75825d049e38aaa75d4eb1c9d3f667ec826104aa096c7b654f9849212627eccfd91ec609647cd4fd984be09447ec54f78a561eaaa7ac4b1098e39caa79c6130c1a3f0aa78c60f0c2a186c85154ef8c824502a76c641056e4502a75c2531c4553a6319865d84a619729c4c259271138fe36886d31c7d539e7ed82851f8d530e12894c29c6b38d41298e20a9cb1b4437b54e3a9c6396c70882531c49538ea718fa504b23d92a71c25104be3f82a60c251298153862748bec92d74efc8c994db09e22fd22fcc7dd0fa21f6c3eb85f912d5510e3e89442a9bf13ec27e8a06a9bb2e948c98b9aa9b7301c8c98be0a9af51e418c94d6a9b351e418c876129af0cb48f98629098153561d383191205534e5f78be709ea2fb2860d0c11a7d53462748d2aa99f0adc16154cda99a096412f8f5ea99b3e041288fcca997532c72d847b1ca5532e240847d20f153266f082851bb9531ea6094c5850a3ab280fc283203d38366fa8e0d1c39530e029821ea983014c890c615043f00c4890821ea9470844a5154bf8da252f601e9136a9770c7c3d654b98c2a087aa5bc031010952c63098fb099d733ac5b74adda32610a4440887d105621bc0a88adca8f31f443e487ad02a652c2a24c7150c512d7e5af8b6b18ae0fa46734aa995525122a32c7d10f92519297cc7d10f924be246fc8df0a0213f4684541989fa139c5c1506790a648f2675cceb07d2317a7a0c1fd01ce41d47a04b5f96be0fd41ef8c4a96bf2cfc1ee8b5e9a2f1f4407391fd019251ac68b50579dce12dc8334d1788120f5264ad4190aed2c0683782911f352b6e23d847520ad19d656d8b0115ea19d455241a19a2e33ac5b78c9518be05d43b980b704d20682a24d479289152d677a82911f49403e77b900f05063e9aa54c7ed295210c2a29c72127692c6e58d8b4707ba2d92a21c7c9130548de5bd923719e92a9e0f681e7154d4fee9df83539a120d4c68553bfa77e141c9fd51f38fa21f5ca294d198fe210c23d7c40d0fa21f243d7485990a60aaa1a9c4f51a090a9e1a98859054d2d8e094834891bf342c27d8d188d8f237c3634af795ee2d8c1ee8b44a3df1fc436351838f921f5c841c70b0ec531463f886c711c647ca58dc3f507be314257bc3f507be313a56ecadd15a62c6c8f78af6a0ef469ca219182a0eb07240eb80e6993733d469c91ef193512ce83b84c5096641d283bd083096241da554d47903da079c5544cff99fe0f841fc8b6299ff33fc1ef8b8c8aff1dac0ba85a90afd4fce3e8818127e60f5aa59d3f305d952c638184c09a0714049e74b679a060f841fc8b669a072e441ef8d02a95f287c53b54ad83820eda84ec5b90f5512f60bf91e0897312e484e84bd09ae134c84f54ab89ee3412a54d2b50e89529e95a93aa847f015c11f5493825206e2891c7e32245287e50f8a2107da2992434c7ed2925216642c8868834b04140d24a1f87c20fe450f54a589da3542941c6e90b3a4a0aa51d3f3005152862da87aaa93f046c8c3541d85b250741e9549d8e460dfc9da4e6f9cde29c2a4dc45d00d5526616e86e6a43b1f443e4921ca92f06dc29781b0855b031c156549583ce4ed2a49c7e31a395156a4994551619524e28384f116294eb63ee87db0fae) (ReplayFast.packedGroup 6 0x51849b5801f012d161601287d10f921eb40b680170d62054c0128b5b0b09054e38b8152834327ec80741538ad6009400b84972852124ca2486b1011e2d6c03691e502a604b43e887c90f5a0c6420483d9286a4be42ce86b10d5e1ab435583710fae2aa42dc851f15ba1b9c0d0863724ca20ac45b85dd13b61fac50494608c6f19d449945858fae50ec5a740178e2e005c29592f882ef18dc30f8670802f0b0c012816d02ee381ca1d802502ee4ea4a6780e50fa21f243d692f90fae2d3c2c28097002a005c28f94d68b0b1f443e487ad081250d497c87dd0fb6007c00e801b22ea53642c2818a82ef05dc35d82c2a77f140427589f8a71312d42678efc9ef34e24148828b1ef14e2676182851d394cb61318fa1908e22020bbc56502ed27ee7d089faa03f1a042534f139f86407c78f44b1896212dc264909e89633c142588f1282ef15ac0bb5327804613020bbc17705853e861498289051e3a524fdc9fb1d360a1476049fb852254b234cc6c3296905de3e887c9004a023c1d387170f5a10241ec86b90d6a125ca14849328924be42ce837100da1a642a985b90a3e3e84a678153025a4c9c30293c5083622244fd84eb02ed4c9e504948d27894bd65f7850117d947ce05483c701f6062a89bc015003a025a81ec05f26ad3fe616c8b5e9f430b748f94a099412463c4f24f398aaa0e9a6a8c4fd180d345e237847b20f933ee27e84fb09ce35425d6c151105a10a25adc05d29dd2d3ea6a85768b1f02ac2c7818a969b506479c49839d260a1c7af49599fba3e84129907890b314bc1a347039d663a741298f028007000c37b433baa4e0a9e280932c84774efca98415399f60e9a012c33b23ca0cec3648153004a4bd435786ad0d5641d411d8123235108ee8c187d727b215dc2dc852b27b64fa425388ff20b1054e19d91e502a6059c8fe870306761ac40a981fd0d920dc4a1492f90b3a0e6c67594bb1a2e009435787d10f921a64a02823b07b2260a11dc23b1fee54941538b4c8477167411d895882a70cec3648717286a2aa4012871706e20cec35886af0fa21f2483a92f928521eb4a5d859d07b2102442c8cfb280a054c4ac8ff72a4a2d3662b8c5f12bb13bc62c49599ff22f7c2778bda82a716740a948598d621ab43eb93db207a4f62012c56d00491c0e2069384854f167411dc1e728f100963d7833b271241d48f287d10fae1f743ed91690f9253e44c180250d6233ac8c188ff15521abc3c482ef0d32102497a859d054e08ec70491652a6e44dca9e423b91fe2f0ca848be3175a2ad44ae895917a22f7c5ed81310fd609a40b985c904750a9e358840907b233ac8c188ff155210a48c98885105e0a9c8b295372a7a44dca129508854f1ac4a2c8ceb230623fc55486af02a71a64a3c40258d6233ac8c188ff0fa21f2415381530f5a1ec401287030b3a4dac1149404854f1ac48c188ff15521abc34c83d908124bd42ce932710b22cf45ac8b7316ba2a945a68723026209a41534859a64e464c42c8b4f04622d6aa7cc7d10fae1f743ed91690d621ab4a13944506da17e4a1993f6963f0e5458f5389a712536e2b583a6a8f3464c214888510fa20bc4299479174a31dc60e8c41018e08c41555479a84a5196a928ff6a84b50945ea5405a64e3fdca928b45231e2cf29c4c7d106761f5c3ee87db22d241d49c44859a32610a45c08b4f10fa031c42c4cfb873a1f443e487d719f60dbc18c87aca7134be43e887c90fae1c5c29587ad29f254ba993cb2f231e2c9a701ce011c06066c12f94fe9fe70c6c1b74f3996ee13ac5be4f3183fe454a701d4e31c06540c0ca8f3104a23ce26b0d51706f60e546724d5baa0e53f412f82511fe533ee9c483a699d7190412348e391c63462667cccf07022c0a668ccd107022c125e2cfd31c8e09447c841779ac233ec6a88d5d1ab6520c0bb496b97b22fc41bf8bc48cd72f645f88397156d0d4e16c91a6867750ec1a99429067631448c191650fae25aca6782c3053a0374a8e893d0cd654f2628c6370c4219c24b5c35328ca16742f8820b06760b0c35d947907b225aa1a9d43b06761f443e48c51264e1c2c3d687ab07b2167467582c30d760d4a675cceb18a24c9c8c18637067619c430f94cf2a6a38b4a649533298a4efe7ba828b1d314c9e675833b0242533c7044c5185861aec3e487d118a21c2c3d5859d0f5a0f6419d896b92d63fe65ec919317d9314616186bb274e0cec0908ceb2a6a533c17787d718a2532406e951d1ff21204a9d4c5199d60b0c06686bb2a6a533c6289530a5eb1f443e492f499d750ec19d8ceb29b61f443e4870b0f5a0f6499392f90b3a533c16195350d761d84a92835386a64efc8c99405190d0d4e1a9919318d9536ea908ceb0e161f443e487ad07b24c9c97c859d06e2536ca845525a9925314a9594cca9230a3476554438c1e11e402a821ea64f0cec16186bb019a039c0ff8ceb264e1d84a925327a64e534a9c4c31f06dd3d066f982571bbd0cee19d94430fae533c9c4466b8cd61354a4882591fa919ae75782591dc90cee7a0944305860334a67833b01ce07fca9c953d226e15ac335553d899e379289bd53b04b244daa9dc4cf1dc954e62f8820b058651e41ec86bb274e51942ce94db8d26536aa99c25504b6454426a8e92a98f2e6c5d4837f172d50c65cd8aaf072e2ea27a0c33b2886)) (q (ReplayFast.packedGroup 6 0x1b3c2fe8dd1049e09e430c821b1b6e20e441e88dd1b6255249518c18aa930f841bf86f29b630bbc2128c3907be0f8459c86f3023636c45634d71884a0bbc61b8b972a8a35c46ce4c37aa8a36746b88425084603fc6e384392a8a367405f8d89006e430c0768205084e086c41c880304722e4a60bcc37017e108c2139547182e08c45cc4c37884a108c61b9547aa8a36746be82911b9555163ee81dd0f9a073421382c30d9a02e41604dc5884645bc6e284c31af9550e26484c51e354cf63aa91e8942b07b40f88a1491b3142444088f3114e20ac1cb850d0fd61504099882d267a175c932860b00aa236299cc13b084a1f7c99c9218aa8304ec212873710c61f7c99cc36f07360f2c99c553f808e439aa9dc207013e200a02bc20500ad37562808c769b0b37546c254118922468a209c6190826539247ec7e7071623f4440941110fd145636885148b6f05fc0fd85b7036954e638686fd0c09060e0c38182aa6b137c2cd90ee8a9f153c27255339b9a18142518598aa5f06243c283d2834b0e240d2552d8c76030aa95c61d0d991d0695a8740aa4f1adc22f84e48307060c014521b8d5e51322cdc1d109ba166a40dc81b0c09153e0eb854e9ba7062490d4dcd8efa1e043024d8b8d5e43ba6c1cd83099613346c54d839b9a360c2678dd2aa43033c27254bb815612b26e6d4bb0a563732398c6390e621812a8ec2af0fb5545e0b694d6a9b3017ca6c55098d5e541e3fd86cca9fb017c2448096a9f3011424493daa9e7116486d54ed80be1234a6cc0c30aae025aa6bc043012d37366e684cf1afd533e18b94b8a97713242638d8aa5a7097496954b38c5619c2a56c7ff22550b5636a82d4a91b00b403f54898f2a184434b54838086017404a5479a8b251266bb90eea877109439787dea59f02b4967516180d245828ebc40d0f6542fe33386630c09093685f824ca2c3191c23350eda2c20882661c3c319851b862fa85ed0ce50b9e36f82e68dbb1b8436e87de9bb30cb487946d98c7a092a36bc6d90dae1f7a6dcc77b07ad364e33686cc9b1f045c09380d49aeb031c8eb48d99102229c2a084f721f243b446647298e561ca430245d78726175a416c7210e8d20661cf92188baf01d4932882d2269150609985408afb1fd43d5443d872e44d220cc6a70842172c440888510fa229c24e88c50afa14fa05cd37701cd021635787f70d9a033c86d934100be021421e86af21de175c3fb86bd01ba18ec06180b91032106430e86730e5a1d2c485915d0ef2206e01184ac9033010404b815502f217fc864441983f2206c20c81b310321eaa40dd3850f5a20663bb90c888331e940d487df0a9a077a05cd377092a1e240c687d51b1e35d4a1d87ab0f5a06bc6c480b9099e36e205ccd89006e0a0c04f80b91036206446c883f1b2652c420c4d939b2623d46ec543b8c3a1c243394d759aea133c6d051eb850636e22a5c1f901cd021686d86af0fee47aa041c54b00ce11a2000c0850002020aa1ac61711621b4c8de543398ae0e546384c9988c651dc350c6430fbd1a7e34f86a1193148ae08c810f084e03540ef817b245550a610682bc80c7018c232542783e2435aa12c13b02dd32d6a128ca707ee32d2a12c3ef07fa343aa0cc11d0369501604a805900be13929f4c27d05794ade231846900c643ba612cc25256e30d29edc05f01294ece9d98430a7831a14253492f8cae24ba1a8c88110fa219c43794ad06a14e26384936b8b8a1eca993c7d10f8a1b32990c6650cd2450a97cc7170f654bce333866322854b8e09d83a8a5c34bcc42849b5936a086a592c3e1164934861c9837b15d92f465938be507da2f425c7c3e1171d33fe67f94888fdf1fbc3f28d20a52704dc572524383fa046c0bc81b095b72b6c82e846f20c5460e01a9292a0b3186ca7948698fd621a236dc3290db5403e3f494829dc31ccca134cdf80624c8228cc77d0a31218e39b93e88fb7191c9e04677881619da300c20910c517c63f192e28b0b175c97042bb884e490a012c6bb0d5e0b0a00bd43b0576009407287dd01c61f6c0ad81df0116005c1059165045217c457285ed1996007e25684b0802f1f5c15d8017004a039404394ed24320594071801f0b0a4a5400b802501c603943eb82bb010e53b490c81650fba1f6c0ad81df01161c5c3008ccb815612c2300c7d10f92180215dc025003e4ea415d86c902ee0b0c35d896ba2d612c215dc7c90fa2007c38b87ab004a039400b9183057614ac56e46018f5a0d1420494b30c02528a484c67904f91ebe4b586418c820e0c1ca8cca8c83337c1bd8d0c85771f443ed87c90fae4ea431b88ff0aee49b49f481430f5e19049ed92150576153c28b818a8e2b34fc69d85a316f916162f7871506920d1420494b282a7133c25a8ee0803f009400b81530112023c3eb8493092e53b42c288ff121250e41b482dd2866512400f91a1058512c625884c727112d3e2498addaa6e131c2678edc8b0b1c5c2c24a0985223dd24edc6bb087e4c9c8b546758fd617722c2c6750d56005c3e487d10f56009424986af0b0919d600b802509260b0c35a87c90fa21eac35d8585a0b216e42534153892e460a00fc7d711fe2424a1c836905ba130200bc7170b0a00940a983a10fa21f243d6831928524be400b8761003d18de009801b012d007e89b87d10fae14ac28f94490dce) (q (ReplayFast.packedGroup 6 0xdbc4fb83710e5e44d44ff88d911c10e164ec89bd070a23862b6893e870b2384440882b00ea0e144ff8a078ff6364a4fec997123224d49df89fd09d2281a9dfc997123224d49df55ab82fe4bdaad4cfdb20de094c7ce536d8422083c9b655a7ab4e25241ef8978ab4f0f741fa894cab43082c1079574a22725f44f483eb1391265e4cb8918934b53fca808ddc9347082c10689a19d5e3a641288de4933f0844106820f0f8e1f241b7899d83ae0af24cbc935132d266e1279530932f17fc2f98023095600542588565089925b629584b0926b036435d880692330b0c21d896d0c06082c2f985ff0bf6083c00a8919134624d422684b1046e206c2d98b20926b24642b289a29233265c4cd850310a213ec2748919110226744cf90db114e444c2278459126a26842a0856b1349269e2d091929333083c10581a0932f25b44cd83dd07ee0fbc4cc89a72b42265aad2c66d2255568e0918344ab0f0624ac355a18422083c20491a68d6b1ad415e4119887607f408c927d01cd47660fd91d8ab3f07a4891559d88764bcc8b4559b8e1217148eb559985c20f5aacbc7eb272556568fe806d04c5490e21d9242ab27186c23e94c2ab23150c901558f8fa64942452c82d114a1502ac6c2af0585562e6a18b7b0b5234e2ac4d203257f556490c472b8e56192273bc045012939163f392bf085538fe21d877f0f0642fa36ace3f1c8a1b5473b55878422083c3c283d6ab0b050c39b93d8ab07185c2235581a9ce3d8aabfc56b012d420e3fa9082aafb1cbc1b647698fca17723b3c7690ece230aabdc72306fe1d0a861c1750b4e0fd486152b98b9e4ae2a85c6532769260ea858982a303183488e8631230148fe2e2840b247d55e63fc91e6aaef1fac99851db8266476a44bc60b112e233291fc7f7247d55d6a648e0caae704cc9a65571871a0e64271545b83de516aab7c395280d2efe2038bbea5731a9c95c556d87f23712ab5c7e7085555a60ea87dea7cb186c9f255678e5e0da2ab2c17d079d371e16c836906ce1f3c6e351db83da1fb48ed550383da52a211fc635047d3cfe3e787ac887f16cc943443b887610fc25842f99e7e0be2a7fd4ff04be540aab1c6af09bd558616c8336a3771cbc1b491bb288906f60de8348a71b2e6c5d58ba9271a2e52aafc1f724a13e3e1cc839516113c9e00980110352062a17dc2fb06260be217dc2fb1e6a0bf479342fb85f60c547c7555daab20db2aadc2d90751556632187370185555e27a8be6aaab55142584bbb8b3e2eea949c08b2525554e05584aeaaa3190c39680c28b1b163429d554f89de32fa5e1c6af20790dde1c4837717850e16098838524c951ce1c88bb4843b186c10e4d0187ea289a5c7cba517362c8ca038baa96cb51cc5c78b6507f234025c7c3df171d368e2f68da2aa9b12a42585059a9e241647d786091f59552e37d87070c09087601f821caa93109c06880ab03bd35c66b88f1f1ae2131c7814d1189da3442aa3c4ed17e9551606780c90955550e517837f145900261d6800904dd502609994090a8144661cc813322321502a3cc6af290d519e0678d8aa85318f450753fd87063282507c13b27a501e69fe8079145201ec507407980f201dc55753fd973a291c03a8acc92071cdc48153d588b25482951c78307ad45663109158a5331a142c384aca06302b4344827a9e87161c9e04f3f86020c4c18b8f3e85f30be417f831120610be67a982f91e852066397881888c31abc23084e4a49f09dc0699478a48b0df492251978bee17bc3395111859a408a87ec6df05d9430e05b924ea1731b4407692989e0f0ad48a04dd1877a0bb26e5c1f903692c5620f8131106503160628b1d09d62c52062c4e90189371e0e783d29b8b1f9c0ba85a9249d370e399836d06de0b741d44dbf84aa09643a34dbb848e09142fa934a9b6f09dc0529466925f08c44974db18bea17f417594449afb35f479084c71e0d36a618e83a89b3b053c6cac1ed232d364626684cb1e090b5607782d49afb132426790a69ae3132426790a299671f5c5ad836c986f41e423a9072982f4ff40ef4c159d520a047654b21898e550a4dac6130c1a185c85c4977872a4f524b9cb210726347a4b7c5f50bda19ba41ec5fb0be619ba403c20f2851189e21387ff0d621f7a19bc72f06d50cae16d836685a7187c31d84870ce508f63f6813321fa20b211cd247036108de7bc90151f5e0a0c78242338096189c226421b900e08f207fd5451b3a109460b954701fe35f48618037046e364410d8dbb1b2a0c5c61b8c22843702fc21282ff043608cc6114237aa8a36746be80372186551c07f8c17017e108c2128cb31b76086c1198c2306020bcc6e88dbf066e2e5a119c20505a60b34118823912e626d210dc425084e304c1668c1481ff35f417795451b3a03fc8888dca81ff03fc6dd823301d6364410d8425046e03fc6dd8c172a8a367405f83ad1b860cbc6df824f172d08ce41c95451b3a00dc8618425046e25dc2138c15017e08144018233172d08de07f8dbb182e55146ce80bf084e0b4c1a68dbf0656370c19783311b2236246e8803b218623d441c823712de08c44aa4237817e08142138803047208dc5c9432b982e0eb410dcdb71b8a372a07fc2ef182e55146ce80bf040a108c212842701fe36246e38037087235c46c8831d064636a41958dbf1b86) (ReplayFast.packedGroup 6 0x270c9b684070f9e26c41b78387042a41d403682648bd3192c1c2801d0be608342fd801521b6454c247806d012e19cc40c89c304620dec13145cb81620f643f38914859b0b34903898a859b0a5405883d9059a25f40fa8851110a22ec4ca89790ed2561c2d08988859b25f41d5829501620f648c9859d03f202c44ca84110b4256ac4c44295870a0a5425f85c3010a0b34134898b09d22612166c4bf042219dc04285c30bd10a561c2829d0582084433b80b1081a0f641c285c3010a0b342e5829512fa4b844c242958162084433b85c3010a103416685cb042a0a522e5c0b107b20e144e989e113f20e1c91e885510a621c443e891508521edc9094295810a0a541a6c4e913b10a5605883d905290b3605883d9070a26c44d592e1135d02c605889990b95085e10c821705a20b3c02b40b18b960e1405882cd23be12fc108820f234e248c04285e904d20d322f4c9d309d227322e5c0b1059a477c4c584bf0a0213a44c780851309126e2678ed2869b082c10789fb13010aa606790ee853f0844106837106f6559c4db40b1853e02c44cc8948853f084410782cd234e02c44a68385041625244fd8269130102c614f82cd0162479449140b18162084410782cd234e245c4a8891c8163126c108820f059a469c10580b1034225e2058c84d0bd2126c14f80b102ea172c1c281e50176084410782cd234e108447d880d038a0aa443e885b10ea25d4a13842922661eec1a6890091f70844106891912ea240c4c3813311f5246609888fb8ad224c2426c29f109a0b34108820f234e23ec4e8484d8bd202c414f82cd11f62622058c1e5070a02ec105820f016227ec42642a9870a02ec2108211041a20340e2887d10b6509c21487bb0fda0dc41549567123e275247dc7f9247117a6108820f059a469c4e4895112f9126e24d83df07d225f224dc211041e0b348d395a713910ed62ce92f8854321448a382aa853f24d414f8211041e0b348d395a712f90a7e49a898b129207a4108820f059a469c4bc81731232126c108820f059a469c4bc820b1f120ed41c2820d1eca0a7c15088fb12ea25f42e483850842084410687f310a2221443e81c50bd2231247dc9250709126e49a898b129207a4108820f059a469c4bc81731232083425f89271fa20ed44a482cd070a08344be8851110a21f443d88531aea26144919467093623ec4c485ad0b723f7a47dc5a311f5249e1c2899304220834481898712fa254c428824f04a6221449394531321264e4928974926b24644cc820b05020a1c1448ea89233264c108820f059a469c1c2829d041a25f44c5895305820b0cad387f31f92245448c823110fa38c44ba8853120648f449a90db1309264e107820b13f626644c0c20b041e52447c149518416083c1f481a0859b26044a882cd0422083c1fb8401222655944a74951859a084410789e913020f741fa89d72aca25424c0c99905991dae3b2876b0eda51724a1c3db1285258e2e685cb1401250e1b991108f3b272c2b889d4897f0e1414e82c0876705fc2dd91e0859b0b343ce8385053a25241608385053a22b416142cd8f3a12fc1c2829d0c0608442f985ff041a17ec4be899512a625244bc898b0fce0f840fa88511102221443e882b108e214c49182c103f20ecc05f8fd11aea261486d80cf1286240c22c897513020dec16693611fa625c449990e90742565432b899092874d0449ac01d0bf6123423443b381ba214c1c28211003a082c10685fb041e08c44ba890307663ddc48c923d04a638c44c2900d2552436a1d9c211041a0e1411889751206261c4c585c90c06082c2f985ff0bf60a84946871d0e420dbc1b48993025a04ec1b88927073a24c41d9897102a23e2410c807b15e117a638e85e8925307dca0c49158422083486b842b10a207b41b88965122a250a3cec4bf031a4dd44ca89290422082c4be897913161f9c904876d02e616bc442887d10fe20bc43788e9267e1e7493c4929932a12fc0c69375070a0a74108820b12fa25e43f392090eda221443e887f105e21bc474927912460b04943859d235e1e763ce810306061ba41a38970924f0e142108211041a08c414f8975120620644c389310b9a32ea491c385053a0b0a25fc9950422083c1e7817d129212fc1fc897c897f0e1449184bf124b08c44a94923924625d225fc20d04163d941088fd1041e3f241e7817d07a21d94ac383ab12fa254c4c4894906f616a40f38dc51c8a48bc01b83010c3243b425f49238422083410783d1079e1f3c9ff49219f923d941428fe2923f09a44c8491b82661f941cc872127da49943cb91d09233082c106820f1f9209447bb491586f6467c4e148e18e2e475a1c2c919070a238448f891b09ee245248fc935057e258c27a8966923724d44b148e1870a265c4b24385923227f435882bf132e24d41c28927124613bc4908a07057e24d449184ef124223842b6820d057e247c4948395226a220447986b10416246c3258e090d9a267c1d3491b8fe60844106882d124a1ee4481891a870b246449a89fd041a1ac410782bd03ae0e144cb89f909e627bc4f6898b13fe250c03a95a09b2736e420749ff923224d44fe820d0d62083c15e81d7070a265c4fc84f30ada27ba4f6c9fd1232238615f801d002a36ca1c2c50909ee0e144f648d98fee1b321c2c9d9042208341c2890306ce))))) (q (q (q (ReplayFast.packedGroup 6 0x467c11d838706ea26e23e9c003042208343b5919f135226044d5476b841e08440588385053a0b041618295081e105c6dc81d50ef6108c00185f30bf61dac364875d0ada19ca3b5c43b01620e1414e82c105860a5420784170fee000c30185f30d9a511c2b783a4837f155c39c4003837e000c0ed801d002a0244105820d1c5a258c10795a1047609541a6ce9305163d7a0dfc0030ed60e1414e80b10422083c1618295081e105c6dc81bf23f9000e3b580b1070a0a7417787d305860b0414a834d0662266c11880b1070a084410585f30bf6083c49c83ab04d21d8420a8f831ee63e1433987890c221b4c2368491000608da49cc64b01620f64108820d041e06fc3b0907523fa0e9c1b7871d0f9e0f5c49c49c7816226dc20489c6939326e44a5956d138126fe07586d30c01266e3e9820b041a083c49bcf5f1ede0a2c749434d8fa60e14105820d041e266c7b18f5f04d2275c1a68981072624da4cdc3850fa608c44cd89ad069a24dc1c9823a935b0e1414e8211041a17ec10789ac93370e14118876b053a1f4c32580b107b2084410685fb1336559ca22871d137e026c13489399272272448a89d48137082c1078f7504aa026a4dfc1bf0ed5266e1c2820b041e0d344db893704d20e4c7ba4963841608341078e2d050a258c128825b29cd258e106820f1c5e093c71049478416083c4cd8941841a083c3ce47d38ed6083410781bf2b420944a62879d9f9e0a0c75d41bf803a00540df41db870a0a741608385053a076c16187d307511dae4e88385053a02c44e582c305820a540ed879d137e1dac4a0492b802e1b323b5c385053a02c416082c3052a076c1d584092b0e258c3b5892b0d2a251a4dfc20d041e082ca668e351c15076e21d8385053a02c41618603042217cc10683a30752103c20b872f288e0dbc0ed87569283105449dc01711b11e764e589d104160834107879d28c924ae05883d9127224ac49d84092b0e079c4a389410b5248ba3cec38504d20a7405882c105860a541b883d9003a0054036809708da360c3ce84092b0e1dac4958947128224ec4a7c1e70b5255b4145922e8ed70e1414e82c10586005400e8097091a436c036829506e21084108820d137e1cec1d3876b025a04cc1b789f7140a2774500871d0d4e1f9c94489988ed702c41ec83850842273c4e9872113d2277c4a789d90ed61f8c0ba81e3257126fe00a801d012e01b41b880b107b226fc4e9856b13c9274e0f68bac939f02c41ec8a0527ea27724dfc1310266280c1ce89be8f3b02c41ec89cf12722724099885524461e743f989d293970074105820d002a382404b89cb0926278474c84c91f25278600a801d041a082c7048097070a26bc13489d70ad623fa4ebc385053a084410685fb041e559c1b39445039e1f3c1eb89d5073224e24d7c20b041a083c4d749d1841a0074105801513a238242a9809693a3083410889031e7126be7af82571f0108ee105820f047526b61b39445039e1f3c1eb4981870a082c106820f04620decac0434d870a082c106820f137224ec11883812b010b360479294852b005400e834d052a025c24b82cd002a00741a68295012e124c4c0499f92060e9a4c0c20b041e08dc105820d098e13246b88ea904a63aea3e9c34d052a005400e957e853f02fc6cf82571b310a564cf8575069a0b3414a829f042a26043e989ca9303023c0fc80b102b20e8420889ad084605f49a7429f933e0d341668295053e05b43e9c34d01c6267c0fc829501621f4c4d784112b1e26024d7c2110416046c3aa83448fa7056c1a6429f842246d43e9829f01c6056c4e847d3816205641d0841113021f4c071955e853f08448da808f03f20e1410585fb01c60a7c1188257137611d42b180c31f290a7e1c2820b041a083c7b18f5f1af209a414f815b24a10a7e14f89c8933f0d3404782cd070a084410585f3041a17ec339899f233e038c4d7815b1396274432b89e5138a08c41bd8f6293a30e14105820d041e361c7c08f6d2abe09a411889b69397083410789cb04ba093c75c82831f9927367538f8105163f0a4e5c20d041e26c41418fc704a640124d8ceaf04a63b924d7c3850416083410787af137608c4ac0499f82da0d322f4c1d32ad1172e108820d074a17a44c0434d859a172c4cf85f30bf60d3433945cb8ade0b342e5834d133f082c106820f28c919de45685768b970b34105820d041e519416686770b9526661fb956a85f70f6417d49978076533a4c9c7792139247e3f6891e93034dcc0584951830256624a6c39d2ac1118606b8460927f03ec6e849358c1e4b4a313c1f5142917462e88626865704fc19547ef8fe61fba1a9c40906a5035621d829d070a0352493c41f22ad0de61bc93648be307bc2f8492599f643022fcc6b10bf1247e1cb931a834b07b40d2491d880e4e4248cc683221d24561cb93b6920311b4a2548fb84be445a436c5cd10d921561cb93d690a3097ca21484d83c6448a3ddc0d729351ee61be928a8f6f1fb43dc46778be617ec339820d04221d84ab3820b041e4d04ad08e2d298a19dc277807b127d19de1c2820b041a2ba489789ba8bd31f3c1b7434d8b960b3424590db069a02c41ec91930922082c10784c5046d172e903864b059a07e414a80b1070a08441068a0b13c2172c440887d108e214c2f489f9247a35d4134823113a6) (ReplayFast.packedGroup 6 0x93629f824c940f14fc8ee4a058a7e50ea0aac53f02a9280e29f8e68940314fc9b349ff8a7e45a23abc53f0ead1b7e29f86de93fb14fc92840f98a7e03e2168c53f05a10aee29f82ba93f314fc8ba490b8a7e242a4fbc53f231127be29f90ba8ebb14fc3ae42958a7e0a523a5c53f0e9527b629f913081e314fc07847df8a7e1f7a0efc53f03bd1b7629f86dd2729260e3da8ef28e4b14fc4c784668a7f260c26484c71b19144628887250a7d1c3e38794fa93bf17dc2f7867093571b444d549839306277c6c04983899e260a4f4cc27111230ba4afc1ef0e42257a4c1c9831b0a14ac6e749d98c2e27624f2ca19072a28424f0d19d06dd277e4c1852b1b092776007914093b30c0c8e049d78a6a1d8a4eac9d5071a0e1c57e49d5956e0e245ec49d18c7a19c24e7c76102ce0e9a4e5cc2d185e168461a49c9860650d24e3c0210a3927162b5856d074d197601d865c932307b44c8497183ea1c844b842a1818e1a9c15049c382ce1d841d449c1803202524decc0b0dde30224c1c4cb099a36322c6c36d06de0e6c17545878b0e16322dac5b523cd0a7e6e0829e9243260c4904727a5ca2a8c1f08aa4826b1c9c09a49bb9e420a0c810470f8bb2340a37fc70f0dfe08624dcc1ed0fda43fa4dbc6d30c221e5433f86f711ca212442e8008935f034c06b8112935b0c3c0a590b89357186c8e241bb83121e1497383d3206206ec6e949a9a5c60dba4d1ce991dd20c04767499b862e3cf24cac28b1f892646099931c92a700544a9498f80ce4d524c6c7090fea264a4c5c2d1036526264a081b2930f07e40d949859f520c0c7c4498181ae00a2494c5bb02fe24a23cfc7e70d2a0fdc3cf497d8fb61ed48b04979807e096c6b293e4906b20d422949758bf617cc339495b802a256a350c6671c7e25240c541d583aa55021e6c3cd031519863bc87ac855b214c35382ac8cbf1fb43db837f0e464e7208cc7d70f921d8a087c10f0231179633085e50cbd18fe31f86a092e30e2ca53928e887710ec94949638876552a4a7c43b2a71206e21d881a929710eca99494988763732398c43b0e61060e21d8182847310ec11c49478876363a4a0c43b248d24e621d92f28e5310ec3944933887648aa498c43b243d248e21d9320922f10ec85f49138876528a41ec43b25d11fa621d93468fa710eca30460588762b92301c43b26bd17fe21d8c328bab10ec94245cb887649ea0bcc43b02f1130621d927c822710ec0894419887613021cfc43b24950b4621d8b54859f10ec8d042958876457211dc43b228508d621d90dc826f10ec09b4029887600a210cc43b0c09015e26184d51fcd00561c2829d0582005400186030be617fc2fd805707020e0c499856f1321026e245867080af000c02b809b0432005405f80b107b20e1414e82c312fa0a5411a89490fee005c0f38429110221f4433885324ea35d44c389850baa436ca33823b0ef215143ef423b8876180c2f985ff0bf6206a10cc0b107b2101c2049587129226544c4897d03ce48242d4956d245e221443d81db898647ea04dc015000602c41ec8385053a25c41ba82c3058225f414a840f082e2524ac381e7131210a444288bb23ca262c3f99330802b015c0018211003a083400a8975013625c40ed89ad233e24c41c689230432245c04882ce8137000c106821112ea240c4c38385053a026c10b8991124608ec16042cf80ea388a11dc003073208ec4bc872102660bbc02b80b107b20e14108820b041a0a5411a894912fa1e240f1817325d61fb448a88550856097c0388881110a1c5c7b08f71114e127436988970a8108ee390813301620f641c2829d0c0617cc2ff85fb080e1024ac38949132a2624160897d03c648243f19407083221544c6898500da3cc202bc057070a08c400180b107b20844106809b097e25d411d897d042e0d9c4c8812d20ea01b442a426b8ff6569204dc6030be617fc2fd8975013624ca11ac0b1052a105210bc211041a0e74ab34057870a08c411a80030422007410585f3041a17ec1078015122625d44b881db233e559c4d689312ae225e410b82190122245c70489a300ea19cc248848b1c5e38e47078e4b04d6027c16882cf1ae6015a10cc295073d085e1c2823112ea26b44bc820d0422559c4c8919f1262240c4c38913046a082c107898f107a194c3f49005204e3b947cd88a504d6027c10b40578432015a1cfc40f0161076e00180b107b20e1414e837103b60e7c16182c112fa04ec4c882950fda172c20789490856561c0f38885131222ec8f2898b0b4619d211dc003041a08441c2823112ea240c4c3809b126204cc05883d906e20e744be899103da215439082592769026e108820d0736467a001c385013612fc11d80030416083410787d3046224dc106820f0ed625023e9c39b07420dc40fe80b107b20e144a389c513721fb4215887d10a648f44de816d22a5026e1c2809b04621f4a04dc003042208348cf84bf0476082c2f985fb041e24e44a38f5f01363dd404789af0ce619c44dd8575138613bc4de90db0ac6030a4a3c0b107b20e1413489b7138e101cac3894b1382253c4dc493980060844106919f047602c41c2893904d20a0c4db89c7080e561c4e449398fa6083c127894705223afa3e9c20b041a083c49b820d041e251c3b5c28505223ab211dc7d3042a000c108820d0ed6)) (q (ReplayFast.packedGroup 6 0x33e2421d0f9108608fa9b6c60f22fd4d9e36b86df068d4d961f783fb07fa2dd29afc6e30681336666c89d2a52f4a5c000535583f2101c5725351a3120daa9a3c41528c6105a99fc0a927354ce638e9302a65b09cc1dd918906dd09368c8942504994c864f6841483b307340ec816ea573105c95c8414a63b07e420a531b815209f2980d20f0052492c4a852f397aa1db460552efa552105a974c6631e720a5420a52e586d223fa971ce43207611cc81c47838c2e186ca588fc48eff0f5c3bf87828e37187436b871a849b18f412652d3809a1302966c11f10794aa616c8414a38b0f5c90f410186320cbc08049ed88461f7c4f691c4a2bb1f3c9544f27a2ba2b922c5c3c50b163c9a95cc31907ad03e607c851ca5531a2c8c4529b8f0a4f0a7d5cfab281e3ed2949c6d31d2d4a3e91c8a04a51714fc235528982d6059c0d9528587ae105293ec54d09ba077a170c2e1098149ee29f8468a4a31cf4122524b8f9e0efc1b75247993212e28d7c7a5235d48e63e783bf06d548ae20882e31b9948961ce86ff0ec5487e20a8017081d3e1e7cf8f8706063ca28f0d1e10931484e1b6836f06320ea26e9c4150b8e147c6e951e18abe521a841c72f073a420a8eec7f5140934068728227001e34028e9c5af23a524161cd8904979f0df45e751d793ee092a8e8c35d0fbd473e10083a706b6077a8e2c77f04314706530837f14e128460f78a10a37b2e2444447838f0608628b4c27d0bea45a28d7c7a90fbd469e0d691a18bc208028cac63f08cd462639a87330431460613e85fd05d945d62809174a2f71a143ef51758a062a5a3fec7fd0bc545a62fe8738a2cf03e429d515d8782077a2a4c5490289455e0e881d701aa548c8a651518ea21d7c3ef5073a0e639542378e52a0e711dc23e9072a00b3bd48028eeaa293100458449858396075c4c2816ea28702c411d90eca2732a8c1a151319c8e11f4823454d80ce1532676c8630aed2dc65b883e919d9345e0fb81b0986f345c61b512fa37a04325acc40116b1448e019860d22fd41f683e91231cb541f6891847720f9367e6cf9052a24711d42408e54a23b41442408e46a22f055c0b081de94cb29941f58a76a22700142585111a1da1f3c841510f8da6460287fce891dd63be4768937b232a560a87ec17d287934062f5824a944334045104d9f9b3e423287bc22f017e077c11a824ca1db1c2c875c7f50f5943762aa9202a18339bc2778a6e9f9f1f3c3e2876296d743047e78b6aa1830fdc1fa8b7e9a030fdc6804a219442100453b50bf9c560ea285dcb7d07ea342a85cd37d07ea0fdc59a509d828a077a844c1f721d1403682a83171e89401623f8de68e0b1c141a447298e520a527f3cdc3074d3f7e23a8fb69f9f10046874fcd82b2077a7e4c0530c664a6a7e3c15b02d2077a7d4c30f1f513e864a081de9f2b3e5475486091d4d3e5630786151e3d3e260be81b29eff07440eb81009ef725242574f75a272308c613837f09c524064808f749eef062c0ef4f6d81ee0512480c9011eda319a480c90109e631da7bad42314953dc63b08121250e15da7b6c4f718d9186630c803b25dd055605580a702a9382e3918e0a9ec70e6c3504e398cfa26fa40cc6df05d11a8690c88190c7219ca00ec01b003a006433186a09ac713c42778d62970313c45c04cad995a38e4278954e9c7332b465c8507196d36ae2c884ae99e738e46798f0b05064062679c28505223b12257c685095d299e5338cf309ee33d2503cdab140d3d862b7809899af08c43f3837b265a10c252eca5d09ee335a131c37b0462098a79ed4ab14d93ce62118e3f0fbd3bce2718c35166e309c617956f172939a66388c7318d2315c4b88c6c9c8b1d5c20b4e399d3e3edc1458f7a9c6b3dfc752828b1f8132b66588cad09ea32ba711cb5f03412de62d785a116f138860c28e0f830200a23eac4230faa1eac20a4ca5a8de13cc2848bf48a9b1534652413f827e0402705c231070643da6eac4c101cd37460e592249b9f109409d81de9b9b4dbc1e84dc583f227f24c2c111023e035217cc2f9130a3caa6e0c47d22a1098e1318fa1226910ee07280e3015a4c0421d809713f206248b74bf797ee37045188bed2a42555a6e0c50709e228e4a908bf497ef2fbc6038a3b09de54845fb4db98736527a6dbc0d50579361e15790308e7b019403081de8d6707448a490c90d66139216bc8952122361c18d902f0da60ccc7a880eb05de010ca6b846d26ee4594114908d20f6181ca5e803d1aca276439e844703c6222c447885d11ba0b5c37b8db7098a20c26c3c06d1b0e45ec8464db7a2ca36ce264907a9b0f39746d98fa704a6361c7f14db3a25239726cfcf5120fe39746cf8817112636cc88e907a9b3f015413084791b3d36ce2959089099a3bda6cfc14b005e02026c7c3c703bd26ce4d9926e9b1b13ac6ea4d87a64a361683d84c91ded360630b91ce9af30c0c9bd4d659162459cac1412b808204aa681c0d9227d32ee05481de993312ac25486850b2d2ece0ef89410255263e8688bb309c60dfc5da453f8a7e263a31fc53f0c7d262e29f898a986714fcace42e78a7e0b9a095c53f025530b629f9548982f14fcaaf4bad8a7e305a5aac53f21d52bc629f92cc95cb14fc6db4aa38a7e43f250cc53f2671285629f9350926714fc49946d78a7e1b5a505c53f1931) (q (ReplayFast.packedGroup 6 0x198c36490db0e9a2d542b181f901ce03244094823895e451483a80e90cce198c36586c9057e208c105916521e6439c00780110026011c90787550e9a1d845aa89ed06da2a8c1a192e92682204a411c4af228a41d419480e90cc619b415f957508ee11f467982370fb614cc3a687612afa46a450491eb2a1e4d042b1895b125a0df44ab45638cce198c36586c913da30cc9748b69034112be074876101d212bc9c7866d0cc6030ca3388230652199c99486cb0d920afc5048563199512be07490db0ec21254074866d104633b4194866726520afc07180e50cc61b2c3648a090962332c0ad8d9703be18145aa80ab095d33b60018960999744dc5748a050d0a4e6a411c0e9104619b433185550185208e19480e90cce4ca467984950edf11bc11b4329857e1b2436580e90652451410786670cc61d345aa89ed0d0e09e2194d031092a12c2074c6cb057e33b4074916521e64ddc31090e705de41d48fe800f002200ac023920f10461dbc1a583291bb20c6c19a83cf270a0dbc93b87cf0ce61eb42368b6921fe36cc4e7c28b139d0ca6873804726ee47f483a90f322ca0db41b387cf06520c8416c87ad270a332c5bacd8516d333c45b48b5d07d62dd2665cccb098e38be7758e0b85123b0a665c28b0526273e264900890474ddc83a820b028e45549b98dd906360cd48bc8823139e332c70582871e0a3a3c76b89d91e41382e79d8ffb202a27648104ccb85260a2475e8ecd1d86276474249cf904642444bcc4c7099e3baa4bace310516379a411d073104611dc23e909b05263bea411c82308de38cc735828b1bd1208e73882931bd51dbe074916511fe0e9c56e461ba0be3b741458ffe88a738bc728828b1bc903a667686cb0d920afc06e8ccb20ea45148fe957501d2114c8aa81fd01ce032c907917919e611dc30d82370922187c29986e112ea19cc3508f63231228043b78e23270a4a248d784108edf1d5c9258cb50341186eaba847700aa051c1a5803300fa203c86f84c70992511c7548ebb042a08fa229c0e91996451436586c9057e114c33286690916124486d861b0ede0834907835d00321f7c409c949095e12c23b7c61b07520bbc6768ccb2aea114c248823701ba511a30dcced199655d4229848b19e6015424882370cd2199423680e90696451436586c9057e0374504876f041a4e6c25884c9098e1a1475487df04b6186c10f836305e63b5a3b7d575006601548f5807f098e203c86f823f09923aea229c0e919da332caba91fd20ea0afc22982d30c761f6c11b847d10261cdc431890324261dbc1d448138aee3cc4231445392ea1b840748ced199655d48fe907519e611dc229861f0a6619cc8d1918924ee0db490983a903424e147fc44538dc208dc22981ff2aaa039a229c5772b0a2c82074cced199655d415f80dd22ee3fc48aa81fd01ce032c8bc8cf301d2124411b84c708a60e9417784c924f9114eaba8477028e01542638a0921a225e49e440e9aaea45540fe80e7019645e4679847700aa051c8bb80dd0dc225d43d78a09074a273c17790bd00fa203c40280e90c3e19cc31584530ad203242558eb729c1042e3f68e0a81d355d423b805501ba42f403e88171126204c4118237009a1304074810b24de1324741546181921304254851b027d511e26484c724fb3aa4ac98ebaa3d72824aba825b04aa0d34716476f85b2068418e876e999733b415f80e3242e49f40478975092a05b46cb91eb1f8e467c07d8ccb0b9547ae93e808f19da12540b68a09046e1ebc2378cf30c76155c0614d979b12365c8f58da09b2f0a2c1488d96a4fb039467686cb0d923fc421284970dc24ea424a823709622c8425593452532436c93e87dea737109410c91890dbe51127f8c8ff074e2822676d46119da07f407391bf0ada1b82676d46127360afc8188ced092212c275bceb71ce63fc4128937d9d5212dc7dd4ff19d7612dc7f84eb7896a133c75b8ea104a237b258fcb1f160539ce6fa84b71ce533b6370827904f6508400c80e725ba07fc676937d0aed4e6ea23946128de45143348665041e1b2c36482bf03fa4e6c07389ed237e17f42b09374a8df0afc47f903128c70e9c82b52b5a26a4ad4acb505782a6415aa29d4531d320a4c7c85461892e511aa2ec28d1dcd514e14782911db5512e148905ea88f0afc81886e104f6004425894438c3e1132a1ecfc7275150ee29581b2a3770b641ce871123754b865db8bd917da2f9c5d783ef25c150d60548028939b098412d89cca8473a9c1458f80a83353fca804ced875233b2a07c73702860db418d8902a123424483d8f5113b240ba9ffc55727fb118c2328dad8bd636b2803d3fd05260a1c80353fda0a60a2c7fe53f5808e048c87253ed844e43949f2c5ed002212aa94ec4a7253a12a29ebd05327873b6c26a90469c47103c7114ab195622ad41c58ac091df091c4778244a77f118c23288ef8bd623ba9dbc98f09c60e549fe4a09aa624edc1458a08a76f3a641428ebea73b538c7fb828f052653fc6ee539b84f217d434387df04f22b942fe813d0e714e56704829f13ee091a9c8c321065a0daa9bec1430e6e0b641b753758c721ce29b9c1fd259a46a25b4c3dd07ee2da267cc727155933c61fa840107d233c23b7d38516bd09de13c82770bea1dba673ccf91a1e0fac673536f8fee1eb267cc3f707ba) (ReplayFast.packedGroup 6 0x37ca024ccb520ea25d48b280e9057e436c3e387cd0fee1fec21d86bd01ba511c832883d1e2633ccaba89cd00920dac73f8ea923f200b47d3917f0c0e182c7e28325266d39fe9f0936c809345940749575139a47f483a87fb0f9a3fc494287af131e46ac88b80b102220124260483d81ba459483291fd20ea40c441e836b263a39fc7db8f0b051a41fa73fd37d210a096c12e8e7ea10b4f848428f1f1bea3e548bf5085851a12dc8425065a93e419241ec20f0f5e23fc0fe91ab222e494402480a501963fdc41e549f9f3a3944837949b8c1e4f8493e5447996a25d48b280e9057e436c3e387cd0fee1fec21d86bd01ba511c6799575141227347c08f9528de3a9c8bf853321793e06148828b005a3e04a48c60922fd4a160748a092aea27348fe90750ff61fdc3e28ff10f5e263c8d5949f06464a12a37c285006245fc7645447a3fa41d48b2820f2062054ca23931d06d61ebc47f81fd2356039c9288049014a032c704883d907a263aa23c4cf1dde4f2e25a8ea09ddf0a3c25a8eeea63b0eec98e8ae4982b068460a91f9850e0a347c14ff984a654a265ac97501c60afc3e68ff9196a25d402280e922ca0afc86d87c70f9a1fec21d84930fee1f14a1e81a119ce47e45b54ff989263fe2707c20f010e05640ef8ae50152383a65ac0e901c625d48b282bf21b61f1c3e287cd0fee1fec21d93cb09263fe450481a1249632d4a0e8ce6a79725d4022916501d20afc86d87c70f9a1fec21d94471412492ca1c849301c603943fd87c72796373c194544781c6124c3e68ff89f470a441498fa2a87b038c07287cd279627e40ef8159012d4f9624980e31ff14f2e3fd87f70f8e33b49788ff106534c2c19452f1810e05e4840ce210829402e022805b02b2124c04b5001a0ae492c0228493220e26ce90a85eb089925d607482bf21b61f1c3e287cd0fee1fec21d86bd136625d471793cb1b3f12648fe90751b3e0894258903125e24e141ea8b5f1b09367e24c8d9f0f5e54da6cfc36b06da27749c882d9064e339c6cf4e2f8876039471793290bd612c48188e551e9b010c894820b2a6e08949e3831b07a23614762cb6919ce022411c4e55a42a010c894820b06e2492ca22893105b20c84193801904722dd2717c9b3279525d607482bf21b61f1c3e287cd0fee1fec21d86bd1c5e41d424c84b1206250f44ba90171caa3d347628edf05124bc47764f4d85160a4c80092f1201539561b887af06da0dac4ee86db05b20c841938ce71caa42047a691a90e7e052c5884975a3fa12c4818849920ea0374267897515ba0894978938507aa2d7c9d0497586e21ebc1b6836b13ba0b641908ce712ea3bd4775826122454bc698c93e525e1277611390e50bd62772a1ec0e9057e436c3fd87c70f9a10ec35e92a593664e2a717c6bd01d20afc86d87cd0fee1fec3e3843b13660394717938b265217ac887c4b120624044762828927923bb49e38edea0230a2c26390109da34a9494f4e2f81d2039435e82bf21b61f343fb87fb0f8e1f1421d89b3096240c4267938b265644a499485eb1ae24f2476793e3044a0c6c1e88e2f19e310d467882070cfe0a2477c8e89221e3b42678cecd1d7a3a14760803d19e235929f1cebf05123b6a767c435278e0c8419c8ebf1dd23b747678e87040e19fc88753c9a42a010c894820b06e2492ca22910706420c9c16c808904722da49d0c4c71dd510be91e9147085d492e3d7808f11fd26ce06e8213249626cc706929b99e64a2681884b09c1b53c49f582131ae212c4818927d1c1926ce92580e501c626cc7efcf0b0992426a4d9d3eb29e2084c6b88631096240c411b92891fbe26cc32d4fdf84ba094c7738fdf1d754a261099031099208da93ec25f22fd492e109915d896240c4896c4c7046d3f7e90a805d048a0d6c2fa81df015612aa21dd12d087611c48b28fdf1f8511c621d90f701c611b49d093e304164ca402185eb0bda4854258903108e20a1c8ae8c36887710ec7308e1ba2ca386c7da84811c29386e23a84771c3510ee071843b22ca3ffe7ff8cf308ea508a8bcc5ed089910ee2368fab008612c4105843b2026405c23d901105163bea80bcf090516405a809c47508de404c1458f02a2bb4f1c8838adb11fe3f1c0ad86052aa53d8e7b1827aa25b084c8968cf308ea3c4c14282911c6544b689680e320623ffc258512da12243de87b90ab090239c287bc47508ee39fa848c291212237cc23a8deaa123120423b8f08a013084c07190091ffe3c4c23a8cf2a013084c14282911c663ffe2368ff99ec609ec2f692949ec702a4a1e4e3399e611d47644db3a9aa0ea24d6c02f1359007633187fb22ee483c87b801d1409365e1d3915d2425332e1cc839316e524b61cc83931a19208e20b84150ac70c6494d44af8f461052194d3a9046a484a074c2bf0d921b2c074866d0cc6199c2579075228a208c676832921e6439c00780110026011c90785630eaa1d343b08b5513da0db47bd8aa326824ba41a145638652118e8b284b08653332c231892d01d219b44118ced095e47f48a290750652199c15f912d0e9a1d842b18a092352280c574920f2af9332e074866d104633b4257914506524d048aa85630e5e1d3c5748a0888c703a4336882319da12bc8fe914520ea0ca433192db08c6280c3968562925b03a4336882319da12bc8a283290cce)))) (q (q (ReplayFast.packedGroup 6 0x25140ac88ce928b459450482570e7e16ec59949138c1e0a0c7fc901d21f214dc4699021108218642978f3a908712dc7dd82832035196607482bf00921b343ee93e508a9081e1038f1e88774594071843b20123eda21dd165087611d47894455828a3f7c0a280e9057e012436680e50d5a1f443eb8455265644a400b92890cb23d341b887631ca9196623a93f088ab051407486bd20b225a478982370c6211d422a873b0cb2234444884c91d524fac937445592d203a40a28f1320b20afc02486cd0fba1f443eb90db0d7a38bc23a8b5b01c603943eb801708aa0ea41d280870116023c0ac8dcf19da0dbc4a08913030a388a22ac475046e2824925834b09923aa475d825d108510ee2368f62828b03a415f80490d9a038c07287dd0fae051421d9165008a33cca358455175e472222ac0e901c6012436687dd01ca051421d916519e60afca3586ab12b6011435687d708aa383c467c493275111562678e9f1dbe0a3c9258eed2826511221dc14501d20afc02486cd01ca1ab435587dd0fa21f5c86d843b04164cac8948043002e115408c8225278e0c6c76883d1202e233c76290111dd9233e61b847b0526382a22ac0e508aa443a21dc145057e4a6a0a2c1450ace10ea238ca09220e492a22ac95b042611c20a2c97501d20afc02486cd16b6038c07286ab0fba1f443eb90db0d7a10ec39d894522ca47244ad8cf113f63adc30486310cb2232c467880511ba05144cb84111b9a32d420b93f3077a3a4c4fe89f908aa05641ab93d0932f18c44fd843506620cbc18c8997050a0cf49498eaa828b1f5c8e487dd0fa20a441458f5f08aa14f471c84111b9a105c9f983bd13fa27e40ac8357028938e68e4873b05de0cc418c8f851ad23dca678c045057e038c07287dd28d62ebe707856b2751251621d897501d20afc02486cd01ca1aac3e8894512d244b4105932b2252010c08c8225278e0c6c6784969857e4a224a2c0e30fba11b47b19012887725d421a80e9057e01243668b5b0d5a1aac3ee87d10fae436c21d8baf22ca38e44fd8e7f12d20cbc177833106323adc31884cf132e0a147558e970da60cf447289450a5638d24cbce951d5a3a147668253192e48ec4cb4eb7a8460a141488ec89cff01148b28a092496000ca2291070892086416e922a9c73038c07287dd0fae40c4a3590010152402c0ef4baf81d20afc86d80490d9a1f5c3e887dd12ea10ec07286ad0d562ebc105932b2252010c71c8225278e0c6c7688cf187a23b146b88e7f051633c47754e7f899e3b0271cc7dd0fae10ec07292891c72133c9e44e39a2524cac30d8e3905160a247728ecf1db538e62648ebe975f1af407482bf21b6012436687dd0fae10ec952497581d20afc02486cd0fba1aac00b912912b61ab44ba8baf1c67124c6f1cced12c653da65ac2850c2a0a447648ead0c62196412988cb25c2437c047823f06960e8a5d7d12922b925d63ee80172252256c5ad87d712d245740229001206228249258493220d25a68948b5b01c603943ee87d707520e94045808f02b2373c7078ced06de27ec0bc83bd243d256e071846d12b60a141488f631c65256e7ff8faa92af56142bb483d8066372231ac1cf06b618d241dc2592245000e4ad800312d250e41bf89568f9700c493e4601846a04dc1d3442f80623722027cbe7175e2f645f6842f17e501263fd87f70f9a1f143e390db01d20afc35e80dd087625d48b28cb520ea47f4024804f0f963c4c679957529363aa48fc802d096e3e9c7dd92b903f2280c073883722fe3fdc3009140906f181c3058fc506624cdc9b847cba3fa41d43e680dd106e42ac7db8f0b1ce2097c30793e1051a372483f8fef263a18d481d834b0f960ea499782ef215a20ec10f4837a0624df406e88371e3e526c6fa4837a06247f43e680dd106e18d43e583a905de39cc4288206906f3fdc7398e7f040f12dc858404f809232d48fe897522ca03a415f90db0f8e1f143e687f70ff610ec35e80dd009e33ccaba89fb086a08542678f951d2a3a9c103867f0c6220f41a58de32a4a0d541eb8e9708220bbc19783311d063aac9bd86d3106d378e318917f252e42f40a3832f075120f6aba91fd0ff61f3407482bf0d7a03747f88635028e519494b46018bea551210ac2850c2a0a44764825f28dd013e8fe90750f8e1f3421d80dd2062085441e8e9f1f6a38547d98fa30c1200b421b867d01424c747c582091b923da431a834b0f960ea499782ef065e4d547dc8f2f082a1b4c9bd80eb07562184300800d0c56013c8a04dc984b23f2241ec7cd01ba185414782911dda37ac784931d0062097c76a8fc91d6a18d41a587cb07524cbc1778f0d224220ee0038dc88c6b0e9c0fe9250842b40c43e387c50f9a10ec31a8215099e4f2a10ad03123fa41d43e687c7052220ec10a8eef263a0dbc41e87cb83fa373c3e580a525a120f698e861520620ea4997832f26aa10541d5883d04be247625a8f10907b10d46f98ded1bee376c6f186311c7120ee148903123fa41d441d81fd1b9e029406592d106de4c74777483b81ba0ea4177883b00aa448241dd031096a37b231ad03123fa41d406e83a7074a051c0fe82ef15ca494448e883b1d6e03742678f951d2637747538635252d20ee1478291107a506430a883b297120f601890bd261e379a41dc83f1076205440494b721f2) (ReplayFast.packedGroup 6 0x10be02f8279891a535a10fc659040f054c07487cb057e01243ed80dd040e0e9c1d482ef085e09e4789843b20ea3fdcaba92130902068449091f900a63e5410f8ea88877017c233427981d2081c1d482ef074e054c3e582bf00921f6c21d9075242609e221dc207074e109421d8048885f03a410383a905de0e9c0a987cb057e01243ed814329aa305413cc0e9057e01243ed87cb0502109406e842f249e09e407281f904ee242c2368b691f4e42347f18e5d0c1e530a103c0e90f960afc02487db040e218c1b6907500ce119ea3c86cd0ffe11562468576840f0afc7f888ff2062415a0a9c0e90f9601240a982070cba203c36787fb22561b3435586ad0c4a1d8c22a856b27f9115611287d10e7647f48a2907522ca157c2a18467001e280c872931905de005c1ea8b69299611547758ef11df252fc74446258416189437f8226901f081c0a9804922aa203c2b693fc901f07f4103907502a601248fe91450a7e039c064880f044a45548b2865d01d2158423393570bd61b343fb822723fa0cb418d9385079e2da44e793a0901f082c8d49373260d1b3e103907502a603a43e582bf00921f6c3dc86ce8f971f1c96a47b986da0dbc18d83a88d9f19740a99165074e23fc263861a8bf347f48a285f901cd19760a98659a2ca25a2303c2310f7111c6724847b1c9d081e0a980492652010c2f594ec82a7012410387d70f921f443ee86ad0d5e11c40a989fb0c0e12148964607a3fa41d40248a0b0e4a07f42aa860682a7081c3578049057e51ac00c9357290e157c23882bf040e1aaca1080e703fa0124a2c903120ea1f5c3ed8281074e23fc0a94471840e0124232c48d1785081e07482bf00921f6c35e80dd0d9a1f1c3e687fb040e119483a91fd08e25494a6489fb1d6e1824303814722aa07f494b853f0c5651a43924607857e01243ed92131fe111c6232820701d21b343ff87fb0fee1f343e382bf009240c4a338471090a4a222fcc53f237e17d4235447184ce41d43ed821504ee013c0fe8281263d119610380e90d9a1fec3e382bf00921f6c23289fb0bf2122402284708bf311948964529882a105c16c83d688e350f42384465809203a436687cd087712340a2442f85022b92103c0e90d9a081c21794c909023ada217d07508da03a436687fb0f9a1f1c15f80490fb640c4a338277042a07f414088ff28c50a061b6955b06dd08568fe80e70e4a17d48df420788da1fec3fb87cd0f8e012407480e300be05144fd8207008a025c0b68fc71412000c97841458092017c07180e5057e40c4a33938108ca17d40a242079d6e11ec11b414584f602a487493a881df14ac943404981d2012436686ad0d561f5c86d82bf0d7a03740a29075042a43dc07791652512081c8558f0b1ce2426c80c802d0c1a0a1c6e4907f1fde33ac9c889dc840f43dc8b2928904161f443eb80dd040e33ac4ee8017244a367a103d165040e0a0475d8f05107637d2140d165050210bc306860b202a429c143933520f510be01691651b9213247f54281a2ca08fe2648e6a840f45946b840ef81d2051410a90f700921b3415f86bd01ba03bc8558f0b1ce23edc679802d0c1e51ac6e4801929de3fba077c0e9028a085487b91fd20ea012436687dd0fa20afc35e80dd01de33aca778019140651acaba8f1329363aa401691f90342487c1eb835505b20b8c83284170bf22734303917e81df10d487b8ff7047e081c140957500aa526c7548f6f1f0600b4a468dc9101e182c86f953b1f8a3314294834b1f7a03bc0768f8d219e3cca140d0f7040e40c4739949b26f9081e7899031040d08fe87b8e0d1f8638748918fae842b051407480490d9a1aac86d82bf0d7a037411f828122ca0854679946b003253bc32c860908763a7c75a842f1bd510ee30482911c2a10ec7b446599e120a447da42158d7a03a415f90db00921b3435581450502459411f91fd20ea1f743e880dd042a33aca77800f00321cf4501946b03fa55d44fd8eb7243e0f5c1aa82d9262a282485e89cd2921085621a86bd01d20afc86d80490d9a1aac0a2828122ca08fc8fe87d101ba196481895751d6e549410a86090c62524464b8f81252e3a4c85e88cb1d2a051c98990df067a09a466286cf06963fc42b58bd315d20f5c8698a088cb3133c7ca891d096a3a843e58dec850308fc24c828109621a54aa2916b01ce00440ff90e5002e14de69784e91a851156149832d139d10ee0168dc885034a6c11f91fd20ea1f743e880dd251255d44fd8eb71ef2448ca9289cd19d653bc50483551406471211fce612122386a0a2c2bf028a11548b2823f1e1633cc81884b7215108fe07482bf00921b343ee86ab028a115421d916516b61ab43eb90db0cb23c4c318823f0e7647244218ea91d763b2c1408ef70a6e0bbc197865d1d1d210e3eb91c9008a459407287dd23f2210c0d08537002e0e8424993a9012e4d6c4fc817f104514de3eb91c901c603943e88537074638cc208922b1b9a0d5c9d645378fae472402280e301ca1f74047815919da378c97881de847f03a40a2845522ca196478982bf00921b343ee86ab08762d6c35e85371f2a3aa475d825321f2232c86f823f06963fc4925816d1dcd14de074814508aa459432c8f13057e012436687dd0d5610ec5ad80e521b61af442180b7099a45ac253891112263dbc7e085371f8a)) (q (ReplayFast.packedGroup 6 0x5e47e6495f8c7e49ea080c0e7009a04022f2c5a30973315c8c78c6c827f17941d383a906320cb419784b912be07fc943800312a614ac28f813e932f31cc62b8b3f2ada31aa09fd1fd01ce013409f84c092bf0ab42f283a707520afc00185770e6e53543ed8951a1b6506a48cc0ef283519de2fc918f15a601ec5d245f9959601ec5cd45e5855a1d843fd8599800644ac2f245858f960ca225cc2ad0006254c25c8495008a1f2c2c28329074d161625c82ad0fba17e225cc2ad2752038c07282bf0cee105c20a8319084616641d385850286240c79392170fb62d6c41190db0d9a12a43ff8dd3097116169d48577250e1ffc2d984b109524a64256912b140217b42c245998cee105420b82ad0006254c1ce86b30aaa1fec20a84230c6e4ea407180e511a606244cb859921b612a425c46b38ff61b243a78f388cef038c07282ad057e24641d483a70632109433b81431206077c3ed86b30961246615687fb0ec216642fcd0db000617962b3941a8b332f0c36642ad8ada15ac2fc85e512a2179424290db092215ac1d383a9063217e41b88415264e1f2c15f800323fa41d41eb921304ce40c411782ad03fe1ffc48c86cc855b2aa46e98599162210a48de887d183a0ab463b495187520cbc307c1f923fa50ea2fcc4930bcb000c4a982bf0bca105c20881f9084605f42b583a9074a023c09d8dcf269e280c064810f0ac217e424c8dd9009a4a2498045f98006254c24589130bf24c9c2f58951044e4b4a2f2c32f065a0c642f2856b0c1e19a4332848b0ada0e9c21290db0d961b240018953009a47f483a895f28fe280c1ae932092bf1b240018953057e483c9449075074e484c3e791fd1b2e4ae40fc946101cd183e2f2856b057e1f2c24c856d0fb60e9c83a92128bcb125c2f2460398be316c631895f159517960478089011a15ac24683a7084a038c072806d0006254c15f8603242a0d6c2fa81df1e4e183c4c785e50051180e86d832d066218a43e583190006254c909812d039e12c457e92870ffe1b343018583203d2bf600184b121b60cb4198862906320cbc4a98afd059e1f4c89d901e95fb436c1b88003057e1b343e28afd0b3a261c94492b895fb2bf4588cc5f09d2316257ed18f13a62b4a496c92d15fa0e545884d3da0f23d3c84789d9205933c63058dc899db394c12c8fdc99c73f5412c8e4899ab058c7ec42e1a3fa451407382e124a12de64fc80968b47562c5bc8b7f0b4634f265ad14100323dea64bc1ff01cd2f4e7e9825320a12ebe04b8e211f8d2dd61e581de96af4d945a983f716ad2cb62cf85ad16592d461f48b52960f07f42b08912906f16ac41b4aeda3fa445a572c3cb13bb03ec17649cf87ba0fd45a849b1884a08d401481df01f60dba4cbc5670b8d263e0c194ba92eb41d48d4496997ca0e0466a495b9c9a41a412f8f9888e3248423847e58fca46924a2d1fd130d11c6576847119c5248609889d2923b2af45ef837d17911c0e6ad84cd098a1c0a489d1fd228a454c94543c5878a10540bf916291a727e484e48d1846235d2467c417082a0b64482410182021302421cc010b4e2cba171c7370286057ca1c82191dc20b8c208483da28247f439e483b884a05048fe836714064bba41bc5b1165d203e01e8e828cbb55c432e8387071e2c1a32ec65d09c51f7602294fc8f3b3f547c9825320b91b3e12b825d1ecd19761cc839515c1196e26284c91dc519664d88e988c1f25040c084148bcb02bc4a08185082911c609989d288cf04cc42a42a184620a82232c6b116b5114e9788dce887743449db427984ee09e412c8fdd1e6e3f449c18fe484f341e4847902d27063d3a13bce5f1ca637fc9c18e3a843f02c44b187ac842b1c242be42079e6e27647e841a1a2ca396c7128e5f1ca6095c7238225063637fc4ec8e3a82a714b43d641458f9a1f7436640e99fe60e9a027cfd3107a411a024c471090211f482e40319ffa3e4414290528007012407480030ff61b3423280e900061fec36686ad0d5644ac39d81530f960afc02487db0d7a0374027803122ca18943b1814523c24d5a0a2d16523fa41d43ee800f1406439498c831b002e0f3c5ba40319fee3c4caba84810bca234440a803100a6019e3ce8f6e8063523403f80311d51013ea358019290e157c9ab400380ce000c02791550ada4ffc024404f8006019c02493290086023c2f594d88007019c0a281fd028e054c07487cb057e01243ed86bd01ba3c4c1039075228a47f47fb957522aa039c29f84810002032440b88d30006013c23594790c561b3432d87c50fee183c7ca883723f20682027c0e9057e01240a98067028a1f6c1038ff722aa07f407391fd228a14fc7899575090203740a38001102e234c3e590750192000c2b08f130d7a4d5ca3686cd0c561f143fb87ff0cb6013c3078f95106e0a1c0d0400383fa486450491a900064b344c7420781d2054c03381451e261f2c15f80490fb6038c02f808f17861b343e687f702da3f1c0458a0900064bc44a081a11242095c85c414583fa012415f903128ce05148a282150ac217e20a2c2bf2062519c024808f028a108c13b406781d21f2c15f80490fb6081c10f83a707520c6c033836e843f087c103815301d21f2c15f80490fb61af406e843b11fe0db4033d07500ce09e221dd16520be3f6c773906f08f6183401c8dc908a6) (q (ReplayFast.packedGroup 6 0x25aa467c7fb266a0ce608c86cc83b71f2c8e440ff8202000c07f81db0c960ce44dc8aaf119e12545d748cf80060ce408080ff03b6192c4dc8aaf03fa2ea45cd8953065636241bf88cf172d36263f6842b110223cc3a387b70e3a4e7c5cb4d6b8ada2aba4dcc00317522e6c3f682bf17260e5c215888110fa23cc429882d17424fe45cb8863128308bc3ed8d7521b62e7a195c00317522e6c3258953057e01b407280e3242e125c5ce89b9155e2b741bf8b970656250425849b9872e4bac4dc860f9742218c5cb433983b603fc307833905a6436c48c4c6ba0ea0db25d7c53312e9246600189189283373c05585ca8dff53ac631837b188919062118bae8673183c0ed80ff0202000c4a982bf128207f437f83390c82233e2129425023e04442608aec8c8345dc56e86411c5a370441dc4c71c4e093c70946ff928203fc0ed860f0116021c07186e10006254c258898f1b123f1a307c1db092203fc08080030ada23b20eec0bf1ad609446cc41db81fe000c0ed8ba90dfe077449d8101057e20ec2c2860f155e07f409d8db48c1f03fc37f800303b62ea45ce8b9b25d6183c2a88ba090772e745cd8c6b1cc201243ed839710c620ec5578469027636e432188ce98d72e6c3f68b9d12a601b407280e308a62abc1cb922315b604b456bc7db2ab9265e2bb87371929076e37f81dd1276109407f8101057e000c0ed91650b0a38243ed932721b627dca0d45858006254c07280e3008a114c2c241db8dfe077449d80ff0202000c56b8d970c0e2de40248c5718e21fb4215888510f6000c62b8acd03da4a1c2ce8c73115a2cfc2d98c6b132e076c9174d97927604ec6dc87cb119d2de6303804918e631b42d584b895af077449d80ff0202000c4a980e501c6114c476495196b61b32229c08b08a51bfe4a881010dfe2b5c0ee49f7857e07fc3ff89f710792b5e8b285310a5614cc1a291fd05b2261c90f88d908291bfe4a881dd0202000c15f84990fb62b5c70486fe95af0c843e5836892a3124c2b280030c1e023c4a0c0ff11df040400188ed95ba181e3038c6307262b5a303c39507322b2a2decc1f1aea31ea0eec10103ba16f48b282bf0006181c4778e0901de183a303c10103ba16f48b282bf0006181c0fe85730df2183a303c1dd090a436c00186070dff1594307460781fe23fc08081dd0b7a459415f8e09048a091c00c85f50956415a2ded16501ca038c298804509264a5429985ef028a0d1449f8fc716f1077607f81010006254c0ee85bd0c0e07f44ba811f02223752303c2bf000623fc0248c57173a306c6388c3b0c0e2b3237cce09053e47f492845bd8ada16f219cc33912e9183e5d294dd0b5616b45d5840d164507762de81dd028a056c045808701c60394001895303be2ebc9788179243e23622dec0ff02020c8a2dac7f7225515f64a0908083bb03fc08081dc888b3ba426b906c864723fc56e41dd88da492c56e40ff8202000c4a982bf0ff616f436486670cc603fc2128a050e5e4e6ca2292e90d0a0c8c25884950c1d03fe4a8870b0b7a000c4a989390afa1e24331866d0d92192c39d82ef057e2d5429581cd03ba02e42228575228a01b407f4445a28a1e243fd873b057e000c03693a901fe16d42ad80c31b2d03fe07f86ff1afa111437c88ed10824b049c58da092a316f4331866d0d921fec001895312a24a1c0ff85750ab61d3479c8415246614ac6cf80e726820324aa64d9fa50e14ac06193a91b2f436caa649518aaa25426c4cd89099203fa4a8c5bd0ff61b2400189530e9a3ce420a85bd0cda07e400186631b2e244c4a84d978006030c4a847d597362abc1be8b968dff315c5ce8c1b18da098c61d468b857e03940719551275218dc86d945711a63c9c0c484a90d1516f6080800312a605663fd813f8d9a1aac35686ff023104062de85571b2e16f40b3816d027e04043fb83710006056420783a508461dec6cf87d50c96376450089ff267a1c741ac915514162bf46fe8c2709c6525459b4afd98ae31c4a4a8b3e8fab000c4a985690fee1b3489594770faa25b6a388afc8fab16742958e61097105666cb85bd02da040400b839b1b3e25b48cb937502b2373494341599b2e16f41cd8d9f12da465c9ba86e102020cc400b816d027e1fdc4c98dcd0faa056232fcc5f183a2e946208c890462197a2edc5db1ba613bc62c8c7b293a30f26e9cc5718e2527461d41598006506c0ac94669b9b45148d74d9f8ada16f26cbc56f0b7b04043fb93bd0006254c2de83a3027e103c3bd87ab07522814359912b132614ac80f84b08b7b040400b87f70006254c6cb83a70d9a109418c93bd027e0afc2de8737120627fc8d787db12464a1c4a845bd8fee1b342de85770b7e3dc22dec7f70d9a192c1d3842506e2000c4a989230aca2aa42de4d978202005c3fb87610d992bf690e82ce82b307f42569155015605649a7496d927604022dec7ab0fbe167438e82ad8c064ed48c78c88827f04040018953081a04fc1d483a5084a2bf40b3808503f247fc07385bd019212a44b6413f82021d643b093270b8a15f2080c13f0ad20ab409f81010006254c20a84231b2e000c8aa941a9b2f07f4071808b25e23f32588c88912b9040609f816702ba05b40fe8101082205f44fe9341019206cc29585bb2a990406001895323fe0cb40d4852b0a3e040257ec1fd01c6) (ReplayFast.packedGroup 6 0x21647b840e987520e9c00189530c4241d48c480e8840f16641d482ef074e02bc0ed837101fe000c22994e322ca0894a07831b066a532c634827918ae2b3439081330fda10ac48a89d3110233b4327825910ce3f9479b8fd10da62f32057c599040e20f4057856d0006254c15f90db0cd2199411780bf22ee0d744ff8cb5241e003c87380ff07521244156852f09650ab67ec852d096502be10381db0b3202bc83a91fd0ada456407f90e7270a00ac879833506360bbc8b2864b08da0dc400183a701d20d2ca07871d21fe159455484cd055902be2b6883d03b616641d39475040e124407f860f0cca19a405748ed8fda10aa057c3a701fe000c4a990751b860864057852f11d902be8fe83a9074e03fc02680af068e14b4476cb2112f241ea057c00312a60d6416d89ff098200a43428687015d20f624582068223047c0888028840f076c2cc80ff040e12648b294e30ada1be624c9165074e0ea4378c5330a623f62103c2bf01fe076c23685990fb61214a7182d7028e068411385eb160d0686a71822506360cd469e81a119da09641038fe485af0afc3ed907507521f2c07441db8b3203fc15f81db242e125424b86e105ae436c953816d074e0ea431a9287096216cc25346358dc2465c2bb92c312ae1cdc0a192f913fe0a043c342d783b6166424b86e1232e0afc90b80e301ca4e3c31d952d28ce4a9c0b693af0a8a077c1d393a90c6e27fc14085910f0e02140c541db8b3203fc15f800303b6436c0b683a707520b5c37886350636545c3e593a48de30dc41179325186e19666388c571836319c3f68d75228e10aa31ac16d05ae16641d482ef03b6436c07f8003123230dc32c42d782da03fc04484930c6a25e416b463589260234044846d0b3205b41d482ef074e10940ed80e301ca03fc0018953057e196431a81df03060afc90a85f50926436c345c4a7096119664ac922709923a6a0edc59901fe0afc00187db091a2f0c0ed86238ffe1b320edc16d07521f741d3805f091a545c9b483710aee240c2a1831f0a76076c2ce84b88c1f02fc6b682511b3506060c085ca8b331d8416642a198ae306c61d8c6d0542319a229c0ff057e000c11787db21b641f46338acd18ae2ebc60d4279a9c609e48b294ca86f3309c61a9407166d09e617794e322ca089418d8278859b1fec2b5859883b7256423d814d89923bd2083c6cd0d561ab44a74101839e3db45d6834681ff040400180ff03b62e6c5ca8107029a2ea43f6838b0856220443e88f310a60a7c166864b27261d1c5cb871d24310b3608081db020e000c0a68ba9173603fc5ca838b0fda10ac43e8853053e0b345cb82e18f964862166c00317360e2c3f6842b110223cc39193ab175615a45d294dd000613a42d68b9f010a2c8a0a6c56f020f000c07f81db172a2e6c08086bd01ba2abc0f683890852220443e8853053e05345d487ed06f2041c307414d83b6000c07f814d17290a7e00182bf12822e4a083c7ed071207b4214888111e6229c975899124c21504416941f020e1bc48bf414d80062e6c557838903da10a4440882b053e0534099855517410a7e00181051646159c5d294dd09d216ac5cf80851755076e17081fd020203fc14f90f3059a077415f81db284a14cc57680cb241e38b456e938b098e133c12d8de883b7040407f829f21e60b340ed8003057e45dc7ba8e2d099e2682170c00303b60a7c08088ed05a6436c2488918859b0a7c0ed80ff0202000c15f80e501c6125490b82cd011e465c1708dcf27be467a170cf7515b90b3614f81db092a23ba14fc0ff02020b8416684531c120a7c0fe800312a60afc37c883d027650942f585f50bee1ab439a810f26a23914984445383fa439483a9234859b0b8408082cd01c607f40018953057e04ec229858599662362166c2e1011e03fc89481db02020afc0018f75252219642c287f709921e74166862322561b349cc941a8b0b000c0458087011e038c4a9864108210b8600181db0c0e040417082e9a2ca2b72170c5850006076c3038101057e38243ed90db05c21fdc36694ef003245ac82b42e1857e040407f858505d2382414f81db082e104499389f7057e38243ed87cb03f2000c303895320ea0dac1708add0896265a174ce09048a091c37c8019003617d42fb81c703f209ec1748d93082d161607f91290006076c3038101057e16143fb86cd16b61a2a2c2c10101fe000c0ed8607057e25ac56e84930b0925ae894860725221a2e32c84cf2b51076e07f810103b643cc345896b03bb02fc0ee8255049e359a4b5c0ff03b61b24001895312d61b240018953082238fc5aa468b83b6040407f856f0d1525ae49c8b548d17198c33686670d921fec0018953057e18dc345872f27363ce46d8468b8cda000c34584230822103c2e188cf810a506a345c66d0c6e038c07286630cce1b240018953119e24e439482950e5a234c345840f0e9606a462948cf8ff6105c208817d1e721cb446941db8ff60404467829f03b607f46c4896b0e5e275ca124d898116038c3fd800312a61f2c36687630d561ab47e3896325e1076e08080ff119e1fec15f80030ad6076c704822f0fb6436c4b5872f0ec636242988e609b13315c60d8c29159a319c1c38baf83da35d48a3842892d7233c3fd82bf264e4e520edc56b02024ea44b587fb03b525ae3fd86cd2256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e45d487ed017e0e2c1bf8b95172e490c212813b15ae2c8c3028c3703ce2e8c86b8885117655dc074c0ef174902fe047808b010e36f476d88ed1f8e0594320888502e205e40c18f45173221ec5918ba3032e1dcc25b8580817315bc057c07d00da000c00e8b9b12a60afc55780b917521fec05786c9242e199c3368663275202fc1be8b970e5e28149cd89310d0a011425840bf93a624843a6812d272d02e603e806d000600745cd83970fda23b4a0f892110fa2e845cb8853053e218a057c003003a2e6c557807d01fe254c3fd80af071204fc5ca40af80da3b6c49084c9172e411c39791c880fb05b403e806d0ec202e203ec16d06e201b4001801d17362abc05c807d015e2e743ee90db13a62e7c09984ef1742156c5d240b9803a000c5cd8371155e07b4214887d10a60a7c43780ff17520e9c1d487ed10aa507c09681c117421cdc481828105960c7c5cc83b70eca1db49b78baa815f00740018b9b06e22abc0f6842910fa214c14f80e301ca01b407f87fb00fa18dc5ce8c372aa22f0c4e98921025a2e5c1b78425073a28145ba8a1480fb00740018b9b06e22abc0f68429110220ac03685710abe2e9455792631741007607f82bf000602bc00e80bf01d207f403e80b902161bfc13c94250fb614cc839856d2865042e05780bf01d201f405c81dd03fa03fc15f8e4720a63e449e182511fa614cc126407d81d207f405f801d015e03fc00181d500fa1bfc9fa942480fb03fc05780bf03aa45940748147057e03747239051208e0964019847f1fa61f6c824805500fa205c449890c81d302fc00e80af01fe000c3038e4701d2414c9e191650c3e3e4412894111fa503a605f80af01fe0afc35e80dd03b6068205fc01d015e03fc0018953057e0394071810b011e021c04580e90d921b2c90b9377023e1bfc05f86a11b9e467c30e80fb02ca19041a48a14823f02bc08f80e98216022c047801d015e03fc00182bf040e1bfc09d943315ae30dc8b289b301d1081e085808f01c6039405780ff0006254c15f8dbd1db64144264904722ca03a43ed8b5b2522412409d8dcf08ea18140bc856911b21792085c01d015e000c303810b023f125456e410b81fe02bc001801d0c0e3b6c264904722ca011407484932615007605780ff0006254c15f87fb02161b24131820703fa02e40ee82a104f245dc907824d0e5e46d400780190036032c79c8a150236007205cc1fd21e6439c05c811f1ba1081e131810b0cc6199c36487fb015e03fc0018953057e081c8b282a104f245dc907872f2736006c79c86f11b6109e613c825b04aa3d92150c2630216198c33386c90ff602bc07f800312a60afc7c88e4720a609447e991770fb6281486d8cb5096a412a103c263021619b436487fb015e03fc0018953057e081c87990e7228a41d40078013008e483cabe87550e9a0d0c79c8aa2840f4f5c10390730fb6370413cce11049e3892131c56f02161254085866d0c6e4ea49bb82bf242e1b243fd80af01fe000c4a98279054202fc131872f1262559c79c8041142a1d541a4426381fe042c9bb80af0cda09e415080bf2752198c33386c90006254c13190db10262d5205fc0bf049e366a131c0ff015e042c33693770c6e01b4364864b0ff6000c4a982bf2a5a554402f855b1e72025c020875506920b941788c2f184e304c1318c228543411c23790490aaa54b213cc10b0cda02bc0018c57159a0e4c56e410b8ad6042c2b781a0840f315c1c98acc834303fc05781d522ca000c35e80dd2996315c0d08acd0726114a085c7fb015e03fc15f810b12a203a20edc46d03421f6c24c916503ab07540ed8fa504b6396a0edc25d04c238420ead0511f22097c72341a19c124594027816782ce396c12a8fe082cf098412b8e24809f41448238e470c1a013a085c7fb26560ce2074c0e91f223d9412b8fa481d32f4c12e824f1fc102be2cc837101fe0afc00181db015e068413c80af0b32068407481db06e2042c1cd81670ad2155c0ea90db0d961b2432580ff0006081c3e78a19270a0a84839852b0a621ecc77982ed10d20f5447b88f91176221c4768c5f18ca567c59e43d58e8e1d1439086ef19050bb663d84ef19110a866388afd0e4231a2103c4250dc21b2c4a989ff1402462499e861f26de41cc10341d5884a1b2c36481fd0542075429f83d4854318ec48942079cd230a2085c1a10c9603a40fe80af03b616641b880ff057e000c103916521ce454c00792db20e60a842ae810a840f16641d281a10c9603a405781db06e203fc15f80030c1e059c10389ff05da436c2b482a0821731c462b8c1b1876042c63442a18cbe0a842ed8b1085db465c0fe863b267a0d1c1ea801b0a7e0f2c17643d5a2aa4b6a103c6e1232e03fc0018953057e18e439c85450e62157486d861f20e60a820d0c0af03b616641b880ff057e000c0d0822f0fb6436c83e8658834303a40a381db0b3203fc15f94e322ca532c0d083a521ca089c886813b23fa4c9c3e580130bde0f542c640e9815e076c2cc837101fe0afc001820701d209e611787db2346436c30f90730cb103a62cc80af040e1b848cb83a7084a0ea40ed80ff000603a413c89ff09664a1c2df85b30a5a14bca06878689670ea41d3842506e215dc31a890305a6150c18e831f0a76167425c86771cba0ab62638e5284f318e41ac8737267a) (ReplayFast.packedGroup 6 0x10fc2ee445380060b5c097856b04a231940428c59057e306400e83d9084210fe2ce843e88432b2c62d813318be07bc63186070cea180c45b88b31056214c0a882591ae909460018acb18be07bc63187eb057e30646c1846d003a0f644a9807129e631640398d7510b622ec12885dc80e708bc1188863187101c60018acb18be07bc63187eb057e3064210897f12f6181c00e86bd01ba316c48d872100e201cc2d5945b0be2180c45b88b311761bb4375878d19e219344538853119235d42a086a510690b5e001856b0c0e04bc00e83d9018e463c16b859d055610fe3fb88d90fa21ec2155c0030c0e44d444088f31056463c00e81a10556154c150424d849a10fc6108c7d11a2311a21fc3f90f2e55ec59c42ab8fe655cc0cc8b4916961e5c93040c78006181c15f8c89183a2b4c0e087ed03da53cc2188c7710fa1a9c0638853055608bc118886318810b5e0018607003a0f644a982cd84a2463a132c01d07b2000c4a982518b3a17fa126cc1f188a08c42de41db985e0fc45a2412f859a0ea41b8800303b6318c56582d718ae01ec32b812f049a31943f188ad167a078c0a7d1010aa2316a097c2cd0006076c63182d718ae195c565807b074e10941d4837118be1fac0f7910118b61cdc0a1812f08a62cf2097c00318be318c62b8371003a0f644a9814f025e0f2a0a7c1f903be038c128412f80f607bc32b87eb220205c40bf8c5d0b421da498188b711661c7c415884711e622ac932814f04ca1d148d6812f13d623d216bc00303b60b5c2b28c5e85af000c0ed8acb059a318c1d383a906e20b5c59e843f18b61cdc0a1845387960bb615f800318322b2c631801d109a0fb44598c4910a60a0411787db1aea0bb221fc0030796063e09981ef0b920afc0018c190842007442691d3116e22fc0c788a710661504063844f05db436c62c42d78006076c56582cd07520e9c21282d718b60bb41e5c93b18c90bb60018c6303f207bc00e83d912a6246c036825083b7076c2a882ec863b2b641f08ac885db0b3417681db0752007400182bf079624ec5548371040e06842188881113a0f5418e918f063f505c645431d874e050c39b859d063a4b0c64a8e610b450c761d381430e6e0ea422787db0a86240c140831d063e2d7c4f3853b00f6195c221848287ab0684103806d01ca3674195918f03322d245a58b3f0cae1e5ca5443cb859a0ea449d81f9059a0e9c0ed8143084a0ea41b8801d07b2000c4a9820704a20ede0fc83d900da038c0ef817f0656463c2ce8ad10372040c6ce432b95a604fc64542ed8aa6076a16bc3a7028610941d4801d07b2000c4a981f904c709440fc80e3011202347d041db859a0ea41b8801d0006076c126820704c622b40d081ed0862220441582a10266054403d80ee85432d0c1fc8c8284c715940ed4251a0ea47f407381b11406032408a8125005109363ff892a840f1fb43f38c9083b70b341b881c103b615da0e0c2bf0006322460e8ad318fe07043f681ed0e4210c4440887d114e23cc42985411b7e113c6ba90db18ed076e1b882cd0752076c1d38425003a0f640018953231e081c86d86f90932459429884490a660d1c1ac82dd059e192410c890b03b9081e1b882cd0752076c16682bf0fb60b5c2428371231e167438141dd89d216ac63e41db803a0f64001895300da115486d81c1231e02bc2ce85ff009e24ec0d041c199122b4c8ed8c7e809f44d4440882b231e1fcc6ce804f24c904fe1f983f90fce0f846178b451b3a04fc62741a195b20fe4550413f8206497208fc3cb142903fe8fe928081d303a456640ef98e60fe459f40e989de2b3a05fc3f307e22d2a057d135110220ac05784ef159e498c63a40af959a498c634407d99160fcc617404f826606645a1401d8006007405f80af009e192c4dc8aaf00fa2e7427d80b98ad22e9203ec0bf003a000c0578ba9009e192c4dc8aaf03fa2e6c03e85650ac22e945d081f50e4252749da8b97071650940918b94809f0074001807d01fe013c5ce84fb01d1013e00e80031ad6000c00e8b9b015e2ea43f680bf00fa03fc35e80dd03da0e5c86b8e4720a2447443e8853053e3f4c027805322ca23ec7c840af80060074057866d173a13ec05c40e9974a03bca6540bf800600745cd8371017e192c36486cb01d22ea43f688ed110221f44798853053e047c0fe813f173a1d1c3db871d0e422e5c50c8ba1084a04ec9a78b9f09de15745d2413f823e0dc4001801d173603a45d488ed110223cc3f680bf0c961d1c39085611741047e00e837100062e6c0748ba911da21f4429829f10de220447987ed017e192c07f83a7075220b45d0874702861cdc48187bd05020b2c18e8b99076e05c40b9938681d31d8405fc01d000602fc03e80ff023e2e74a6580e900fa000c00e84ef22aa2e7a08fc56d017f0dc403e8003003a2e6c07f8aaf03da10a443e885310de0a7c0578ba9074e02fc5ce907d25d62e8439b854712060a041658b9922662e8c27d843f174902fe1b88003003a2abc0578ba9173607b42148881114e01f42b28ba5017e121486d810b89d22e7a05fc499089e15042a98ba0815f1fec001801d0ad62e7405780b98ace2e92057c003003a13bc8958b9e80fb000c00e8b9b00fa02bc05c8ba9092a0cac5ca838b15b902be001801d015e023c5ce807d01c62e6c07f8953057e)) (q (ReplayFast.packedGroup 6 0x318c3f582bf183200741ec8c3900fa08c447b88f11176214c1508d75167a021462c42a183d209961da867484c7155c0018c5f0736315c0fe84ef02463164878958921b5093609d92431b71081e00180710796076e0018071018e013c00e8c5f03fa15b40ed8207024643c2103cc6318ae195c3f5807d11ee13bc45d8c592b3e4d0459e41db87b2254c07180870116490c320886b1679063e63187210dfe30e43a1823110c901f663186ff272630e2038c01d0006254c063824d0c961b2c03e81c100e2063c491877b03b6233c13141db985e0f6c627418f83820f643d8859d231e17140ed407d849a1b2c364864b018e007400182bf031e1b8403e88cf07b2081c13186ff072a279c16c907684c707d48c7859d054101f600e800300fa0c7c27d80ee84a31c5c9b7424d818e00741ec800300e209340e08251076e076a128c18f00e2000c467424d927601c2103cc6d15ee2d14644875703ce0e543f686570e3a4eca07fc26720cd01c6063804f003a000c103807d063e02fc0a781f51de60e54218918f110223cc0c780ef0cae1edc3a287470f2e1c745a58c47120a0f7c038407d818e013c00e83d9000603fc0e0811d125209348c7807c849b0f642ce89cb1b9605f41f341c1870e0e5427140ff818e013c0fe801d07b2000c4a99243023643c437f80ff19160f8492e8c4e81ff0f648c7859d01fd063e2b6804e829f2d241fc8c90827f0f7c95740c78ade013a057c3f9166d01c616c8c54809f01c48f28003015e2b2c038804f0c9631942b3860718c61f8c4568b3d03c6159462b85f9029d02be03891e500e2007400180af0c0e081c2b2824d115a01c2057c56700e3013c365801d07b2000c4a980c718be01c463280af159607bc325866d1246181c63187b126de1fac94140718006031c62f8acb009e1b2c364801d12a601c459e85af07da312409f8c57059e1acc1d384210e6e050c176413f9596192c33686690cca181c631933913d901c600180c700e204fa097c4fb18bd01c60fc8003018e317c2e4804f003a0f644a9846d0cda01c412883a7075210940a18262818f013c365864b003a0f640018953031e07040638aa904ca0a842ce918f025e2bdc37482ab8ef64dba150c3d90f621ecc3bd86e92952279a132c3d912721d549b741c18c0e0e4c1c386670cc6450c56240c7831e021406380032835063e063801d0006063c18f81a1072609948c7418f809e00741ec800312a6063c3038393070e0dec18e8ac5158e38fc87e418f83f2031c00e8003031e0704636807b0655070600181c1040e0b5c00e41c1818e013c36586c90c9600740018953057e07040f682a1183a31b4645807b07c2335c6278c411c7e2812150c01d00061fcc16b426589f616ac63941c1803a000c0c740c7809e1b2c325801d07b2000c4a9866d0c0e031c49187b126de1674374812fa31e2b4ca818c88818f000c027866d003a031c155831e818f04bc001804f0cda181c13281c10542013c33286690cda1b2c364801d0006254c0638c8b074e0f8439b89ed189d0a8610381ed0862221445d82a103ba19d2150c4e918f50706001804f0cda181c00e83d912a60b340e042658006013c3368607031e0072097c04f0916436a039c265231d013e097800300e6013c62b82a1087e2cf42298c5908a24794632445180062b2c0f185f9057e306400e83ff07da309c62485670c0e318c3f18451125e316c9dc8c3888a752b4150443f915a0a821eac5b512b90b3e0f782bf000600741ec912707fe0fb427788b7184e312462c882b21b64d843ed8dc718710a86001804f00e604fe62f80af89f6315a027c04f23ca000c0578607009e01cc00e8207027e09360d081ed0862220441580ef00f605440998551054104fe456804e815f159c027c073025e00741ec82bf000602bc303813f009e0b3c2da80e9076e322460e8c6d15ee2d143f6892f07e23104617873724d9013e09f8aa900e602bc0018607025e007415f8207063e0f540278431231e220443e88f310a610fc12687370286218c3ed8c95258601242d1443f80e6000c09782bf21b61f6c704916516f104fe03980af0006181c097801d07b20afc167813f010a03a41db8c89183a31b43f6892f00f6195c6208e4f028616121dbc43f231d03a60748ad2827f07e403980af0006181c00e8207031e0b5c6368c8b00f604fa16bc3d9231e167416b42cf815e01cc2bb40af80e604bc00e800312a60b3c0578aa90aaa013e0d08393063e44d444288bb009e01ec6399127167d0b3e3fd87cb0ec61bec38382cf0d9902be3fd801d057e000c0578393070e0dec18e8ac523762b1a057c555015d0b5e07f92812196074c1db40af800600740c781f900e60f64a8484530b3a0b5c057806d01fd114e0fc84b9231e19dc19542d798da322c03d83f30fce0f846ce8c2f189e040c5df418f87b22b4c18e918f02fa167494040738aca04bc00e83d9057e000c2b5860705ae318c5658c1918be07bc2298b3d031e319421f8675084222cca79807310a635d462c44218006316c5658c5f03de318c15f8c190cea108445b8c59114e436c2278540831f0afc0018c19003a45b4acf83ed031e309c45b8c4918b6219c9dc807324d230e2229c00305ae2b2c62f81ef0ad6318c3f582bf183204bc00e83d904a231940428c5908a601cc6ba885b1176) (q (ReplayFast.packedGroup 6 0x40605880f1005202a40ef839d0abe040241ec9fb18290d7e1af88358ad60ea21afc0030586038c2b583a706be1ecc00b82bd106714bc7ec435f8ad6023404480b101c60394078802900060b0c2468493092e18a41d391f50aca200425880ab185a0d7c1ab835b0dda0d1c15e852f2276276a40bc5f523161ad23dcc7b9278a403c3f893ce8ddf1bbc14a47698ed20b22407c6a51036116c37643bd80060b0a17dc2df06ae0ef40ef426d9fd63f2c1368eb281e303c407b834685f30bec17c47d58faa3c040cc8e8a8fd32d9c5b947d5833606547aa47b9a78a367406247b1a59e1ed23cfd3c513a603123c6c35701ee50d40ef4247848e0af23b9c0030ed348441604299816e0a623b2c1eb281112de0e784b6835b06b40d481de8ec713ec6a84745990e13bc63c4743923a2f2c27a85a28e6300f48e642cd89d231e207bc0f705991cae58d8b712a190dce55983731569183e0bf87028a8f151c30747038b76261a37ccb9d18e2194c637438d9e8e3e6c17f902686ef0e341bb46ef84861caa376c6a5094d1b9e6138ac507262e52371c6a509590e1e1c6838715950dd61c6838706ea2b9a359c7f50ec51a9e57f8b0509ea2c0a352c68122f51a86a889455162e13bc58e46778fd2548233ac6810d0a4542335d3a3155d0c7665f84e919710b5e16b89d5063a329a32fd2ed01861adc154465d8cba2ac432f839710ed197ea398be28cb747741d1465988020fd4655464d940a0e8a2f8c5f1206119262e094928b9300fc2e4405780ae3aca31ac5ad16fd151e32b85471a3d183e2a38be081df03bc62b460787260dec5794603a3ea444a131c26304c9007600e87d48c032b541c98ba68ae3180455f857117c118064bb89728bff17d42f686708bf34ea498582ce8be347d4002401d803a30e41c08aca8bcb0d249548344848f1a1c661824704f9176e01c880e8b9300dc01d8e8a8b8730fc4e98c6109e231622dec7d70fa21b9c3f445b5a22a4c122d1cab9178e0df45ed459987c22f522c6d26b16f62e045c545858fd213922c0d4d70aee1cdc9d24571872e30322b0c92d0cd5151e32a865117c5138e16c83d30f9e0a02260c28104f912e68cc83d5008202441678da9274912de0e481b089671fec79c42fd85fa26da24ec5a50f3d08e60588238890707dc499445588aa2cea05fd365017d11561f789ce88a700f46b244518fda55ea11ec397047907a60f49126887f1b8c572442d891e54b210dc00305810816102821a884350ac29443ff8f6a1f6a1f3c3a707aa12fc0218cd30c021ee21edc39914e90c4e18883131e950f56008913c8797053c63143b78c0e50c21dac345127e0d221d8c01113810e261b6876124250de69d289b0863b0e4c57142d5a576228416a42ed863a0bb21a7c397164d0cae00c9140864f06545a9431f872a0e4c58c431d963e0e4c1cc8d1a85db2f7c604839715790b5e4ea8bb6859f50e4498429f8cb60a7c2668edc859b03ec0ef42bfa2e610b2150c0b10981094629a8340849b0944126429f8cb6416a132c9691611098e5e78ac284a32f441fc83df17ad093659a8b25164d091e1e48346840f060c01485c722cd076e49c936e83770fcc5d5410f817e043a0d0c9390eb902be61a80af184d063e1f38c24817f02fca168c64823707b41f988fc821f0de4617410b967e31cc636940718ad03fe18f8c5e808f011c19390e4818f091c6d6824481730e3c0e08c62810b02ac254407d896a398a039c1a1159501c662f8ad3283e31fa027c4171b8a104200ec39306f62b1a001c003003a0f640278b9b00e201cc0638bab00fa0f644a9824d021e2e540be944e80e7000c0278b9b003a0f6455780b9175601f4027800301722eac5cd82bf172600742e18085174a2e7c0398b9507b60e245cc9135110603fc43e40738006013c5cd80b91756170c5d287f303da01c4212801d07b2254c0398431087a0dc45d491110e5e30ca039c04f000602e45d585c3174a2e6c0f68071003a0f64442887d1176214c14f807302662e84431839d04ca2ea205cc003009e2e6c00e83d907e60fe41f08b9516462e640fc817d24bd01c6001804f00e202e40278003003a2e6c03880c717560f6403e804f000600745cd8071018e2eac042810a818f07f41f983f907c22e545918b9902364972038c04f000601c406391e51755031e001804f173600741fc88ad164501c60278003172e2abc0988b9b06fa07b400e83d9174a44d4442887d10a601c4039807d96460f7c5cc877b07e209445ca407380060afc0278b93003a02145cf923d093a099c1d8945080e3000c0278ba5172e2abc5cd837d003a2eac1fc8b2309f601cc5ce404f809e15a4027801d07b2000c15f807118be031c63187eb00fa309c0c787f7037610940ed8207167a0f942b68c490ef6280499e936e840f000c00e83d912a6043c0e881790a95076e00182bf003a013c03880c718be318c3f5807d031e15b41ea8c568377000c15f801d009e01c40638c5f18c61fac03e818f184e0e3c60c83d9187208c40ed8857116e35d462c8085167a0f949988c49037631720edc72310ce23cc1a782fd0e85063e61383d912a631941f383ff167a05f40c7810f83fa373c071810f1a2d063e6318c2718ca1bbc60c818f0aae316a03ec071009e01f42b6826280fb081c325800300e2076c6328c5f018e) (ReplayFast.packedGroup 6 0x1834309906e870f3b946f282591d5d0de680393e31dcd0396a2980e528ba3e721bbc3c703150dd63488d4286e703a4066854a86a70ffc8dc41ef8d2207bc3f585af109a10043d087e511721cfc3df86c686530ddc1b942fb856651aa17cc37505f22b841bd8ade85f30e4c1c08ca085a32734aba42c3849e37ea160c4f515d509b620c80e8847340347c8416381ee0baa096c6e7070e19aa072cedb1f220a4482940899d520654799407180e24ca42f680e922ca10bc8fa80890aca0b02044c16301ca0b0c1d38071085e03a48fa842722520c6c99485ef0bda010c8739165044a225498c820b06e21604044823904da04b43d985b90d1504b607280890472038c001806d0aa603e40c181df025a1e7a136c00301d247d421385ef04da1ecc963859d05a22bdc8c793c485a30d4cac6940084db039407180030aa603e4a97826d1ae103e62e380f90a75058e16180710592058c1f342c380e210bc99485ed22ca03a48fa856b05834ea442b426d849a2d94136865305031fa467783ed1a45058e87d87ca80e301c408fc42701d30ef4160407181d20ea41d380710132039407186372752047c38b91e3002e15dc39b814303be058c197840d081236cc8d7818b264a145c29d4163874e026407291e30aee050c39b83a9002e1c5c00182c301c633540b19401057a2194123d16f0f69047e07483a700e2026400182c301ca038c89b811f048e1cdc0a185511b660ca40ef8801056e4c943ef858b01e1091e04c80030586038c2bb8281048e47d43da86bb24060af496785b301e10a0689b8099008a14ac19487c723cd091e07893a90b66553208fc0e907520e9c03880990006048416180e501c644dc08f8737028615440ef880102c61f7442c936910ca1f7c9b387b52a4e1a1438c821882c715441d381430e6e0ea431b93a912ae4b0c933949303163354140411f81d20ea41d38071013203940718637275215dc324811f0f8e1f242ef8099074e000c16180e3275244dc0788045264a113411a82bd0bda1302095c28d1e3d047e42391e70b6614b41a382d906ae3dda074c163023e1fd438480e9073a1cbc038809900060b0c07280e30c6e4ea489b899302564d0c2e282fa825715543fa8709073a1cbc8ee91af0dba1dd4661812b057a4c9429d4163823e1fd438480e90e5e01c404c800305864ea489b87610aaa1ecc3d6852b0fa24a64962865f0ddd04ae020812b02c60de444182ea823f03a41ce80710132159c00182c301ca038c31b93a9226e01b408f83d9082e013c09681cf05a21c0c1b8879f0f6a19d4256411f81d20e7403880990ace000c16180e30c6e4ea489b87590ebe155408f885926d20be432f863f259d047e1ce872f0ace03948fa8247008a4c94014823506de27e408f82b3107a506a123d1f5048e506a074c07101320394071863727520e8c38880e90fea566c1e684091326062c2aa88d2879b01c431b809901c6039400182c301d20e8c00b872d2b361fd438893a9226e0d1c1688163057a264c1e690ec848f180c41e40e987461c44038809900060b0c07193a901d20cbc21f90d910b2091a21fc06d00e202642aa80e900060b0c8fa83d90ace0dc467d847081d301c404c80e501c618dc2aa88d30ebe0e8c388800305864ea421f80e910b24da412340e980e20e8c388875f0132039407186370aaa234c21f856700060b0c9d4837100da47d42af85330a56091ca4982b3107a03a4085848d0b85157e038809900060b0c8fa83a30e221d7c07280e30c6e1554469843f0ec2159c1b8881710ee33ec2af48178e22026407193a90252205c1598246887f058c4f7843f068d157e04c800300da2dac2af48778132000c16191f50216123461b4247848e4542432c8592ab2026400182c301c64ea49c091610bea0a049f4485ba96a423217dc7d105660adc3d682fb081d0be61d18003057a452c1ad804f107a0be46148c310a0e30ba42cc0252079205e04c80e32752205c42bc4ab09611cb63fa91b7154627bc3ef82bd0e5a0f1c46948559a1a194c68548478a5e479a3dccd0f1a121684683478d9a6634dc2d08d308c7f026402f87dd0cbe11a42c3863e88e3000c46f8471231e163628085ab1a8d11c62388b0c8abf1a8466c93fa89731a84082858c891b12349fd411f8ebe047c8a8448d8b1a0fe41eacd631ab2141c6aa407180e2124c139c52d01e109b61268b650ca62d9a038c8350aa601c2078cb2101e1094e28294a480e3125c038408d85b227b43e7918904e6517c35a4071811a01c416041dd83ba140c2748a6e83bb344453840f19b2242842678f0080e3124c07892110fee1f8499387cb0ba21ac424691f50ad60e9c04684b907aa11b41b8806d0962444c9e68d710952094c1ec84210b762c8411b807103ba140c8c78a4484a70a741778fd9107a0af491381d1039609b4a4b8253171d03c6164808d906a15ac1d380f10abe0f64046808901ca038c001848d06e201b4161829d23ea0e14002878d03be04b41ad82bd0f921f4400b901f257248cc3cf478d830602121afc693053103c6046808901ca038c058835f01e20ea41d1872f0f1a1ee40ef8235015a157a3dcc1cf06de0abc89292148abf124c25841018a0213ac65b40f181ca038c1af808d011202c40788029091a02b4270800306e201b408083a70f1a0d1c08185650f71)))) (q (q (ReplayFast.packedGroup 6 0x1e660e881c70aa603e2129d17504a506c60e881cb03611e1e6858d4707f22df239fcd471a8613d469746c794622fbc2868bec8cab14242838a3a84a7094c54484eb152d034e06989808c7f03dc5514603965a210a0d5c9a90749069e0d581a703bd170e70b80e11d4108d611a836e8b5f380c6ad4599915215022c7cc11181d16068c489e08abb302c2cc8bde81fb03f42c74483a3ea436431b43ff873601c21edc11d230d0e2e6ee82611d4d0c7e1ca8aaa83b309040ec423b8d8e08ea0ecc13b0906461a09cc31f1a2a0e6432a410784b609847df40b9817215bc083410f8d9212ca05cc107021e0474083810f07160ffc0ec81f7230e04e4a1280b900060f6c23687ff108d0e2e1c583fe895f4d146c543db89fe13ec2d7438b81720122087c10f01d21fdc05c921081ff12bc07f410f8172041c1ff810f0aba1ffc1ed410f87fe000c08583ff15ba02e4083800301d21ac42c085c3082e105408783bb233e0e2c27d8d608b0342e42c08a208b8740140b3863e8b5f470454c44af895e34742008b6e895f0fdc1fa8b8c8717000c1c543ff820e02e43e5921915ba16bc3d7438b8dba1424a8a423b97362ea41c58b94839b08ec3d641c18a7e077c39280d3005106f68c492188173041c2b480b8827b12b406984e48173000c08386c90b5e02e409e81618a5e03c2052c0a5197504f60b791911ba2076409e85c2821f261415e410b89f613fc52540b9820e07dc0e585af0d9203a48cb82bd02c202e4207841725fa1d5c8cf855726e902e60b090f30d92072c07482bd020e07dc2d78003037a042c21d81c124321f3c9b7810f1de602e49c6410f8876218c1ff87270a1228fc5178a3d146a25c4515410b80060394085936f0ef645bc3da89008217042c0879130837b072c39f82bc82c31b240e580e9057a041c0b085af03ee07343658603095e06f431090e70ce600443df41bd81d2000c0de916f0f6a1bd2257d33d14020f0c2574603839603a415e81610f0e188430186728f0f0d2439fd33d0c0718ec30145c3871e139437a45af8ada041a07ac0f514290aee2d782bb154916be1fa914887fb1cfc30589ac87c311a493d801903150f6e2369327225605145058e60831f339c62b8c4b07c231ca077cb6b01dd041e0c7872d020d063e0c78567020d0f261ed85ae86731c5c88d418f90ee041c90381070aca1b84074818f0c42439c33980110c760c8e8fa8856831f041c2b29197023e205c07885510a5a14bc2df83450bca10549ba83bf13fd061e0c38898820f0c8c0c787fb06720c8c0c787fb000612fc08341bb87fa2e540dd8b9a85cf1e64838879720d50aee1fb8aac852b0f243c34159800612fc0ac418f86461d3436487fb000612fc08f87df01d2063cab3957d0dbe073c0e481d7122e1a1c15d418f8646199c00184bf0cc61b243fd874d023e1f7c4a4829509661d542e182f921e6104417382f101ca063c4e589e88b870c8c07486c90ff61d3408f87df000612fc25987550cce198c44e88a121ce004466185c3102522861918add003a19b4574874d000612fc36484b30f421da244ec32921ce54fc009913886534d7c1944895800644ac37a4883814e12b2432c4ff09f628e2423d3271cc244ac8ca432395ba0c8c2bb886311fd1da611b847d2ae91a2679e8d088bbf072c4a381b28b1728fc2818c0a87fb0ff45f283ef17810c8e56e8323108e000c2ef849886470c8c4238add0f96162c25845df8ed203a447f87c90bbd162e8b783bb25c914669b786612781116653283f710c90c8e423849900061da407487c908b20af42c5832288b303a400188470ed21f2c99382b108b2444c3da916f0d1202b40be90cd095a525c2dd85190392524c42c931088b30514001911308b221de32e8adc88b3080424c845d08b21ed48b78689015a371c43b952f095921de7b68d8e870f0a4c1c3486594ee0f7453548598a36353a1fec3fd07ee2ed2423c48b109a000c42386fe909b340c074484795ba000c176850307b5205e07887e98a5e14b41a4448d8c4e4ed21f5c48d16120fac57a4713a0ba392412f8f928e031c0438982188fcb559c17c43db93ca0e4c1ed4655863e2bfa140c281073219523ecd0251f260c0483043298682369c1a441c183822f645db838b17e10be617c83290fb11c9e6048bdf07162ef237fca332a8e28e232ac72719f22c241ef8afa85032d9c14046078dfe531a132c6551919098e132860704c51e1e34387868fbb2c0477247bf998628023d0d16f09611e7e0748735819a325a396c0e90e071ffc908421d843a411a377cb9b172e2e544a18b988dcf090407446ddaa8628f21ffc3ff01c90e3e31d927a83830704686838f194d19d633a8de48d8f070405c8c268d173df4751828b1f7909d613a82bc8ceb3b9412f8e988cd709647ed465f95a649c456a464989ca035c907463f816e02d450d46378d76170a306ca310a062fb22efc58b0579170e06c82bc8b5f283451e8397145d162e43181d7229a1cd41b64581816a0e1e1c38f4104c2095475c42d185a228222afc4cb1c69152e15780e88983338c82e448d87ee0f7457d4471855e36ea21fd2dd055e4d2a1ffce2d04f20ffc1498ddd04aa3a4a213c0e90592033415e43ff849e096c1488dde87db3aac4ca8f8487cf47d416243cd879a38641278e28879b096c12a8f6a877b) (ReplayFast.packedGroup 6 0x2a605480f7078e46020a9c2b723a1023e05483c725b2058a043c3d1023e038c043808f0ad23f1c22e817881f752045c540cb96fa14045bd40c98f8e1f3c0a99240817f26d405f90a50c22428a05fc6090c16429a045c0bf011502be0578e4108f638f2057c48108fa40da043c21101f602c404381d70192032c08980e32351022e32c80ae810f546c043856d0422155c143408783fa15b4a8d808b01f602c404386410422059408f8fc7060e1c144ee833e860f4cac99483430bde27720fec56d0422155ca8d81fd050f56242b4800301d247d43df41fdaa36022c87280030ade15b407d80b1010e19040b2821103fa047c1728121087603940918f4720a23b941c6830682af179420b40fb82ae03ec0718265823e3f1a0c2c00308e1055e07d844103fa047c0c281570a5e149488b934f0192491a105cbed050e35020e6d575046e11cc6794185842225d207dc56901f5048e09181cc81f7155c00191fd011e03ec105808b010e08a42f585ed08b106061278fe882471be43a4826481f7084428d91fd0116021c0e981d1039e07f4074829d070a0604302857d243e1c5cad1812301f61ea48d783771b6e0d8c31f41238246155c22095a3030a14ea28dd1fd081e03a40c0829d070902162c4808487cb31241f28b3c8953480c15e863728ed123630b880a88e3454c3df406b80d615f2093c1270611117600a896512c2141c22e416f823a05bc295935c88831104071811f0882023c94a85f30bda17ac001808b010e155c2b48fc708b3030c44c87be888307f4108907502df14cc0b7414f829e0fdc1fa8b90884b047c0ef431d870a0a74074410182020c721bbc0a906ed0ffe5be85b11a8d0fae3b192f487a72dec68490c31a710f460fe82df8446039a166c54710a90a1e32b86531a7d08461088223819a03a2108c1fd02da039a103c2931d4d07ce41e8471273907365d48749173906b65f7868f17e5062e75b8f12830f36341668c86830b1b94108844103fa146c48885ca830306140c041838b4e35720a2c82b114e482c986854081fb189c0f940b58c4e02d40f58a7081f30a14766408d811a15b441a40b58c4e07cc581408d811a02d424589c50d961b240748d0301e216ec25880d1884a1bb425484a706ba034205ac56d0ad60ffc24c8145264e023409485650aa611b44e280e9287e484435887f701e2113c0c683710b7612c496780f901fa1374185835506b606b40c18d7d11a611641f582870aba02d4450418395a62e945258c7f0eca322207ed1b90952034425340f986e21674258844f231e077426e830b06b606b407c88d30a06116207ccacb17362914631881718b5023604686cb02c215b4046856b07fe12642b282010fee1f343e287c7097e03e41968319082a01344e280e901fa0f04158854b04e214fc4d840fd882a4ae416f81d1030a01a410340f98ada02342b583ff0932159410087f70f9a1f243e2855301fa17ac2f685ef27ee088c18d80e922ae03e4a97818322de061c13e4183897e22a415e92210306473a07ec56d011a15ac1ff84990fee1f343e487c501fa01347158347138a0b6c16c80e90f4236da07ec5650ad615b42a9831b04522714074800f0022004c07e952f07a20f4c3cc854b039e370a07ec1cd08d645343da916f0c6e473c07e818b0b1214ea0e6c5f5048649dc13e899c811b1dcc33486650916192c2b2856b0ada0dc425f89c5084a07341ec8319011a248c3d587d3235e03a438e8d030919023625f84150d9203a44f6835d0119073625f87730cd219940e685530ada15ac2b2848b0c960dc434e80e91a061d1a469c9791b0923466f484c71be90a1e468828705263fec229901491a323442298e0b1e09234675e82891dad1d1e92981dd10d2189c8c78431110223cc3a388d10e4213b454748d1905a352a04fd015013e3c12467ce8109a239f203ec07d1cd5196632c8b5683e707cc5084819938e12b2211c4231031232664c85949173294c8c78a54891b077424692528ecb01d43b240d3801e006c06948b7a0c20c0481248ab944a16ac5134837906e22ac59a48b38d062e245c685a51709216642c8a930b4a2a6a455c5ad181521662d5859f1529210e6908cce902b33fc28188aa820f041c73c825d1c31116e15e8f7f1b6d0f8e22d858485e3029c2c24081970e2e2a003c815000e020211cc23926120bc210bc21707c51efe67d87be8d0716b442142fd85120bf213ac5bb10b10346068827485731a0c15c47b1815636aa34ec59d01e11a6e25f800313e5117625f800312cd081e0e3820687f7083c99643e38e5e4892193c303137d087e3fa821e862b3584a8a43138d361a7446040d388ba034a093c3fb08aa0f8c5ae411785f61f7a014c127022e00a2185c7b10c6d0c2622a8ca316a2309a183c455064d0ae615c9420860b038470f423984720c141838fa91e550c1e18483071e6908e611c83131f3e0c54794421d843a3e42182c30b060a0c347a948ad9f2226ac8264383872a0e0c52d42e581ee0b92421c5b1108522aea578a1f14d60f7c51348a9a29a46e415e48a180ea376a1ffc3ff074d227602e8e76913307444c784e090ef2a1450992eb14dd204e84c881290af26bc877484789fa139c27f8a8a81a7034c272442388460b92421c5a71abd205e03a911890274314282850114f91efe492850129a1)) (q (ReplayFast.packedGroup 6 0xee433f88c100a223e4316892680a30144051880281831c8c20f813101d6082401e843310e621d4438886711e6071446d8bcd27f2030431686bf0cf60a8c354440388060c0a49dc85d060524de81781951dad24ce316928c925b24b417787930cbe40ac769829308e1163e2c78bf29263091c074492f8da64752496c035005e00f46f4492b83e21c8c3cc48f9962a23e49fc492983ce4ac2492c195006a03ac36983ad22be0432491c61701d61b4c95e40918f520242490c6d32215246e72f8e5308a638ea489ca3109da2f9a246c48d2b05229624088a49223182c489444da2ca0ccc488844c92330d2c1d349138f2e240a226cf5709923a3a025c621009612442264911898e0ccc26791651d152126967952f22dd0026424885d0da60022244c05f09120252486d4b311812416046866e92071bdc8e1890c92031ea404a48fd9c0a390c74084531cd523ee0018e068d2b1efc8ef8b4c83fb37740fe8e1c8c2b133c29584cb1e31088630a88a3113e210447286950441061e0c3800310d50c966c3818a80770c9497f4007807618648818007107d1a5634a94e491ef03ac36992fa83a707440e941df890a077a399c733293113a63fc84e88bb7018478340fd8886176a05ac0b50bb203f22d7c32321f514662d794e289c7253427142bb8fee1462039c2bb00e523d655780871451141628284ed1a551ff60ff85b30ff913a63bc94a085e312b417884a681f703ec28084e9170511d623a906308ee393a23ac4750902392a478c087074523be13c8bc48e8b13d4666473fa7de1d121eac3d50e7d1fce3d480030f7d11ce2398cac8127011424980928fd71fcc3f587ed1a111fce6a087f31a1906060c08fac91bf1ed407441118692044466046558caa1b1a0b7c1f702dd22b689d894a91533d742678e9085e70bcc38246358c6a16c42d58b7a8c6b18d46a148a581c233c2254c1d1039606ca031d2030c6e018c2544369a772480c1b448a1a3720da244cd329017105060a08366869f0d3c5994889859203a435882bc85cf0b9c82a904f0f26414a435c86b149613a4524486b89da140c63b44e18b3e169460542b989be0ae4270410f8e9a043a367c6cf0f39074e0e781d31e4d215604383a8843b0bb42808570806300c410e4835915a415240bc6170ded1ea604380710f5106be0d78f569017202c148828f1d61202e7f1828d1d751f963618f9a867f0c84894425184a20cfa3d4c7a9169d1f4e2b28c088f5315ac04380030ae215943d447cd8f9a0e4c1cc8cee8f9b2be41ca8af48f53140417647a189ea04e2353c08700061a9a302c60506751e663f6839527651e0e92981dd072a1bfa3b7c021002209c46db400184be24d40a580008ecb021c0384763832a11c2338c121234602e2000d11f0001121e31d84870ce11d263b08bb8866f1cbc3594097873a0cda04ac095010e025a3a3c32325590c2607083088e1f188431d848b25bd1c1682284cf1db106ae3e381aa8df31f1c79f46e58752500c1d3469d8006468c34cc099017119060ef91610171175e2a2895e88b3187c4e841b7836e05ec22c43f19f9e1eaa1f7c3f107de11c2092c1250099143602193da891f1a64361848f040d0236001808c87bf27f41ef44f7810e0b22238c4711542021c50e856d0ad22cfc2848b4488e319045a284710c822d1427b856b1692175c5a1850d00064f54a8245d796460e643208b450fd613dc2868003168e194c27a85d68cbf1b4c075912e8a1b2874320850d168919660f68721072e4aca320c565167e19042a88b4325d62cf2320c5671691175e4528b41089e548227bc4f7167e175c5a086af09fa2d1a2ebc4f309e2196227bc565168a175c5a386af09ee2d022ebc507167e159432f8b4489ef000c27b8a1c88e32cfc23885090c8114362868b47168a000c50e8509167e175c2b68aa08baf2cfc2eb85531685175e0018b45143a2c8c09985d71679197e28085030cb32d1c320c003143918fe69f918f1a15123e147869886470c8c247842d0006155409046279f26512c76e4605810e000c06283932789045e66181168647000c24b85ff010e4ea424a832301d109be33f826e8be71f9432e45e99d0a3a3c1428e828bb717242ed45e5a3ea03a2107c76f19e504de38b899281ab083c09b827d04f6035460b430386064dfa2e5cc6f148e1434636459182da01c22bec013003602522aed2eb17f9146e2838af681ef1cac07b8af688b302c401441a783f206dc08a8125034d0d5e1ab845888e311c459f44b9810e000c5878501161911ce0438003097111c62838b4688bb34241fa8b7a88b331bc200c50118d9053e0a78d2308022dca22acc6d1112315a220c48121450f966858b7d1a7655b46a3435789f613f464343098d8637220efc551277d023e1ab808f03bd060ea178c60810302045c3818281ef13d407b830916c20f745b6430987d20fd4674412788aa049c1f28308887700bc67843df82c60dba1e8c0870006197a14ac6df052a1f7a150c86b18c906be0ca8f04834f06bc15081a684ff074413f9448878f240c93b846a80fb53d403e438d8e1e4f3a0bcc0ab02f217a21bbc5fb0be619c2183cadb049e3eaa12bca090316095c12e8936848f091c24142878f063ec2108d0031f320a1483541fd85263842083c10712b505e62c884ac81ef31645a083df1899) (q (ReplayFast.packedGroup 6 0x3a2204ec553237101fe2e593e7149901f63888b6280af195c3cc405187224ec2025cd95269900f601686c31149001e18b8006804f009c00d8115131100363fd9210801743cc004c057009601f4006800b00120ccc0d7400d8016002402b800d22ca1c3c84d400da2ca014402a843500160024226802f014603ac104832d06360bbc9558f05013e0284424909e8017030403e844d00a200bc05182ef08fa185c8a7400980ae188405180c10da601f4104844d05de18443ca800d0d7a002c4729165001210cc01e846d0d1a2432004c0a300fa113406082ef00ae188400686bd00120cb418d807f096a133c4248efc80ff133c761400b85de028c03e80c10c222482004c7950c221b4c14483ad0cfe0c0c004885f11ca212c379826f0e76002c337862b064d0036060807d01460bbc00682890cfe00240b9400d85de113405180510182184403e879500ae1b4c0179165001a00f440b89c911ee11b4472814710ba0c0c1f487610242000c03c400d85de113405180510182184403e8795005e01fc02b864b0da603ac1b8810d0e1e05240ca82932306130c201841d075e027402a800d028e042440e8821104a201442e887911ae23ac6bc84050d2e1bcc3f685e70cf61c8c46385cd0b9e115a04ed097212602bc84a400d889a030405180570ec2003442e89191af100360288055086a0bbc22680c100fa1e5405184030756015c3b08611005e03ac10488d50d2e19e41d3834b26762184006809d04f90526177844d014601f40608051005e01fc780805700fa03043ca861101461b4c2268051005e03ac10482ef0e1e147c0a886f71dfe3bec472843900aa227c40185150af2127c9678efc821b0bbc22680a300fa030430881491d8502fe0018087157d01fe3ca86110332197a02bc0a301821b4c03e844d00a200bc0758209066a0bbc8b280bf00ae064c0ca8205214609dc492810d202a2074402807f213610d402a863125924aac46084d90942001484f407f889a01f40ca8051005e0bbc05180eb021a207c40880c1125e0d2c86c8feb01c2014c12c807e84ef015c177844d0146014403e80c122ca0cd405f8441040b064c0ca80eb0e6211fc6b841938da600bc0758f1f1e0a11fc4888731088e08140c9888b0f2220c449d405780fa03043ca833522ca02fc02880a3089a0bbc02b81510f2a1b4c781847d0079015e03e80c10f2a0cd48b280bf01461b4c028844d05de015c0a4820505fa3b0a102c47f007905263ca815080af0cd48b280bf00ae05220b9c8d52911015e177844d018201f414987950146065420183ab13921b4c028802f01d60824196831b1092152c94f829d00ae014c31982591eb22554422820511860274484414980fa030419a9165017e028c226805106660bbc1b887950da600bc07582090cbe23dc37b89030faa052447288e71afe35ec42e88d71af20c0c1d783e902e63bfc0578efd086e19f4a4488c10d820c4c3178633259505ce44f86d3041210e428a82f50af24b3c77e867d2912230436083130c6621b2060d165066a35f203ed165065a234a028c07d065a03042c8805104660ab2060c07d00a208cc22680a30b220cd4060817305de18443ca82fd02a23782060c07d00a208cc22680a30b220cb418d83350666030413b86110f2a38044e48e67037224b213bc8cf1cd9030603e80510466164419a80c102e739b426a8df6818301f405182ef0da618443ca80c111ca1bda060c07d00a208cc2c8844d113e03046f49183067a3992060c4d5097637b496780af0af244146f7407d80a208cc0518591089a0cb419a8e811cba39ac0608e3702e627244588797103a39ec44f807d259e02bc2bc91051ce9030619a85911d021134051832d1cba0bbc4928df480a30cb42c880511cba11b4226831b066a0ccc0b980c111f905ce0ca8df4818314ac196859100a2397419a846d089a0c6c1998e7b0332459447e4051a2ca0cd42c8832d0182397c30880a30da635bc2368209089a0c6c19982ef06e2394c48d8277086636044ec803d0e76222c449888f111a078c3c7889f104e2374028864b0c42440417a8e5702e638c433f88c10c5624120b9c591065a394c268833d1cb1030623680a30b22113417780c102e61b4c3088795007a0a8c0a88de8867b02bc03e42a38f2a18442938151099637c201ec03d091905ce0608591066a37dc0b9852709aa39b20b9cdf709ae39f20a8c035032a197a060c3350b220c6c36a846d089a0bbc8b281510f2a03020a8c44d014603ac2c8833505de39b43098731032a37da060c6110dee23ac4488d811cca460c6f440a3a2ca0304051831b0935030626380a2815f160c96740a381460c6c19a87050b221134196902f1c8600bc025870f20724b8c30b84471126209c76b92a1207e147c269904081470cd418d832d089a16440518705015e131c8b284cb206902be821902f1c864104305802f264640fc29084c52071028e18d80a3015e14ac81c40af86360cd438280a3065a14ac815844d0a3e40cc8c18ed28147113418d83350b22028c4da832d05de02bc0768731098e24da057c31b0a3e131c81f40a3888602ba028c6d3102e1e2c6b487e310ba35e439189d90262114c0f1830302e6248c21980511cb603040a883b9105224cc19e405188a627640f1885d060605cc6bc86d301d6082401e84330182) (ReplayFast.packedGroup 6 0x43627e84e71a9a355c58b8d590ee2344a076c5650465014e27085cd180900de15083bf0625001e29584850bbe14cc01b8521000e08cc298810900a603b478f8df504be104a076c4cd006d028613f92ce80a7133475440378a42001c24282330a623c6c7e090b721661b4429985df1eb642d418b80ed006e14f428988a31082337c49a8e7b0b2241aa01bc0ed087208cc7e080370406480c1638ff51ab639ec02986191072227ca9d8803220a40740508579259e42ba003c485046614c4299852b0bbe0f2c086817303be204c89587fb29f208842bb81470c2a133c2658df11d1a3c747528481000d088685e853d04410c162c18793060a3aaa110c4cf09963a941108e8c83bf121408685df0a5608cc084800307d6000c0ef951d06ae062caba825f0abd077e2658d5a821b12142a881df021a033c64b82c7a52a17ac061410d890a15442ef85f30a56077c290810d058d09fe93f8d7704fe1652086d2030f6a018c086830a8bff219430645f3a95a077a1e5c52b0a420f2a2efc4850c3e18eca218673001e15546d743cb899e132c78a430d8cb60ea2179c30d05e5053e0a783ca88d742e49a943838dba0e0c23544df8efe105220fd21b09bd107620f841b083a331a2ebc1d10bbd14b63b5806688d728f453a837b14c5118e7ce8f9709863a6204dce87099e3d2201fc63b013500e601c8033007e37721a1c73f28290d062a5852885c7057c2358643114105be7c78ac3072e2f9203ec37100fa23fc17188630b5e02e4248816e8653000c334861f0d310b8e31e807d0d960dc417188ff0d920b5c19486730c3a187c1a0873727720a848b19233258604a42c3897c8683481c2bb432986e2126c03e80030aca1e0a171c07d0cb90a5624880b880fb1b2c36486630a5a000c25f84b30cce01f48798003097e0a844a4829505ae104441e812c852b0a8416b8371052a1a1c48385f280fb0dc416b80030d961b24333852d097e198c150894906520b8c2eb875500fa0d841a1953f068101f61b880030d961b2429684bf05420ca41718ee1122e1a14231807c8baf559cabe829503ae2222171c329000612fc33186670d921b2c29682a112920b5c1b880e905c6559cabe829513390b8e336837100060ca433186670a5a0b5c17185670de90b8e2a585db01d21b2c6c580af086a0b8c03143298d92000c25f852d09660dc419480e9048e19b41ec82d704c6198c33386cb054225242b385d70bcf210c48e45d784b2269c54343298e221b2400184bf09661b2c1508667065245948d888988a5b1b243e7819285af0dc4296870902c6000c2eb41db8df21aca0e6c003097e076a0b1c52d0ad60dc416481f90bce102c2068605064603a42ff89df05f204b487982d7019a058c2f9815f08b2241c90181cc8c0b1034296870906e20cdc17c45e7a71214b22ebc5c507e31fd43d583f1097e24e4164452d8b8a238432e42cf801e006437382ce836f07e40db81b888df14b404643079272064a0c0cfab030209742378306800f182c12f80068b9f15a41d445cd8b5630022e5cdf51bba0a3c6f345a98632267a2cdc2a1129211022c4c5bb2a6a166c1008589084905be903816f0aed104e7548e8f1e4242f478b8619107e209441c889f062e104c88285a92211160e42c8d4f115616b42d88a9a84e714c413944198e0e1bec20c91dc86370d8c322824b00360c6a2a3c2b328b107166c181c48a7f360c40645279b061f0a11dcd83118903563d387a3054102960fb80a501a901fe03f85cb0a12142c643412d825a15bc11d45158a021a6a181ca4b010e2b4a110cf1d062e03b436882210a25086630e83030431135e2a892ec89ab142462f442d8aae10b2268c9fd02c51316043800319a2021c001839306f62bba25dd53d1ca112d674c84cf1f391286993911a855b0ab4370449fa2d2045a24dc48b092202bc24b80b880af07c402b448983f21ea416f44878a8200bc24343af85421de42194347868e0eba243d2c900aa226a23fc7ed0e8224a2229c4530f650a2e2f4828b05223c9222bca7f153a285c54892eb14e50c067c3830111520bfc38243018602266a229c40f0ef61eaa183c3071fd906063ce86cf0301047e08f940a82ab047c0aa40a5823e0292226c11f0bad0f7e08f83de822f047c08b41a7823e069a047c11f011d02a608f80a8852b047c14a4153823e054a172c11f05c903d608f80f487c3047c1f041c1823e07020b1c11f02c50e3e08f838e8883047c3714437823e203a21ac11f0d4910ce08f86ec8343047c0d04405823e46ba201c11f0e350ee608f9116875f047c8eb43ad823e45421d5c11f21110e4608f8728868f047c39e433d823e2eca19ac11f0e490cce08f853e865b047c4c54327823e2bc218dc11f15450c4e08f8a148607047c36b42fd823e43a217ac11f14010b3608f89fe8573047c36f42b1823e242a156c11f0eb90a8e08f874a8543047c3ef42898562036a13bc2b716b509be08f87f70ef2280212cc25921821a2212cc6890a1239ba104c6c70caa28e42858c06827f2da409f420583da491209fc471027e0a820d7c0030c090656166854717b1064e08f8b5482e71efc00186f482a3078c9164149872e522a08ac7010f65043693f916e8213011424440eb868e00241a140c1a3ea40c415c40af8d5e47d432440a38c3e121a04fcf51099e))))) (q (q (q (ReplayFast.packedGroup 6 0x24c4814423184da2a646728cfd09e607c41ee8d530852091c43e8c9f2692214c118826905490c160438147050a195c6448509149d0a165d2850911e9034e71a80d3050a0a4476342ff98a61d5a17bc2930ec50bd6310800b22ca19c2163c32f066214ea013c7c70635004e009802685171f3c1634179886a05e20e9c5eb051500d6336803482c7000c0b1414983da05220e3c1c703a502a60e880a885e71a7409040d1a03e034216ec2d906d10b1e3e3844c834f069c9c2428b8bee0f8a0ecc20d03b102a60e380a88503197447f82d906cd00de2118363006d09362b08c370502093213fc0030589032e0948944810717641458003010613ec2d680ca84eb1f947ce40838bb205cc14580832a42167413f817f0fa209d406782dd094a000c16385d929be1452041c27f0bb205cc2ce828b019e0b74252817f023e0bcc3bc85d304ea020c2fd82c685e717640b9859d04fe0a2c06782dd03f205fc19984a500060bcca6f80290c1d0bce14580030b190b7687787d124090b1e0fc832d26810a2e13f85d902e61674409828b058b1de43578a572236128c25f870104de07f2145c5030b5613ec54140c38186480c05c428382fe1abc230851726b216543e787c5094a153c014845f129254ac003858684ff13ec28185010b3e29ec0018d3a8073268c17980391d5509b613f8c0d04da13f45f8426d84da1f4a13fc003147a09b460484ff0aca2fc2136c26d0a023032136c0030a0628f2129c2b304fa1ddc1504233957e2b043288ab68443024483a41fd92da2362083d5751412052c03640fd82e6548440940d78b9607f4148828d1cb9034e78d8283203900e617b8e96806b0c8c7b0402d81a600b42998034805b00e46b98e13005a3a72069c0d70f5200d401580d30d5e1aec16240d38f5212fc0698091020e215a06bc03502ca026401a81650a6a45f4191805f2a4201c408c409389ba237a01ac5670ade03f401a90bd092614c411082330232541c0cb8109040e139406b8092846715bc2d790bc8443164485e4207aa421fca01ac5c91d3a00d479642039a86463c68741fb8d621ab4357832b22d5077e38e87cb0c9611fa0eec8132ac61bd20d7c7db19d613920cfc3150f5e14241c141978fe613e20aac5f1107904ae08680872905044e42d811302563f0a089c28f040d031631d80c48123024404a410d8086334c02e8900820f0554089410180421dbc17540fb8e56146c5af40f386160abc24140e1805a18242408308816b006c36c40b38c3e5042032c0f305d218f4062806501c2092c1b080f3000602cc05a92dd015e03ec99e83451412290461484f3185503ee07980ed89222b72070d4290b5e075c0e480e7059102ce07980b2818b122c9d740b581e602d417790f3096902d631e806504960d841b2920f01e60adc05a861d05de14d43aa809b233a0bfc18886cb059a408c3d18402816b0194109863d04960d8407980b5060102ce29980b2816b019431e824b06c203cc05a8533116d02d622180f3016714bc14f407b80f64402050c2f50ce502063ad874d0b3501b614585e91e660a0c79d40158a4214ac00a8003004600f40b985510ad2159c91887ff038e01b404084ff09ce21dc546408182e632a40018099122602040508a7b1502288c3f690c3148d02862768b771a4e2c2c05985a700ea37c2040cd0509da29b2036c8c90b2e00443e894430d9900f600385e480470054003884d000e14c4290852b002a124c2488565004600f40c3927f09424c9c6a79165082a20f201ec0150006159400385310a4214ac249849100461284993886b0ad6000c2b2856d0922124c29585330a4214c492986ff22ca0b4485e883d2aea062c1ec825f0c9e02d40ee8869075238d434583ed05de1a0c42c80e105363a0c1828dd68047008c002803d094203a40028003055e1bfc8b28187134a356c7fb88590522130c2e1403da64e164a011d5631a06028200ac007002a01b41f38252802b01b429585330a4214c400380ed09261244224856b20ea47f44a280232a4200f48b289c5030e0cec07d808701ba0e340748015084e146490983fb18a6105200ac0e907520bbc00a90bf06aa56341218cf32aea062c3bf88510ca6105471a90f5010100f6224844b128a03ec0d7833b013608a408381970ce9008e295853301da124c8fe8449089612440368521000e1f442cb8023290a00f44a280fb010e03140d7833b013604141148101020e005c459403d80da03b40038023290a11242908531067600543e8856b010e27141d4873304d9008e295852101da124c8fe87d10b2e1f243eb8533128a41d42b58449092201b4298800708661a0422091f50d6e008c40d85bd007a215416e89c4807b00643e887c90fae021c3d588b322820db447f906d20d63b8c8348e4d007a3f5a076c06d000e17940b9406d8a56001c2a885690ace159407681df23ce495c3f087c92a422d3406e810d03f6342c6958d45161e34d41ff8787154e0e5c218865902661c849118915033e21f4036802f19e2214c39a8d75193907ee2758d2f1a4a2c2c6828d2d0b6248241fc81330e42078c1cb8881244624540cf950b114e121a0efc00707ce15942b385690aa2211c2828a7909d6115a076c5650ad203b429585330a6206e48ef91d902fa104416481fb0bc61f1c4a28045252a01c42f785f90769) (ReplayFast.packedGroup 6 0x26c0478c8e813700bc646847123be321c8c7856b0105023e0478567190d023e2d5918e805f11c401c8c8100ee2b540178c8718c24bac047402f98c201dc0178c8f05ae2b5401c8c81087a463c440859f114e32141049272805f01dc56a802f28b500a663080391902464c014918e80ff01fc047c56518dd01fe03b8ad50072320463092eb0ace323203bc569010e15b403f405387322e9a01cc553007100ee1cb81310f6e1144102926908764d3201cc55106ad00be45f8887087a3182014cc6107de30c43958183005e00a40e780390ada2b5201cc397007100be6308c6f005e073c27b8ad525d600e61be8c8d129a310a017cc610053500c621837d06fe32342b78ad48043167403b802f00a603a405f808702c607e4066808f0816103408a80df00520b94010803b01360c0401c84d30a661f6204dc22b053d00ee14e83850baa0352010c02901d203340fc808700760064010817b0a92109201dc7cf00520854074800323be0fac3eb87cf0f8e102c06681f90f52154c24f82bd23fa0d1a014c08723be00a43978737091215da014c40d01d203340fc8087053a0e1402982cf005200444c48221067900a60fc8cbd081a102c04381630052261c9ae809b06d600ec9ef85fd0bde051c2568227062e118a06fc08700e20dca047c077005e03a405f80cd03f2021c001829d070a167492081b7231a003c00c80df01ea0904213823525f2023a07ac3a32b360e9a06fc59d017e01dc0db802f2482000c074805323be0b3c079833a817f01dc01780e90b3a0b243fb86b1017e0b5c08292410372524c8658757260e03d406f83a301ca1bba06fc0df06dd045603b802f23be2eec5de410580ee167401780bf020a045416b8531053d0456074829d070a0b2408a85d705ae1ac4029811b01d20a741c281fd0591046e3fb829f05a6415c62984e50865045638483f0820b01dc017840d0b3a02fc07482c9053a0e140fa83a881bf0ac414e83850486045205fc077005e477c0b840538ba6014c2e985250c1d014e3bc82c90a46446a017c59d00ee00bc06f85ab020a014c1648bdf147207c40bf84bf0dfe17fc265828304d62fec05f86650cd222b205fc56d157a2f7c3f3817f023604a405f84490396074c456411b82362f7a094c26d17be2af41768149028a220208dc3f71749041601782c9240e01da06fc02f00ee167451f80df020a32a460741058a1615945f940df8b1600be001802f01be302c2808c0e81bf00bc03b85ab01bd040e00183ea81bf000c1f58003180e07e43d49153054d02fe0bf826d0292220443f88a711d20c2493f92f30f3626f497b8bbc805f000c2b2802f181e13f45f9402f80ee159c136859d0aca021c001818d0b4a02fc1198195072e037c2a8817f02060524440882b114e23cc08281ad17d22fbc08d81330e42119c93990e3269a00bc88492d7220904160a48881114e19445fe846708f2150206fc27f17d502fe2b28003017e2fac27e8c02817f159c1368565010e000c2a8810501be2adc27e80be81bf037c5f484fd17f904160018bd909fa2f82081c1f907b206d409481ba81bf1c840f68397047a4ed408183d90b6d01de03b883701be000c2b281050b622cc427e8b28820b01dc41b80df0aca021c0018b35181e2b0c5f285a70fe2078c60282850ffa09b4390816f0b1e4ed40cc8da481bf01dc41b819d00ee20dc2d882850ace28fc136856917ca11ac561816f0fda04cc06f804b032204120cecb270ad22a7c2b382a504da15949758b2881bf037c23341058266106c0f281c5110a05242b3826c80ef0c1415f80770b3a180c08282c90fee2f7c3bc8965131a0ce44b6911b04da1c9c15086e903bd05c62b685fe820b021c55e81e30006301c5ef8ba52a3e47dc05b869309d62204442887f17ea229c433882f109e0a64133831102e206240ce8bd5020604141348bbd17621c5c00b8637045e0c4c1368309002a14ea189c7790fea15545028bfb0bce49d45e443118006301c8fb8881114e021c55e90f50612263413643098a1e145c9398bfa80ef1fe42ce91e700ed0b1600180bf0aba2f8213fc651180501de2ce83050b4e1594164807704fe28bc5ec84f3058a2f6a13fc56904fe2adc27f8a0c84ff01dc2a8856704da09fc51a92eb146109fe27f827f122501de5f58a370ad22aec03b85670aa22f741368bf908ce0fd45d14305857e2cbc92b8565165213fc50d42bf8b5a0afc2808b30857f000c2818a1a854b154459542858aa22ffa118d20927ba47ea10dcba5043628a40018501174d086e2818ba48413143c2e941f58e12446c49c84a08387021c2b48a710ada13fc68441bd92de16020a3c44520e102ee37091a30f5e06f42b0405787360e841b88569010e051c02b8285060a02ec0e18a4b149e4ad452141c38a1232244958c40817713545224057823a07dc92e839b06e215a40438231054a015c3f681c3110223cc23680bb0f6e195c1048ca5048e086a0e1d13508560f7453440bb8fda298452c8a2d226a07d427783dd0cae21f452f93b510de091c3de87c114a248a413481c3057d015e152823108da0e6c1b88569010e14240f892b110fa214c1848cc91792338402b82470f82324c05d91f086131c8c02b893119490a961cd8569010e11b4498825884630e6c1d08569010e08c468d850914e908c623683710462)) (q (ReplayFast.packedGroup 6 0x15940d7c569035b000c04c41a18922023203ec56900f9067600184bf03f903e607c8ccb069d0666157822c832b02eca3d41918ac2021c16480bb8ac21af434d83710306064405d80e90ad217ac30f800304b247d42ab80c28323000c0c18a6d01d21c0c2818d08830706442b08087030606542818d40832b06441ca8114832315a42b0418394620e54540409d813a45820c0c5511a6d05ee2aa846882e3159c0b94061a3ea01820b5c1f707560e3a0b1c0832325056e001815389fa00a2038c08700e23cc20a4c3d9023643aa08bc271022d050e1ba8c6c827b1fa497c413988120c32027c0cd009d0436139828681ab5634704406780ce14b41a640b58bea4ada050c61f0ce50246476888111e6114203fc7fb00fe44aa047c57105da141c2b0402f805e19d2035c1cf03a201aa032c0190022024201bc13917b5009e26280f4803f00241d4401b88da006c31e801f000612fc0b891e90d5604f200fc01b0c7a11b401385db003e07249e98a0f0286478c2bb4027800612fc49c86c90325007e0328425004e1ecc3fb86f90f5a006c23691a30c3e1b2400f8037015e0ebc258403788da468c30f862121b2234c419811a804f006c23691a30c3e1b24013840501e1009e00d801f08da468c36487f700ca00dc207800301d218843e7802718a6023c0a983450bc20ee4100408f88da465c31e87390aae469a01bc7f70ef61d5c0b182ab0a960f5c1b180b5006d019600d846d2346187c36486e100ca0bfc9a284b080cb1fdc00d846d2346187c36486e12636035404780af0f6a120c901873702f1007e00d863d000611b408691df0dc2468c2ed861f247e241c00f806503ee109486484b080cb187c310800308da02643b4810a803f18f4507807d00c9006e00184bf0d920c1c001846d0036028430f80b90afa0ca4364801f02d612fc0a487f702b6264c2ab851c82b7006c050861f01721d1c23686c9003e05ac29d801b0142187c05c846d0d92000c00f816b0dc20ec40ad816304fa03a478784b082b71b2400f84050036028430f832908da1b2400184bf0292007c2f5862115ba02e40ad800308da15f43fb817b08460bacaae83bb041e04b20bdd19f037d028623686730c761fdc05087790dc21b2400d8003097e0524178801505e615a40ee416b8fee187409e87a30141007e139801e827b000c25f89390545007e23681cd0dc21ecc3fb86610036000c29580b90762007a00dc01508da000c0bd86c9097e068437087f7027a0604330801b030612c200dc18108da000c00d817b0df204f436484bf034205ac0eb84e5057612c20b5c5bf27b1006e0bd818105561fdc330813d000611b400d936b234211b43648003097e06840bd8181027a1fdc33082ab00364dac38780c50c7611b4001920d0a5e013425f83a9074e03ac16d81c103a247cc444401b82d6155c31d85c5003636ba0c0c13d0b7e06020c1d34511060c9a0c0c13d0a5e11b4001920d0d9212fc0d084050c724924026817b0302058c18c80e90b7214bc370851f0616116c86a827d267e006419392db12ae0e9a0c0c46d0d92000c25f81a1080a18e4924852f0f4a167490686e106e20e94186873706b205ac0c08dfd09fe22e20c0c28b268a4ada09ec17b08da1b2400184bf03421b840a487f70f56314c3d98779030204f419789c2827b1b24001846d027a18ec29d854310324ada09ec46d02e604f40ee41818ad2178c1d381c9071105ee23686c9000612fc0d086e102921fdc30e821904de18ec17887170d9211b43708003097e086431d861d083e173c0b9417192c647a20b1c409055505262fb85fd0bde0e448cb401b80360f820a3c82b114e23cc02ac0df241601543f3841b105a150432c87210c1643e431886eb1196202440288c10ece23343518526828b08c42bf857b245d05063af88008253101c8b8412794ba337208dc1270ef6022a08ac1030bfd043625f85c503e9041610c875323d101861228061035d03e6552831f153d03d61648be101f2159c2b280f481f3301c07c91ef0042464a07cc48901f209b42b383ea81f32fbc162855107d503d61368bef0aa20b1206fc1ed0b324ac206dc05b0592179473087cb017e11b402d809902d2483456d80d5140e099406d8289001a0ad410792190c0d02fe02d82c9017e016c2368e61013205a40218a07241a056406f86af01a9037e2368e6100b6483456d809902561f2c90c83830d9a1ffc2848314817f44a4730405b9cc211b4001876500b602fc0cb40d581e2021425840bf8ace39843b280be80b75484730827715b6000c060805b0302083c27e8ba680b7398402d932b023102fe043805b00062b6c2b880bf15b6060413686511ae102fe043854b041e0eda02dc0bf010e2b6c730846d021a010c06a925729ae17e402d81410f8e0cfc8f385c10502093206ac0d515b502fe56d80bf01ab021c47f40bf810e11b42bb8e6110c609dc103409bab22162429d408f8fb602ba03fc003097e1d3c259407b87da0a4407c407785de08e2029d0d9084d00e66a283971a1500be1c5825d04b637ca014c029005e15ac03b8ad500a63232017c07f06ad00a6014802f0b7e00e4abc8a4c8073159427f8c6e805f323c2b38c8d0fc61594646807715aa00bc0f18039190231bc5d3812300f500a6017818d190e16b4014402f98c201dc300802f191a) (q (ReplayFast.packedGroup 6 0xe42338055123e49cc03a850f007649fc16a927919ed012e5be80b70051010e0f48d3e806300b401882ef0086012c04480b10a620d22058c2ef0062010c02585330113016c06b810d016211f405f80891f5d02fe147828d1e0902c602d80d701ba4f34a61880a81130a4c2638e9c809700b401880b1011209cc1a48533279a016c025823f1be9012e263805b1c4e093c02540898162022412d804a8113010c02d907523fa069c23880bf01123aa40cd8fc10a724f3205fc02d099e09cc1a484c721c102c6018802d02b6016c06e82ef016212ec25a84cf1fb638b4a3e40b19bca3a6475794c11dcd010e016803100b6010c477804b80b61e7c00180290a022e92021c02d0062016c072827900b6021c00182df03fe087402d90752afa15ac013402d805a010c04394da805b016c0258043006241d48fe81a7010e000c17780b1074e1cec016876101ae044c0f9848101ea54642478fe329d23e9a058c05b0096035c02188fb022607cc240805b00060b7c0ff94d2811f15940c3404b8096010c3b08087074d012e018805b20ea47f40d3808f018e016c0258ff70435012e238800300520dc402d86c30d8a00d405883710096269410d404b826211c40f182f703360544025882b2882317a058c05b010e037447a8303134a066c8c78aca811f016c021879f000600a40438c410a0e536c61d40438062016c83a91fd034e021c001834b05be138c0ff80b10086023c2a3916f009e0aa49d3404380b60b7c0ff800301ba20f42a3916f055203dc08980d70902538c07a848f1fc63e9c9f080428163016c0439075006247f42718003016220f42a3916f05521d2488940b180b60b7c0ff808720ea00c48fe84e3011e151c8b782a9030d023e02d82df03fe03a431b81868063016c83a91fd034e000c05f90d900620e741aa87db2a3a0f3c41e87350052023c24580b10a022bda058c83d006a1b0c72e8fa704be086a047c12101f6048c01a403181c6016c83a80bf21b23b848fe81a70006152c3ed873504a20b641b186f1016203ec047812103aa012401840b18fd2016c3ed87350c8e47f400180b10916154c09e8719013a0d4c40088ad086d038e05f80e18ad64372063c05b0f3d02fe02d80e90e6a152c07491f5107a061a027c05b00833fdc26789a4804f000c07a805b010e2ba427885070b463cc42f3401d809e016c0438003003a45942a591b11a0243640638483001202fc24c873515d2009c1a1401d809e007400488f0803b007411590f300b6013c04380dd01d20be414e893d0082038200ec04f003a000c00b840901d245941239113084d032602d82de809f021c027800900164c648b2801f001e4ccc064404fa66a007407190f3066e08ac02740e380b641d4190809722ca013e0718adc804f010430d401d80b6042483a91fd009e0c8411180e703f2105400e923906820d9a00ec05b0446039c0f08c970222021c00183d9042604642ce80e9003a098c2f387ef0bba464c45a884f0256120c13382970d22009a095c0870bce000c3a186a7098a0e043a24119a2ca03c2088c2e902130024027c05b01d241d402740e180b63b747248fd501c24172082cc4109ea30f2071c05b01d21cd4043800304390106020844315b90106221805b010e002400f822521ca089c92a80e905be003c2f5873503f20104064809f0ad6038c0bd91f481c7000c23940c980b60b7c0fc808707461cbc20b87f508a6101401291e102e102a6064836a8127016c0fc934123fa0cd202fc3f5016e0a6a02ec1db0e16495202dc765010e016c217809300ba1ea4191800315ba35c49e6825d07d5016e191805d00b6017c04380e30f5244dc02e805b0e1a1bf42c287f2812714c4084805b00ba0c8c02fc119040d01762b3805b80ba005402f80930f520c8c26b805a80bf1ea40c880a880bb005402e8add0f52064202ec0870f520054191805b00be535c02e8065020a06ec0604105819e021ca8e898322de0a0447f865d0a9a0b72060c087076d017600a832300b6017c3d480870006535c02e81528127024c054c01515b9024e3d4808f810e000c047405d8fba11ec3134043a2b63312020c149011500d601a8615211900d60a69078805706b40b281690256010c001932b265244a404a8a070bda01641708003111202a499f80ea803706dc001801b012606d40cf401b8056006c17081ac8057000c44e8093003604ac13b9507017603a415781ba8037024c9bb8495006a1b8401580bb003610fc4be820e803706b401592170222119401a86e1000612fc31e8105238e017404a804126ee024c05d801b02ae0ec40da806782e602bc06c816b02fe12b2015c1b502e61abc26c849526ee000ca02802b038a03041398cf3046e019c10782870b6a111a0e2c42d0359044601a86e1000615f41d89377035a06d425f883d05f609ec13e843f0d9609cc0b9830b280a47d4a97800f257e04442114093835a05a404941c1a27e05ca049c093036a21340b941bf81b203a2049c1b502e606fc0d681c1008a010c0728a090126071417e933f078215141588414838b06b406185f5267e09920e0c00327b506fe0df81ad03822824072854b257e06d40b9809304ca05fc07981c6838306fc001850c837f06d400181730d5e03045048043280906de01a81b6837708dc23d818a836f06d43fd8894836b) (ReplayFast.packedGroup 6 0x404385a90aed00960008009005a03a4012839d048e120c1388cc3075900860d29237195e158c9734001800200842488add0002008424585e5018e15ac0178036804300840148001018e000c3108c51007e0222010c02900b600040018021018e03740138459014605dc5fb852b0799009e0148003018e021c01386a100f60122013c0c70052000c0008121004e00940708088804f00a4000800302421d34029806f004d014e014805b0042014c29783cc80a700a402d805300ba095412d8f2280bb0b0c6fc405380b638b4014883b018e052c6e084b88053031c0b98029003a0f64000800302421d3401080c700a6017422a802503260aa4202877b22de084202ec00100060ddc058861f005204843a6802100ba0094202405d80b6393423e905a80a700040018377016200a4090875b019603140128193078a047c20a83c3251e014a014c003018e017402f802901960f52014c07300ba000c063805b00ee024c01483430a0e4d0407f409380e6017c00180c707ee032c9fd407780b60dcc077407380be0174001802100b6031c033904920a611dc03b405f80ba0004001802100b6031c051807300be019c829904708fa01de01c84550d22080a039c05d0042016c13980c71c9a0b9c82d847d0405017e0008003007e188431d80930fd2022a02ec0010006048402d89df04e6031c3c487b321d61dec02e80a3007e188403b851f00be03ec0c681f922a61a5202fc05b00ce411c23e883480bb09cc0019437018e03f2024c003017a534a017c08700060bb43d08570804316740008021092203c2010c0010b3a008430f80f08043000400180c7007e513407e400180e611b404380c7005e017455e8049165e078c5d2800301ea016c06e951f17be1fc49bc8885105e02dc010869300be3b9c78f8001034501ce01780c702050176001802f0a0203d201bc00301ea021c13682ed09ea00dc55c404980b607e4073802f018e000c067833a805f00bc019c1f9019100be0638003005e00cc024802900ba436403083d10702041202ec099009200bc02d812d210602a402e8073027d02a604c8049005e03a409690830066090c00e841501aa253416c81cf0a524a8c3e2821681330124060802e809300cc02d802f0092017400e854b05a1017601a826100cd0126019820d005e031c024805d0e5e0264045811b0d661064074409980b6420c5b48073a0ea253202ec0870bce4364030809902550126017804907b2016c043865d11fe03e483a83e901520b643e64033805e016c0438e09003a059c01983b70cba23fc07c8dc707d21f32024c0c7010e000c1db814f05da15c407c807303de05ba019c02f00b6382400e8167010e01740458073027e0e4c1c08dc712d22d6461c402f8066016c05f80d7005e00748b2805d218e012404580ef027e126486c87db0c8e1cbc16c941d121e18947e7402f81ae038c13a825f20de016c267802e81ab016c00180d481af02fc02d80030052035c07284752a3a0b42072c033000615ac01c40d7800603dc01440bf8066016c704801d00ba459402480e50ad603ba019c0d70066038c05f86c30cd502fe06b805b1c12459426084c720dd00ce06b805b1c12459405f80e5000600a40848033070e41ba084c05b01ae38248b280030052039472882931bc900ce001802900b638248b284c101ca0ef406e80331b920e1c7ed40e5803a4f5a06bc0e501ae03de00e854b06f1039606b80c7000600a4072906f0ca6140464440e5800600a48b286c3291d038e02d8e4f0d86394206bc05b002a1c4c02d84c9005d032e0129520817f016c024800708e902f6001951301e9022604380030112548435040b18006277c01f867681330e4c1bd808705821312044c00301ba2fdca90807b87264fea03ac05b19e611dcaba4037872e00da037c05b18d500060008df4805700ac02d809880574ddc0b6802b0ad2065c02d850d07cd019e72e84cf1bcd015600184bf060d01461f6807b1375012e3c2943e807700ec54140438fee1abc2028569225609cc370845301d207dc3da80d907be30b4033403b8006010c2b3803a808707c405d8431110220ac5f98003007615a458980752416060201dca830a06350a01cc2c91a1600e469f803b00861c5463790bb2325010e02d803903f2061201cc0391a8e16fc01c8d470ff2479c53f85671a8a010c5be8d0b007215a40ca8929110223cc453882b10fa2c3c0f3803b1a7605d4926841b0aa234d40998659123e037c9058511105a14fc03780bd112d00e66858043007215a458740439a1615a458781ed007634ec8ef8d470ace065424e80288077010c2b38d0b008600ec6a391df16fa1fe40288b0f0aa234d46a2891f026e32c201dc0510086154469a803b00aa159c025405580a22c3c01c8d0a80a315a4021404ba4b20f646a287e3161e07ac4f889f51a160654a1384671102221c03a8146808700ec2818d3e807729fc685803b1a8e495c021403b94fe021c587805b007216ec01d80cb196100ee0438b0f0fce0fcc92d888111e600ec2a885671a6a01446a240439a7e16e43bc8d0b00860f644578183010618fa021cd0b0077058c69f403983da1f9c3c4878721ae221445d8b7d00862df4025956d0f120f940f687e70f0e435c43e886f110223cc43388a71056221c4f889f50aa216cc69a85671a8a)))) (q (q (ReplayFast.packedGroup 6 0xdc12b84652a0e0122014c63d21ce1884008804e803700a4022859115ba16440da81b7003602ec09781b7017613ec2c881b7036a006c6448395174900a604a8059005206bc0e0400180020f6a011c0230119007627f84e70039015e0da818680ab0b8c86c403580ce00d4827908b013e0ff48434039807231b4281800280a7005405c404380aa2362009c01302e500f6357807e805700ac17a4017a1b20182009c1b50c8100060098001080e0e6c2b4893102e5000600081f7002615bc0d483a51b9e15a40df81728027004c2b481730ff61d848954013802600042b48173073603a42dd80f2802704740d88d170ad205cc00084af023a12dc0d880130ad207dc2fe86e109a222542ab92030355004e2b481730d5e04740d884e4800304740dc80010026067403b4013800215a42068012800315a400b8057081a000200bc273002e15a42b78411232e0e94629813b008605ca00bc11d03ee3e22000c053023a06e40fb81b302fa10441d087eb0736107425e80010386140c00b4001837200241ec817d09520dc42158001110a21f445d91b30079014e08e81b903ee06cc0be841107421fac1cd841d00120f6425e84a906e21ee4215800110fa020c01ec86f1a8231b464d8cf51a72337435882470eda47b43918d290476099c26d82bd21b233ca009c07700a60cc408e805703ee04a40c783a10fd60e6c00483710b2212f401e87b90aae10ac000878d1102229c02e80130a76143c09a8cdd0b42336a02ec015024900f622a80d30332356c5ec918f17d9004e03b81f7002612f408e84a90b22057402980570252063c1d087eb073600241b8855700d61ee43c6842b1102219c03780e9007a08bc93a824700b901be8bc80a480d704740fb81b3031e115406980e9055e0acc8b780a5016a01aa029c07700ae07dc09483a107360dc40c7811d01d2091c029941513c614dc02e806f13321c8c3b68351059603ac374809080ef04740fb9201023a06e203ac56d00ea01cc24d4075804601d423780f080eb52b4135803395ba0bb4281803280e709cc0d0403b807623442678e6a80e314cc0b0403b89922342000c001007501be0008a6680d70c74035405f8002205202ec001024d016e000809a80a700048cd404f863a0202024c0010f0500fe18e810e807b000444440398002042a01bc0010dfd00ce00083c8806300048d3402f800201e2016c31d122d00a600093da804b000416440218002080200ec0011491005e0008a6c8007291c000c033002e000402d80031c0e122c2f280210e9200748fe80c701e2444c25881871e864ae40aa40218016000200bc0170002021c3ac932f00424eea00bc05b20ea000400b800900620c640128097003a47f4063800301d210540a08751022e4ae424187d1084e43644e2802e804b031c00b80250052008c016402980b6000400b80090062152c1068319003a47f401486290c8e137a016c0010012016c018808720ea0e9c1ae8c9504924584295803c804b00040438017001200c406385a90aee00940118028804b1214000808700b60e9c83a8fe7004a1eec0008017001200fa012c001002e0024314805b00620c6483a927706de1f5c1e382a9230a005c000801d00b641d4004803106320dbc3e791fd2571005e000808707520074045802d004a15ac00b402d882e00760248039000200748b2800b01c200a200ec01d009200840168037018e000c41e856b06ad012600e802110aa000201cc02d003a008401b8001010e000c07483a9084e033435a87d10d72087a01bc05b20ea000404380030a8e03a4ac683a3061a1f3c3e2877506de040412940218042000200ec02d00b641d40008087000603a490f840f019a201c18c803722de1ed401c83a7003a06f430f9112803b00dc2a580e9005a00748b787b5007f031c001804f067500e60168001243e03a42078331063200dc8b7854b0f6a00e43d283ac8073016c83a80c70002021c629836f29b605ca01bc00101d200b420780cd243e1e2404382bd006e0e9c1ae840500b6000407480cd057a021c00e832f217a0bbc0638aa907b20dc4001803f08da00e432580b3091647d49e28187071a52a49da82370e3e123201fc01d007a4584017403d80025484ac8803d058d00e601c85e5090a03c201cc023013a00a201bc00101d20334016921f057a103c00e80c7073a091c86c856b005f000c00b8075068500b602d91fd0002021c3bd827301d21b9487581390d760acc15b801d018e00043b0805b00060ceca3281868053016c06d8499002f000c00b8038804b016c03384810069005e00b868f007d005e0168029004a005c0008371010e2c4c01785671a9216cc2a891e71a6e1f2401b403f802e159c2758029002e00041b8805b010e3cc439a8b0b1a5a1a7c0f688e30ca62f9a01bd521089e037a016c025005a00bc014800106e2021c2758b0b1a4e07b424e8c66805f13ac697402d802e01c40004029802e000427580711a09009e1988da2804b495c00bc01702e50086004802c802f00041b8805b010e4d045548501161a34245bd87f11a32221443f882f10f6213c0148401002e350c0a181451a720d7c31a80b704ce008200bc4010a0234243f8802f080214040018025002e0aa41058026805f016c9a0800107a6263442a402988ba31b2013c00300020484004802d064a) (ReplayFast.packedGroup 5 0x3d0c04282cd06c60d1a002c005000e05cc00d80010ad20032003c011000a00240008007001607ec7048565006d0046002866d01da01242b9865c801b04b401784ba80171b343ff8186800b0014000800d01d21ac4787868500161f1c00885690002061a008c64d075100360fd80e9001a0ea41d187fb0e5e034450284350efa00b4993400d800200341d28575030d003607482b500020d7400587b1064d002e2e881868013002c00493ec801700048b2800b26ee188405c81fb0052023c8d1400ba2ca001c05c809d0932459400380b903f6188c0b9400780ae0006003800d00024fb400980110032029c055822921ce17ac005826500c9002e004815922ca02e400591408027001c00093ed00124a74006916522d612ac2fa85ed0f0208a498b8899001e092c00982730052005c07583630599005e0049165002e4d8c2748420802f012456e40138bea17b4114800f22ca002444c914126520564005c703009205cc1bc849906420152000c00d000e01d435780010016541c00f80e923ea155c031400180ea006c357800d000e459405c801700261f2c99394ad2a0e236407482cf23ea090c2349591275e057c36d80470042008c01380010065009e45984150b8e017c01a4023a3ea090c9d7855700b500868fa801704864ebc8b282dd044e43942f68011095a016c973818903b24d1a009c029005500360039165000a17c48b79031259e01d426e81890036003415780b8801b002401e83270751001e0228013000e00146c38075295a010408a400780260114aba818b001a01d4a56811504be03a48fa8007279900360098045001a0b443968036801b004c41e80e90ee600343fb80211046008c1d9932e804703a4381802302e50086009883d01d21c0c00681730ee61fdc25380270045004e0098273004220f43648031009605cc02184a727820ab2025c04d0062004c33683a70ae6012a026c0310042004c41e80e90d9609cc0688043009701cc0b94043a6c613a441140318042004c41e80e90d921b2c03a91f50906036431b806306b61cdc0bc8425064e001c01880f08043004c00285f122de4b3c03a84dd007a18ec0508189064e03141d483a7084a012c010803f8bc203c2009c04500e2004c05680050be245bc8188075000e18ec05c804d0186005c1cf815e802701c41399575141201440368107061e004c03a803f022a47ac12d80af000e56443b48237050e472c345403f802601d407491f50c6e01a42a88dae80271b245049575107a013c03e8565002633cc23b80bb008600fc20a404f941205cc01b849104b64f32022c01b092e006c03a80050b22006c03a8a09036a)) (q (ReplayFast.packedGroup 2 0x1600080388007000400e8005000613b46334005800a01cc0008006800b00040028007a64e1f2c0c385d101d100160008005000e006c029400780ae0a52002c63d03f600140048001000e19a433688bd00e209cc1a281870ffe156415082b906c61ce2003c17304e60054002800900e20d1401f87ff2462) (q (ReplayFast.packedGroup 1 0x12c2000c00300ea0004a5680048003000c03a8001007215a4001800700ea006c000802f01d247d401d800300ea510c169800f0ab636ba003c00300ea) (ReplayFast.packedGroup 0 0x128001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33856 : (runProg 6 (evenMask 217) (s33856,get4 s33856 0) p33856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3316 u96 96),Z7425,(R u1 Z3 1)⟩,⟨(R Z810 u96 96),Z4674,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1520,(R Z5303 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6744,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z165,Z3616,Z7704,Z165⟩,⟨Z1081,Z4866,Z1081,Z1081⟩,⟨(R u40 Z1837 40),(R Z5405 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2738 113),(R Z6883 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1297,(R Z5007 u96 96),Z1297,Z1297⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5706,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u106 Z2997 106),(R Z6997 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4274 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1402,Z5168,Z1402,Z1402⟩,⟨Z2319,(R Z6064 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7199,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R Z7488 u118 118),(R u65 Z28 65)⟩,⟨Z889,(R Z4757 u96 96),Z889,Z889⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5326 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2571 113),Z6764,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7764 u118 118),(R u1 Z201 1)⟩,⟨Z1142,(R Z4905 u86 86),Z1142,Z1142⟩,⟨Z1887,(R Z5510 u96 96),Z1887,Z1887⟩,⟨(R u63 Z2815 63),(R Z6909 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4010,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1319,Z5054,Z1319,Z1319⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5751 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3024 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,Z4346,Z695,Z695⟩,⟨Z1436,(R (R Z5202 u84 84) u86 86),Z1436,Z1436⟩,⟨Z2351,(R Z6226 u118 118),Z2351,Z2351⟩,⟨Z3203,Z7238,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7628 u118 118),(R u65 Z63 65)⟩,⟨Z960,(R Z4785 u86 86),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6815,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4935 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1933 38),Z5582,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2870,(R Z6935 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z555 79),Z4102,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1336,(R Z5080 u86 86),Z1336,Z1336⟩,⟨(R Z2214 u44 44),Z5784,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,Z7098,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z731 15),Z4450,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1481,(R Z5234 u84 84),Z1481,Z1481⟩,⟨(R u106 Z2387 106),Z6482,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3241 63),(R Z7288 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,Z7651,(R u65 Z126 65)⟩,⟨Z990,Z4834,Z990,Z990⟩,⟨Z1809,(R (R Z5370 u86 86) u96 96),Z1809,Z1809⟩,⟨Z2673,Z6839,Z2673,Z2673⟩⟩,⟨⟨(R u40 Z366 40),Z3830,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1273,(R Z4968 u96 96),Z1273,Z1273⟩,⟨(R Z2025 u104 104),Z5628,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6974 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4214 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1381,Z5130,Z1381,Z1381⟩,⟨(R u108 Z2277 108),Z5869,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3117 108),Z7175,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z758,(R Z4538 u96 96),Z758,Z758⟩,⟨Z1504,(R (R Z5265 u84 84) u96 96),Z1504,Z1504⟩,⟨(R u108 Z2493 108),(R Z6716 u70 70),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,Z7350,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7434,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4714,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1533,(R Z5308 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2542 49),Z6748,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z174,Z3620,(R Z7728 u118 118),Z174⟩,⟨Z1085,Z4879,Z1085,Z1085⟩,⟨Z1848,(R Z5413 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2745 113),(R Z6890 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1301,(R Z5011 u96 96),Z1301,Z1301⟩,⟨(R u40 Z2048 40),(R Z5713 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3003 106),(R Z7006 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4294 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨Z2330,(R (R Z6094 u70 70) u118 118),Z2330,Z2330⟩,⟨Z3177,Z7216,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7577,(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4768 u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1627 u24 24),(R Z5330 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2593 u118 118),Z6775,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R Z7774 u118 118),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4917,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1919 u102 102),(R Z5540 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2829,(R (R Z6915 u70 70) u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u106 Z504 106),Z4042,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1323,(R Z5063 u84 84),Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z5764,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3045 127),Z7041,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z707,Z4370,Z707,Z707⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5206 u84 84) u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2358,Z6254,Z2358,Z2358⟩,⟨Z3219,Z7247,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,Z7634,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4791 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z1752 106),(R (R Z5352 u86 86) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6819,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4940 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5594,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u88 Z2892 88),(R Z6943 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z567,(R Z4126 u86 86),Z567,Z567⟩,⟨Z1340,(R Z5086 u86 86),Z1340,Z1340⟩,⟨(R u108 Z2225 108),Z5788,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3097 u44 44),(R Z7116 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4470 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1491,(R Z5243 u84 84),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6558,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7296,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,Z7682,(R u65 Z130 65)⟩,⟨Z1025,Z4845,Z1025,Z1025⟩,⟨Z1815,(R Z5376 u86 86),Z1815,Z1815⟩,⟨Z2685,Z6845,Z2685,Z2685⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1285,Z4981,Z1285,Z1285⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5655 u96 96),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2965,(R Z6981 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u108 Z609 108),(R Z4246 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5966,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3126 63),Z7179,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4550 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1508,(R Z5271 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R Z6721 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7359,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z7444,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5312 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),Z6753,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,(R Z7732 u118 118),(R Z188 u84 84)⟩,⟨Z1095,Z4891,Z1095,Z1095⟩,⟨(R u108 Z1858 108),(R Z5417 u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2768,(R Z6900 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨Z1305,Z5019,Z1305,Z1305⟩,⟨Z2095,(R Z5728 u96 96),Z2095,Z2095⟩,⟨(R u106 Z3007 106),(R Z7013 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z678,(R Z4306 u86 86),Z678,Z678⟩,⟨Z1410,Z5192,Z1410,Z1410⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨Z3190,Z7227,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7587,(R u1 Z38 1)⟩,⟨Z922,(R Z4774 u84 84),Z922,Z922⟩,⟨(R Z1631 u24 24),(R Z5337 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6782,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3756,(R Z7815 u118 118),Z261⟩,⟨(R u88 Z1158 88),(R Z4923 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5548,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2841 127),(R Z6921 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4058 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1327,(R Z5070 u84 84),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5774,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3056 127),Z7050,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4406,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1455,(R Z5218 u84 84),Z1455,Z1455⟩,⟨(R u38 Z2368 38),(R Z6286 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3227 u118 118),Z7256,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z7640,(R u1 Z89 1)⟩,⟨Z973,Z4800,Z973,Z973⟩,⟨Z1770,(R Z5360 u86 86),Z1770,Z1770⟩,⟨Z2664,(R Z6827 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1242,(R Z4947 u86 86),Z1242,Z1242⟩,⟨(R u38 Z1941 38),(R Z5605 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),(R Z6960 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z590 u44 44),Z4186,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1364,Z5103,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5832,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7126 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z748 79),Z4494,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1495,(R (R Z5247 u84 84) u96 96),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6566,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7321,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z149,Z3591,(R Z7687 u118 118),Z149⟩,⟨Z1063,(R Z4855 u96 96),Z1063,Z1063⟩,⟨Z1821,(R Z5380 u86 86),Z1821,Z1821⟩,⟨(R Z2696 u84 84),(R Z6854 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1289,Z4989,Z1289,Z1289⟩,⟨(R u40 Z2036 40),(R Z5662 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2980,(R Z6986 u70 70),Z2980,Z2980⟩⟩,⟨⟨Z618,(R Z4258 u86 86),Z618,Z618⟩,⟨Z1394,(R Z5145 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2285 108),Z5990,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3139 63),Z7187,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4577,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1512,(R Z5275 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6727 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z7375 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z7459 u118 118),(R u65 Z24 65)⟩,⟨Z879,Z4749,Z879,Z879⟩,⟨Z1553,(R (R Z5316 u86 86) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6760,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3649,Z7738,(R Z192 u84 84)⟩,⟨(R Z1100 u24 24),Z4899,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1867 u104 104),Z5465,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2806,(R Z6905 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,⟨Z1315,Z5034,Z1315,Z1315⟩,⟨(R u106 Z2115 106),(R Z5747 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3011 106),(R Z7031 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z690,Z4322,Z690,Z690⟩,⟨Z1414,(R (R Z5196 u84 84) u86 86),Z1414,Z1414⟩,⟨Z2345,Z6186,Z2345,Z2345⟩,⟨Z3197,Z7234,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7595 u118 118),(R u1 Z42 1)⟩,⟨Z934,(R Z4780 u84 84),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5341 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6806,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z268,Z3761,(R Z7852 u118 118),Z268⟩,⟨Z1171,(R Z4929 u84 84),Z1171,Z1171⟩,⟨(R u38 Z1929 38),Z5563,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2850 127),(R Z6929 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4074,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1331,(R Z5075 u86 86),Z1331,Z1331⟩,⟨(R u106 Z2180 106),Z5779,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3068,Z7065,Z3068,Z3068⟩⟩,⟨⟨(R Z722 u70 70),(R Z4426 u96 96),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1471,(R Z5229 u84 84),Z1471,Z1471⟩,⟨(R u106 Z2380 106),(R Z6342 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),Z7264,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,Z7644,(R u65 Z115 65)⟩,⟨Z980,Z4826,Z980,Z980⟩,⟨Z1796,(R (R Z5365 u86 86) u96 96),Z1796,Z1796⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1262,(R Z4951 u86 86),Z1262,Z1262⟩,⟨Z1977,Z5611,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6970 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z599,(R (R Z4209 u84 84) u96 96),Z599,Z599⟩,⟨Z1371,(R Z5116 u96 96),Z1371,Z1371⟩,⟨(R u108 Z2273 108),Z5836,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3113 108),Z7144,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4522 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1500,(R (R Z5258 u84 84) u96 96),Z1500,Z1500⟩,⟨Z2454,(R Z6710 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z7340,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z160,Z3601,Z7694,Z160⟩,⟨(R Z1071 u86 86),Z4860,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1828,(R Z5394 u86 86),Z1828,Z1828⟩,⟨Z2700,Z6878,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,Z5000,Z1293,Z1293⟩,⟨(R u40 Z2040 40),Z5671,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2991 u42 42),(R Z6991 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4266 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1398,Z5152,Z1398,Z1398⟩,⟨Z2295,(R Z6040 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7192,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4634,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1516,(R Z5298 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6731,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7397 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7430,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4686,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1525,(R Z5304 u84 84),Z1525,Z1525⟩,⟨(R u113 Z2538 113),Z6745,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z166,Z3617,Z7708,Z166⟩,⟨Z1082,Z4867,Z1082,Z1082⟩,⟨(R Z1842 u44 44),(R Z5407 u86 86),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2739 113),(R Z6884 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨Z1298,(R Z5008 u96 96),Z1298,Z1298⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5707,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2998,(R Z6998 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z657 79),(R Z4276 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1403,Z5169,Z1403,Z1403⟩,⟨Z2326,(R Z6087 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z7200 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7567,(R u65 Z29 65)⟩,⟨Z910,Z4758,Z910,Z910⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5327 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6767,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3706,(R Z7766 u118 118),(R u1 Z206 1)⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z1911,(R Z5521 u96 96),Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R Z6911 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4018,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1320,(R (R Z5057 u84 84) u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5752 u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3025 63),Z7037,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z696,Z4354,Z696,Z696⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5203 u84 84) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2352,Z6242,Z2352,Z2352⟩,⟨Z3210,Z7239,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R Z7630 u118 118),(R u65 Z64 65)⟩,⟨Z961,(R Z4786 u86 86),Z961,Z961⟩,⟨Z1712,(R Z5349 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6816 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3767,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4936 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1934 38),Z5584,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u40 Z2871 40),(R Z6936 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z557 79),Z4106,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1337,(R Z5082 u86 86),Z1337,Z1337⟩,⟨(R u108 Z2217 108),Z5785,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),Z7106,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1482,(R (R Z5236 u84 84) u96 96),Z1482,Z1482⟩,⟨Z2390,Z6494,Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R Z7290 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,Z7657,(R u65 Z127 65)⟩,⟨(R Z995 u24 24),Z4836,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1812,(R (R Z5371 u86 86) u96 96),Z1812,Z1812⟩,⟨Z2678,Z6840,Z2678,Z2678⟩⟩,⟨⟨(R u88 Z385 88),Z3832,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1274,Z4969,Z1274,Z1274⟩,⟨(R Z2027 u104 104),Z5639,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6978 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z605,(R Z4222 u84 84),Z605,Z605⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨(R u108 Z2278 108),Z5870,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3119,Z7176,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z759 15),(R Z4540 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1505,(R (R Z5266 u84 84) u96 96),Z1505,Z1505⟩,⟨(R Z2504 u104 104),(R Z6718 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7351 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3324,Z7435,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4718,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1536,(R Z5309 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6749,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z178,Z3632,Z7729,Z178⟩,⟨Z1086,Z4880,Z1086,Z1086⟩,⟨(R u108 Z1852 108),(R Z5414 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2750 u118 118),(R Z6891 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z483 u42 42),Z3882,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1302,Z5013,Z1302,Z1302⟩,⟨(R u40 Z2049 40),(R Z5714 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3004,(R (R Z7007 u70 70) u118 118),Z3004,Z3004⟩⟩,⟨⟨Z669,(R Z4298 u86 86),Z669,Z669⟩,⟨Z1407,Z5187,Z1407,Z1407⟩,⟨Z2331,(R (R Z6095 u70 70) u118 118),Z2331,Z2331⟩,⟨Z3182,Z7218,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7578,Z35⟩,⟨(R Z914 u84 84),(R Z4770 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1628 u24 24),(R Z5332 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6776,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3733,(R Z7794 u118 118),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4919,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1920 u102 102),(R Z5541 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6916 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,⟨Z1324,(R Z5067 u84 84),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5765,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3049 127),Z7042,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z710,(R Z4378 u96 96),Z710,Z710⟩,⟨Z1447,(R (R Z5207 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u38 Z2362 38),Z6270,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),Z7248,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7635,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4795 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z1753 106),(R Z5353 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2647,Z6820,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R (R Z4941 u86 86) u96 96),Z1235,Z1235⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5598 u96 96),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u88 Z2903 88),(R (R Z6944 u70 70) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨Z2230,Z5824,Z2230,Z2230⟩,⟨Z3099,Z7117,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z744 79),Z4474,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1492,(R Z5244 u84 84),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6562 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7297,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3578,(R Z7683 u118 118),Z139⟩,⟨Z1038,Z4848,Z1038,Z1038⟩,⟨Z1817,(R Z5377 u86 86),Z1817,Z1817⟩,⟨Z2687,(R Z6846 u118 118),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1286,Z4983,Z1286,Z1286⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5659 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2966,(R Z6982 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u108 Z610 108),(R Z4248 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1390,(R Z5138 u96 96),Z1390,Z1390⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5982,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3127 63),Z7184,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4551 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1509,(R Z5272 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z6722 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7360 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7450,(R u65 Z21 65)⟩,⟨Z864,Z4743,Z864,Z864⟩,⟨(R Z1549 u96 96),(R Z5313 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2547 49),Z6754,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z189,Z3641,Z7733,Z189⟩,⟨Z1096,Z4894,Z1096,Z1096⟩,⟨(R u108 Z1859 108),Z5439,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u38 Z2769 38),(R Z6901 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u106 Z489 106),(R Z3911 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1306,Z5020,Z1306,Z1306⟩,⟨(R Z2107 u42 42),(R Z5729 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),(R (R Z7014 u70 70) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z683,(R Z4308 u86 86),Z683,Z683⟩,⟨Z1411,(R (R Z5193 u84 84) u86 86),Z1411,Z1411⟩,⟨Z2342,(R Z6162 u118 118),Z2342,Z2342⟩,⟨Z3194,Z7228,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7591,(R u1 Z39 1)⟩,⟨Z923,(R Z4776 u84 84),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5338 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6783,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3758,(R Z7838 u118 118),(R u38 Z262 38)⟩,⟨(R u88 Z1159 88),(R Z4924 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5549,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6922 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4060 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1328,(R Z5071 u84 84),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5775,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7051 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4414,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1464,(R Z5222 u84 84),Z1464,Z1464⟩,⟨(R u106 Z2375 106),(R Z6288 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3228 u118 118),Z7257,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7641 u118 118),(R u1 Z91 1)⟩,⟨Z974,(R Z4815 u96 96),Z974,Z974⟩,⟨Z1788,(R Z5361 u86 86),Z1788,Z1788⟩,⟨Z2665,Z6829,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1247,(R Z4948 u86 86),Z1247,Z1247⟩,⟨(R u38 Z1942 38),(R Z5606 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),(R Z6961 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4190 u84 84) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1366,(R Z5104 u96 96),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5833,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3108,Z7127,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z749 79),Z4498,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1496,(R Z5248 u84 84),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6695 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7332,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z155,Z3593,Z7688,Z155⟩,⟨Z1064,(R Z4856 u96 96),Z1064,Z1064⟩,⟨Z1822,(R Z5381 u86 86),Z1822,Z1822⟩,⟨(R Z2697 u84 84),(R Z6861 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1290,Z4990,Z1290,Z1290⟩,⟨(R u40 Z2037 40),Z5664,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2987,(R Z6988 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z621 15),(R Z4259 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1395,(R Z5146 u96 96),Z1395,Z1395⟩,⟨(R u108 Z2286 108),Z6018,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3140 63),Z7189,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4578,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1513,(R Z5276 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z6728 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z7392,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R Z7466 u118 118),(R u65 Z25 65)⟩,⟨Z885,(R Z4751 u84 84),Z885,Z885⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5317 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6761,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3651,(R Z7739 u118 118),(R Z193 u84 84)⟩,⟨(R Z1102 u24 24),Z4900,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1871,Z5469,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6906 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,⟨Z1316,Z5047,Z1316,Z1316⟩,⟨(R u106 Z2116 106),(R Z5748 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3013,(R (R Z7032 u70 70) u118 118),Z3013,Z3013⟩⟩,⟨⟨Z691,(R Z4326 u96 96),Z691,Z691⟩,⟨Z1423,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1423,Z1423⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨Z3199,Z7235,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7603 u118 118),(R u1 Z43 1)⟩,⟨Z935,(R Z4781 u84 84),Z935,Z935⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6807,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1174,(R Z4932 u84 84),Z1174,Z1174⟩,⟨(R u38 Z1930 38),Z5564,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2852 127),(R (R Z6930 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4078 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1332,(R Z5076 u86 86),Z1332,Z1332⟩,⟨(R u106 Z2187 106),Z5780,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3071,(R Z7080 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z723 u70 70),Z4430,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1478,(R Z5230 u84 84),Z1478,Z1478⟩,⟨(R u106 Z2381 106),Z6410,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),(R Z7270 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,Z7648,(R u65 Z116 65)⟩,⟨Z984,(R Z4827 u96 96),Z984,Z984⟩,⟨Z1797,(R (R Z5367 u86 86) u96 96),Z1797,Z1797⟩,⟨Z2670,Z6836,Z2670,Z2670⟩⟩,⟨⟨Z349,Z3820,Z349,Z349⟩,⟨Z1264,(R Z4955 u96 96),Z1264,Z1264⟩,⟨(R u40 Z1983 40),Z5612,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2947 113),(R Z6971 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4210 u84 84) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1375,Z5123,Z1375,Z1375⟩,⟨(R u108 Z2274 108),Z5857,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),(R Z7168 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4524 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1501,(R (R Z5260 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u40 Z2469 40),(R Z6713 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3260 127),(R Z7341 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R Z7695 u118 118),Z161⟩,⟨(R Z1072 u86 86),Z4863,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1830 40),(R Z5395 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2701 49),(R Z6879 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,Z5001,Z1294,Z1294⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5702,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2992,(R Z6992 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4269 u86 86) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1399,Z5153,Z1399,Z1399⟩,⟨Z2300,(R Z6061 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7193,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4636,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1517,(R Z5299 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z6732,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7421 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7431,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4690,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1526,(R Z5306 u84 84),Z1526,Z1526⟩,⟨(R u113 Z2540 113),(R Z6746 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z167,Z3618,(R Z7710 u118 118),Z167⟩,⟨Z1083,Z4877,Z1083,Z1083⟩,⟨(R u108 Z1846 108),(R Z5409 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2743 113),(R Z6886 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,⟨Z1299,(R Z5009 u96 96),Z1299,Z1299⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5709 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u106 Z3001 106),(R (R Z6999 u70 70) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4282 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨Z2328,(R Z6088 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7201,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z7568,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4764,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5328 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z6768,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7767,(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4910 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1912,Z5530,Z1912,Z1912⟩,⟨(R u63 Z2821 63),(R Z6913 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z502,Z4026,Z502,Z502⟩,⟨Z1321,(R Z5061 u84 84),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5762,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3030 63),Z7038,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z697,Z4362,Z697,Z697⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5204 u84 84) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u38 Z2356 38),Z6246,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3213,Z7245,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R Z7632 u118 118),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R Z4788 u86 86) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1724 38),(R Z5350 u86 86),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2635 113),Z6817,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4938 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5586,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u40 Z2873 40),(R Z6937 u70 70),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z562,Z4116,Z562,Z562⟩,⟨Z1338,(R Z5084 u86 86),Z1338,Z1338⟩,⟨(R u108 Z2223 108),Z5786,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),Z7107,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),Z4462,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1483,(R Z5237 u84 84),Z1483,Z1483⟩,⟨(R u106 Z2393 106),Z6538,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),(R Z7292 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R Z7658 u118 118),(R u65 Z128 65)⟩,⟨(R Z996 u24 24),(R Z4838 u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1813,(R (R Z5372 u86 86) u96 96),Z1813,Z1813⟩,⟨Z2679,Z6842,Z2679,Z2679⟩⟩,⟨⟨(R u88 Z396 88),Z3842,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1282,Z4977,Z1282,Z1282⟩,⟨(R Z2028 u104 104),Z5648,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6979 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4238 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1387,Z5135,Z1387,Z1387⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5891,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3124,Z7177,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z760 15),(R Z4546 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1506,(R (R Z5267 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R Z6719 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7352,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7441,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1545,(R Z5310 u84 84),Z1545,Z1545⟩,⟨(R u49 Z2544 49),Z6751,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z180,Z3633,(R Z7730 u118 118),Z180⟩,⟨Z1093,Z4881,Z1093,Z1093⟩,⟨(R u108 Z1853 108),(R Z5415 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2756 38),(R Z6897 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z484 u42 42),Z3883,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1303,Z5017,Z1303,Z1303⟩,⟨(R u40 Z2050 40),(R Z5715 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3005 106),(R Z7008 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z671,(R Z4300 u86 86),Z671,Z671⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨Z2338,(R (R Z6096 u70 70) u118 118),Z2338,Z2338⟩,⟨Z3184,(R Z7225 u118 118),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,Z7585,(R u1 Z36 1)⟩,⟨(R Z915 u86 86),(R Z4771 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1629,(R Z5335 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6777 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7796 u118 118),(R u65 Z239 65)⟩,⟨Z1155,Z4920,Z1155,Z1155⟩,⟨(R Z1922 u102 102),Z5543,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6917 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,(R Z4054 u84 84),Z512,Z512⟩,⟨Z1325,(R Z5068 u84 84),Z1325,Z1325⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5766,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3050 127),Z7043,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z713,Z4382,Z713,Z713⟩,⟨Z1452,(R (R Z5211 u84 84) u96 96),Z1452,Z1452⟩,⟨(R u38 Z2363 38),Z6278,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3225 u118 118),Z7254,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3527,Z7637,(R Z87 u70 70)⟩,⟨Z969,(R Z4796 u86 86),Z969,Z969⟩,⟨(R Z1761 u102 102),(R Z5355 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2656,Z6825,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1236,(R Z4942 u86 86),Z1236,Z1236⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5600 u96 96),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6945 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z588 u44 44),Z4142,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1343,(R Z5091 u96 96),Z1343,Z1343⟩,⟨Z2235,Z5825,Z2235,Z2235⟩,⟨(R u108 Z3105 108),Z7119,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7304,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7684,Z141⟩,⟨Z1046,(R Z4849 u96 96),Z1046,Z1046⟩,⟨Z1818,(R Z5378 u86 86),Z1818,Z1818⟩,⟨Z2690,Z6847,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5660 u96 96),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2976,(R Z6983 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u108 Z611 108),(R Z4254 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1392,(R Z5140 u96 96),Z1392,Z1392⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5986,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3128 63),Z7185,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4558,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1510,(R Z5273 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6723 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7367,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R Z7451 u118 118),(R u65 Z22 65)⟩,⟨Z875,Z4747,Z875,Z875⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5314 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2548 49),Z6755,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3642,Z7735,(R Z190 u84 84)⟩,⟨(R Z1097 u24 24),Z4897,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1860,(R Z5460 u96 96),Z1860,Z1860⟩,⟨(R u38 Z2773 38),(R Z6902 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z491,(R Z3982 u84 84),Z491,Z491⟩,⟨Z1307,Z5032,Z1307,Z1307⟩,⟨(R Z2108 u42 42),(R Z5730 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3009,(R Z7023 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z688,(R Z4310 u86 86),Z688,Z688⟩,⟨Z1412,(R (R Z5194 u84 84) u86 86),Z1412,Z1412⟩,⟨Z2343,Z6170,Z2343,Z2343⟩,⟨Z3195,Z7229,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7593,(R u1 Z40 1)⟩,⟨Z924,(R Z4778 u84 84),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5339 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6790,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3759,(R Z7849 u118 118),(R u38 Z263 38)⟩,⟨(R u88 Z1161 88),(R (R Z4926 u84 84) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5550,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2847 127),(R Z6923 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4062,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1329,(R Z5072 u84 84),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5776,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3062 127),Z7052,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z720,Z4416,Z720,Z720⟩,⟨Z1465,(R (R Z5224 u84 84) u96 96),Z1465,Z1465⟩,⟨Z2377,Z6290,Z2377,Z2377⟩,⟨(R Z3229 u118 118),Z7262,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7642,(R u1 Z92 1)⟩,⟨Z978,Z4822,Z978,Z978⟩,⟨Z1789,(R Z5362 u86 86),Z1789,Z1789⟩,⟨Z2666,Z6830,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1259,(R Z4949 u86 86),Z1259,Z1259⟩,⟨(R u38 Z1943 38),(R Z5607 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),(R Z6962 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z593,(R (R Z4191 u84 84) u86 86),Z593,Z593⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5834,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3111 108),Z7133,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4506,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1497,(R Z5254 u84 84),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6696 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7333,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z158,Z3595,Z7689,Z158⟩,⟨Z1065,(R Z4857 u96 96),Z1065,Z1065⟩,⟨(R u40 Z1824 40),(R Z5391 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2698 u84 84),(R Z6872 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1291,(R Z4991 u96 96),Z1291,Z1291⟩,⟨(R u40 Z2038 40),Z5668,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2989 u42 42),(R Z6989 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4262 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1396,(R Z5147 u96 96),Z1396,Z1396⟩,⟨(R u108 Z2287 108),(R Z6034 u70 70),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3151 127),Z7190,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4579,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1514,(R Z5288 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7393 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7484 u118 118),(R u65 Z26 65)⟩,⟨Z887,(R Z4752 u86 86),Z887,Z887⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6762 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3654,Z7744,Z194⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨(R u38 Z1873 38),Z5470,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2811 63),(R Z6907 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4002,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1317,Z5051,Z1317,Z1317⟩,⟨Z2135,(R Z5749 u96 96),Z2135,Z2135⟩,⟨Z3018,(R Z7033 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z692,Z4330,Z692,Z692⟩,⟨Z1424,(R (R Z5198 u84 84) u86 86),Z1424,Z1424⟩,⟨Z2348,Z6194,Z2348,Z2348⟩,⟨Z3200,(R Z7236 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7604,(R u1 Z44 1)⟩,⟨Z940,(R Z4782 u84 84),Z940,Z940⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6808,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,(R Z4933 u84 84),Z1181,Z1181⟩,⟨(R u38 Z1931 38),Z5579,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,(R Z6933 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z545 79),(R Z4080 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1334,(R (R Z5077 u86 86) u96 96),Z1334,Z1334⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨Z3082,Z7095,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z726 15),Z4438,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1479,(R Z5231 u84 84),Z1479,Z1479⟩,⟨Z2384,Z6450,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R Z7281 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z7649,(R u65 Z117 65)⟩,⟨Z985,Z4828,Z985,Z985⟩,⟨Z1798,(R (R Z5368 u86 86) u96 96),Z1798,Z1798⟩,⟨Z2671,(R Z6837 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1265,Z4962,Z1265,Z1265⟩,⟨Z2016,Z5613,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6972 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4211 u84 84) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1376,(R Z5127 u96 96),Z1376,Z1376⟩,⟨(R u108 Z2275 108),Z5863,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3115,(R Z7172 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z754 79),(R Z4530 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1502,(R (R Z5263 u84 84) u96 96),Z1502,Z1502⟩,⟨(R Z2477 u44 44),(R Z6714 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),Z7343,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z163,Z3614,Z7702,Z163⟩,⟨(R Z1074 u86 86),Z4864,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1831 40),(R Z5396 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2706 49),Z6880,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R Z5002 u96 96),Z1295,Z1295⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5703,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u106 Z2994 106),(R Z6993 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4270 u86 86) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1400,Z5154,Z1400,Z1400⟩,⟨Z2314,(R Z6062 u70 70),Z2314,Z2314⟩,⟨(R u127 Z3162 127),Z7196,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4638,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1518,(R Z5300 u84 84),Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7423,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R Z7432 u118 118),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1532,(R Z5307 u84 84),Z1532,Z1532⟩,⟨Z2541,Z6747,Z2541,Z2541⟩⟩,⟨⟨Z172,Z3619,Z7719,Z172⟩,⟨Z1084,Z4878,Z1084,Z1084⟩,⟨Z1847,(R Z5412 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2744 113),(R Z6889 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,⟨Z1300,(R Z5010 u96 96),Z1300,Z1300⟩,⟨(R u40 Z2047 40),(R Z5712 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3002,(R Z7000 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),(R Z4290 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1405,Z5184,Z1405,Z1405⟩,⟨Z2329,(R Z6092 u70 70),Z2329,Z2329⟩,⟨Z3175,Z7215,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z7575,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4767,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5329 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),Z6769,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z7768 u118 118),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),Z4911,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1918 u102 102),(R Z5532 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6914 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4034,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1322,(R (R Z5062 u84 84) u96 96),Z1322,Z1322⟩,⟨(R u106 Z2167 106),Z5763,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),Z7040,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z704,Z4366,Z704,Z704⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5205 u84 84) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u38 Z2357 38),Z6250,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3216,(R Z7246 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,Z7633,(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R Z4789 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1736 u42 42),(R Z5351 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),Z6818,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4939 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5587 u96 96),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6942 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,⟨Z1339,(R Z5085 u86 86),Z1339,Z1339⟩,⟨(R u108 Z2224 108),Z5787,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),Z7115,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1490,(R Z5239 u84 84),Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z6546,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z7295,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R Z7665 u118 118),(R u65 Z129 65)⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨Z1814,(R Z5374 u86 86),Z1814,Z1814⟩,⟨Z2684,Z6844,Z2684,Z2684⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3845,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1283,(R Z4980 u96 96),Z1283,Z1283⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5653 u96 96),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z2961,(R (R Z6980 u70 70) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u108 Z607 108),(R Z4242 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5962,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3125 63),Z7178,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4548 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1507,(R Z5269 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6720 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z7354,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R Z7442 u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4735 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5311 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2545 49),Z6752,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z185,Z3637,Z7731,Z185⟩,⟨Z1094,Z4890,Z1094,Z1094⟩,⟨Z1854,(R Z5416 u86 86),Z1854,Z1854⟩,⟨(R u38 Z2767 38),(R (R Z6899 u70 70) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨Z1304,Z5018,Z1304,Z1304⟩,⟨Z2083,(R Z5716 u96 96),Z2083,Z2083⟩,⟨Z3006,(R Z7012 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z677,(R Z4302 u86 86),Z677,Z677⟩,⟨Z1409,Z5191,Z1409,Z1409⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨Z3188,Z7226,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7586 u118 118),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4773 u84 84) u96 96),Z917,Z917⟩,⟨(R Z1630 u24 24),(R Z5336 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z6781,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3739,(R Z7813 u118 118),(R Z244 u70 70)⟩,⟨(R u88 Z1156 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1923,Z5547,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z6920 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4056 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1326,(R Z5069 u84 84),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5767,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3051 127),Z7044,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z716,Z4390,Z716,Z716⟩,⟨Z1454,(R Z5212 u84 84),Z1454,Z1454⟩,⟨Z2364,Z6282,Z2364,Z2364⟩,⟨Z3226,(R Z7255 u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z7639,Z88⟩,⟨Z972,(R Z4797 u86 86),Z972,Z972⟩,⟨Z1765,(R Z5359 u86 86),Z1765,Z1765⟩,⟨Z2662,Z6826,Z2662,Z2662⟩⟩,⟨⟨(R u79 Z335 79),Z3797,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1241,(R Z4944 u86 86),Z1241,Z1241⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5604 u96 96),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2912,(R Z6959 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R Z589 u44 44),(R Z4146 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1363,Z5098,Z1363,Z1363⟩,⟨Z2241,Z5828,Z2241,Z2241⟩,⟨Z3106,Z7125,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z747 79),Z4490,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1494,(R Z5246 u84 84),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6564 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7305 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z146,Z3589,(R Z7685 u118 118),Z146⟩,⟨Z1048,(R Z4851 u96 96),Z1048,Z1048⟩,⟨(R u40 Z1819 40),(R Z5379 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2695 u84 84),Z6853,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1288,Z4988,Z1288,Z1288⟩,⟨(R u40 Z2035 40),(R Z5661 u96 96),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2978,(R Z6984 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z612,(R Z4255 u86 86),Z612,Z612⟩,⟨Z1393,(R Z5144 u96 96),Z1393,Z1393⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5987,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3137 63),(R Z7186 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4574,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1511,(R Z5274 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2527 113),(R Z6725 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7368 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7458,(R u65 Z23 65)⟩,⟨Z878,Z4748,Z878,Z878⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5315 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z6756,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3647,Z7737,(R Z191 u84 84)⟩,⟨(R Z1098 u24 24),Z4898,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z1864 108),(R Z5463 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2775,(R Z6904 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u106 Z492 106),(R Z3986 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1308,Z5033,Z1308,Z1308⟩,⟨(R u106 Z2110 106),(R Z5743 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3010 106),(R (R Z7025 u70 70) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z689,Z4314,Z689,Z689⟩,⟨Z1413,(R (R Z5195 u84 84) u86 86),Z1413,Z1413⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨Z3196,Z7230,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7594,(R u1 Z41 1)⟩,⟨Z925,(R Z4779 u84 84),Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6791 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3760,(R Z7851 u118 118),(R u38 Z267 38)⟩,⟨(R u88 Z1162 88),(R Z4927 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5562,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2849 127),(R Z6924 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4070,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1330,(R Z5074 u86 86),Z1330,Z1330⟩,⟨(R u106 Z2179 106),Z5778,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4422,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1470,(R Z5225 u84 84),Z1470,Z1470⟩,⟨Z2378,Z6310,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R Z7263 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,Z7643,(R u1 Z104 1)⟩,⟨Z979,Z4824,Z979,Z979⟩,⟨Z1791,(R (R Z5363 u86 86) u96 96),Z1791,Z1791⟩,⟨Z2667,Z6833,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1260,(R Z4950 u86 86),Z1260,Z1260⟩,⟨(R u38 Z1944 38),Z5609,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2940 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4202 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5835,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3112,(R Z7135 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z751 79),Z4510,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1499,(R Z5257 u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6704 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7339,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z159,Z3598,Z7693,Z159⟩,⟨(R Z1070 u86 86),(R Z4858 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1825 40),(R Z5393 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2699 u84 84),Z6873,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z4998,Z1292,Z1292⟩,⟨(R u40 Z2039 40),Z5669,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2990 u42 42),(R (R Z6990 u70 70) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4263 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1397,Z5149,Z1397,Z1397⟩,⟨(R u108 Z2293 108),(R Z6038 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3152 127),Z7191,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4626,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1515,(R Z5289 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R Z6730 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7395 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7486 u118 118),(R u65 Z27 65)⟩,⟨Z888,Z4756,Z888,Z888⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6763,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R Z7746 u118 118),(R u1 Z200 1)⟩,⟨Z1141,(R Z4904 u84 84),Z1141,Z1141⟩,⟨(R u38 Z1880 38),Z5504,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2814 63),(R Z6908 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z499,(R Z4006 u96 96),Z499,Z499⟩,⟨Z1318,Z5052,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3019 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,Z4338,Z694,Z694⟩,⟨Z1430,(R (R Z5200 u84 84) u86 86),Z1430,Z1430⟩,⟨(R u38 Z2350 38),Z6222,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3201,Z7237,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7621 u118 118),(R u1 Z45 1)⟩,⟨Z941,(R Z4783 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5346 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6812,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 Z1218 88),(R Z4934 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u38 Z1932 38),Z5581,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2860,(R Z6934 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z550 79),Z4090,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1335,(R Z5078 u86 86),Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z5783,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,Z7096,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z727 15),Z4446,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1480,(R Z5233 u84 84),Z1480,Z1480⟩,⟨(R u106 Z2386 106),Z6454,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3238 63),Z7287,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R Z7650 u118 118),(R u65 Z118 65)⟩,⟨Z986,Z4830,Z986,Z986⟩,⟨Z1808,(R (R Z5369 u86 86) u96 96),Z1808,Z1808⟩,⟨Z2672,Z6838,Z2672,Z2672⟩⟩,⟨⟨(R u40 Z360 40),Z3829,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1268,Z4966,Z1268,Z1268⟩,⟨(R Z2024 u104 104),Z5615,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6973 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z602,(R (R Z4212 u84 84) u96 96),Z602,Z602⟩,⟨Z1377,Z5128,Z1377,Z1377⟩,⟨(R u108 Z2276 108),Z5865,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3116 108),Z7173,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4534 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1503,(R (R Z5264 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u108 Z2492 108),(R Z6715 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3263 127),Z7349,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z164,Z3615,(R Z7703 u118 118),Z164⟩,⟨Z1075,Z4865,Z1075,Z1075⟩,⟨Z1834,(R Z5404 u86 86),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R Z6881 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,(R Z5004 u96 96),Z1296,Z1296⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5704,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2995,(R Z6995 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4271 u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1401,Z5156,Z1401,Z1401⟩,⟨Z2318,(R Z6063 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7198,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4642,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1519,(R Z5302 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6737,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z7424,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33856 ok33856)
