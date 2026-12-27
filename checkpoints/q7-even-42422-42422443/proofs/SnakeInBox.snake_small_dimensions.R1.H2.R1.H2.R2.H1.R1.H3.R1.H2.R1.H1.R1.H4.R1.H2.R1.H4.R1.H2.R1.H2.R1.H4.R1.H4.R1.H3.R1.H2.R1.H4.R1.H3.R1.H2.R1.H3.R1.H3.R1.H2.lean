import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s35732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 7748515293456293724172) (lf 57349)) (node (lf 1351717) (lf 927847081589628992) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1117002666804314152) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 828739303625916428) (lf 7449960491) (lf 7449960491))) (node (node (lf 9740205152083120300036) (lf 3440975) (lf 945863679390810132) (lf 9740205152083120300036)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974479) (lf 8855256909476329340980) (lf 1974479) (lf 1974479)) (node (lf 1990771) (lf 909832139229970470) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784712) (lf 3506557) (lf 6567806593440074252326) (lf 1224996691971784712)) (node (lf 134152768102564) (lf 9298140877041540218896) (lf 134152768102564) (lf 134152768102564)) (node (lf 1549291054346977352) (lf 9150593966940080570422) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13872528070710259286072) (lf 1062960569982378058) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 131954482479144) (lf 7453367412465659838520) (lf 1286173)) (node (lf 8389140509) (lf 8043681221830785957916) (lf 8389140509) (lf 8389140509)) (node (lf 843877) (lf 9150593976835685220424) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 8707664918298619166728) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3359023) (lf 1062977064804384780) (lf 1597575)) (node (lf 56628540137479) (lf 963880284506996808) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979639883) (lf 1135039055815114792) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 1062954524816015372) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3473755) (lf 134148203937812) (lf 13624270987)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9298023803242437673012) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 127556168007722) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422773267) (lf 864770297587589136) (lf 882796792335859750) (lf 3422773267)) (node (lf 135801968418983) (lf 1008892084880736284) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 9298086856935755857978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 134148203995224) (lf 8389615723) (lf 8389615723))) (node (node (lf 270359) (lf 837768497676632116) (lf 8707854095871248138296) (lf 270359)) (node (lf 8657575993) (lf 9298167905236374257692) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 127552476348424) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 882796790993436692) (lf 4630683653)) (node (lf 1333096278779019300) (lf 1008923975214694486) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1810635) (lf 7379562416274619760686) (lf 1810635) (lf 1810635)) (node (lf 1957999) (lf 120952655151124) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3309923) (lf 6789203550022498926628) (lf 10537246859)) (node (lf 133602945163411) (lf 7084387473004291375120) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443482323) (lf 9150548929844295155764) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 1098979471933562936) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 878300893853155356) (lf 8117450191423830261802) (lf 5838921751)) (node (lf 66524816023593) (lf 7379508363183486566428) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810651) (lf 8855365002464456196160) (lf 1810651) (lf 1810651)) (node (lf 68727329366109) (lf 630578720528236552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 1116991674574110772) (lf 1098986069003272260) (lf 1564827)) (node (lf 1459205866317692932) (lf 963869282075574312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 127552744226828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 97862440861716) (lf 10134560903)) (node (lf 1400997) (lf 1135039060579942512) (lf 1400997) (lf 1400997)) (node (lf 14832672909) (lf 9150512897748741242926) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 909817291058266148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3228021) (lf 8707745998485074772004) (lf 5301739535)) (node (lf 3825639445) (lf 8265042144118633463824) (lf 3825639445) (lf 3825639445)) (node (lf 65426781003847) (lf 7600923349557583544374) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1098986069003329604) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402568) (lf 1116999920441557020) (lf 8707746006181656166450) (lf 101165808402568)) (node (lf 138001260109995) (lf 7600896313666168111132) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 9298239982621621616704) (lf 794719) (lf 794719)) (node (lf 1153060609204256988) (lf 6567779555349635563528) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805813393) (lf 878307492936286266) (lf 127556905533514) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 1008908577555300392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 74773166751752) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 1044926382410612748) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548869) (lf 3309861) (lf 8707745985290935238668) (lf 548869)) (node (lf 10773348927599102173218) (lf 981890282822516800) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512069) (lf 1135020364117164072) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 909832137485139980) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3162451) (lf 1062957271447273492) (lf 13490004101)) (node (lf 11745419407) (lf 900799095143464976) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 7379535397975390371892) (lf 13893181585) (lf 13893181585)) (node (lf 8255332403) (lf 91265841168422) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 3473791) (lf 1044928583178731558) (lf 1187983)) (node (lf 65424767508519) (lf 9150666003643397701648) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 7379562422871689527354) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456441) (lf 127557443248210) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329101) (lf 878300895061114926) (lf 8707746009480191049784) (lf 1946329101)) (node (lf 1423205655862738972) (lf 9298059818845317169180) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 827427) (lf 9298276015816687157320) (lf 827427) (lf 827427)) (node (lf 2023647) (lf 9002839845076273135624) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3522863) (lf 765702099425329172) (lf 1335443)) (node (lf 127005875364007) (lf 1080973869248479267) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 7084360467899201519662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 105014366601236) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 134155988795412) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 7084360451406527102992) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512453668972421186) (lf 8265042163909842763828) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306044981) (lf 105015306551346) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 909818390100131878) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 9298239979323086733370) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1062970465587028060) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 878307492533633076) (lf 9003074058645175894072) (lf 221199)) (node (lf 1153027620231119008) (lf 810743593928343592) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1597603) (lf 9298167937122211463254) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 1099005861554978824) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 1098969576328445972) (lf 13221568645)) (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 8265006131814288850990) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 129749620350996) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3260781) (lf 1044932981091090468) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 9150422809263519252496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14765670596) (lf 9298140896832749518900) (lf 14765670596) (lf 14765670596)) (node (lf 139104664461493) (lf 945863686705791044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1761431) (lf 878307490923020316) (lf 1044950573680050218) (lf 1761431)) (node (lf 136901614297269) (lf 8264952078723155656732) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 8265105220901695832128) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 738665108095533064) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826967) (lf 1135014320561684532) (lf 1062977068562481220) (lf 1826967)) (node (lf 1646789) (lf 1116991671687872552) (lf 1646789) (lf 1646789)) (node (lf 15369543845) (lf 105012487421960) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 6567779557548658819084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 1098976173398310932) (lf 13355835527)) (node (lf 15906201765) (lf 6641530507245635469328) (lf 15906201765) (lf 15906201765)) (node (lf 43435743043599) (lf 9298122879135705120814) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 990882084351082532) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745239183) (lf 3252619) (lf 909817290588504100) (lf 11745239183)) (node (lf 7852171301) (lf 7896134284241535614992) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164807) (lf 9150449851752004452406) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 127556637941830) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 98966985670696) (lf 909824987169898546) (lf 6107144219)) (node (lf 1126004372998078634) (lf 9150422815860589019164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 8265069196502723313736) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 9002749773083725561864) (lf 1056863) (lf 1056863))) (node (node (lf 1581217) (lf 963877535123947578) (lf 9003074068540780544074) (lf 1581217)) (node (lf 127007486189767) (lf 900825483422728232) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 127558315212808) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 6789203536828359393292) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1044946173620207628) (lf 1106053)) (node (lf 12148056197) (lf 1008911876090257472) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 1135024762163740712) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 76971720040460) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812045835) (lf 3424599) (lf 1098987168514752532) (lf 1812045835)) (node (lf 1581231) (lf 1008885487810969616) (lf 1581231) (lf 1581231)) (node (lf 1974473) (lf 9297996781644673400884) (lf 1974473) (lf 1974473)) (node (lf 16443662547) (lf 127558315458598) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 734172510832263184) (lf 7453286337776762372134) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 810733698323644444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 8265006138411358617658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956185273) (lf 120959097602136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127537679366701088780) (lf 878307492130979886) (lf 1044946176572997688) (lf 85837127537679366701088780)) (node (lf 516151) (lf 9298086840443081441308) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 9298122896727891165262) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 8707745983091911983112) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3309875) (lf 891802890870751252) (lf 872488965)) (node (lf 1035923583015338118) (lf 1135017070347386952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 8264952088618760306734) (lf 14698537163) (lf 14698537163)) (node (lf 1941739) (lf 107764957872148) (lf 1941739) (lf 1941739))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 7231871364596804927524) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 8264952072126085890064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 7896134304032744914996) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 1098983324385181746) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 945853788618670227) (lf 981891930814890000) (lf 8707854085975643488294) (lf 945853788618670227)) (node (lf 31339772813353) (lf 7895990175650529263644) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846489067610) (lf 8043681241621995257920) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315739) (lf 129757943160940) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 981883685752750132) (lf 909834882774548548) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1080959575597105192) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 9150593986731289870426) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 765688905285664780) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 882795696314450053) (lf 3547567) (lf 945849385739436052) (lf 882795696314450053)) (node (lf 10994736881380117200906) (lf 1117012567442522202) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906463885) (lf 7896107279136445759534) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 860280998322323492) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3375473) (lf 7748461263454904713252) (lf 10537246853)) (node (lf 31339638579237) (lf 7896071233846752313360) (lf 31339638579237) (lf 31339638579237)) (node (lf 16376365252) (lf 9150666023434607001652) (lf 16376365252) (lf 16376365252)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 963859940924637212) (lf 1099005863836680234) (lf 14429642887)) (node (lf 12953526453) (lf 6863008536317934354460) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 8265123235300205346880) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 882780298318872584) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1318945) (lf 900827140072210486) (lf 990900775847395398) (lf 1318945)) (node (lf 1630279) (lf 900819985864507432) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 747672311309844488) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 7748371178268217606156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 945857082320945172) (lf 7305658333200028598407)) (node (lf 15906152589) (lf 7379400270195359711248) (lf 15906152589) (lf 15906152589)) (node (lf 13893198023) (lf 9298167915131978907694) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1098983323445657636) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 3473785) (lf 990882084149723172) (lf 13892706439)) (node (lf 134702591025331) (lf 9298086833846011674640) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 9298059833138968330294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393817) (lf 1098987168514957382) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12550643867) (lf 109964249595944) (lf 1062947375842787378) (lf 12550643867)) (node (lf 4362559541) (lf 7896071240443822080028) (lf 4362559541) (lf 4362559541)) (node (lf 1843297) (lf 8265105225299742343240) (lf 1843297) (lf 1843297)) (node (lf 909375) (lf 7231889363602151653384) (lf 909375) (lf 909375))) (node (node (lf 303139) (lf 1080966176089964602) (lf 129757942218840) (lf 303139)) (node (lf 7896134315035445444742) (lf 1008911876090232872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465828) (lf 105012755857420) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 8707664920497642422284) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 127552744783884) (lf 1597573)) (node (lf 30239724216359) (lf 1116999922857476160) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 1080987063388209192) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 990868890211549196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3293529) (lf 127557442355220) (lf 9597722763)) (node (lf 1581201) (lf 6641611572038928285712) (lf 1581201) (lf 1581201)) (node (lf 1974417) (lf 8043645206227906461748) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 882810541734133802) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 8707664934791293583398) (lf 3422724115)) (node (lf 135802102669491) (lf 900805692213231644) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 8043681238323460374586) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531563521933496) (lf 129749620555839) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990879889489084556) (lf 1008913530592428078) (lf 127555697573944) (lf 990879889489084556)) (node (lf 1564855) (lf 9298122869240100470812) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 9298167932724164952142) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 909801897425715208) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 990882084149297172) (lf 1409392645)) (node (lf 22542605918217) (lf 1117005970372755534) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 6863008546213539004462) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 111057050353684) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930116) (lf 3490145) (lf 8707610890496253411364) (lf 1206980094371930116)) (node (lf 102816485367955) (lf 7084369458605781860368) (lf 102816485367955) (lf 102816485367955)) (node (lf 14698569875) (lf 9298086853637220974644) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 105015709204536) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243022085866012676) (lf 1135014318145765392) (lf 9002812842170206535722) (lf 1243022085866012676)) (node (lf 66524279136297) (lf 9297942725255005323292) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 9298059838636526469184) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 1099008059235991647) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 1080962874132037667) (lf 945863679793578052) (lf 1564833)) (node (lf 1663171) (lf 837768490630152232) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9298276025712291807322) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 891789696731086860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 882803388063301652) (lf 2617319431)) (node (lf 12550758539) (lf 1135030262339436640) (lf 12550758539) (lf 12550758539)) (node (lf 1941725) (lf 9150485876150976970798) (lf 1941725) (lf 1941725)) (node (lf 16040943791) (lf 882795693293994020) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3482023) (lf 8707691955289546227748) (lf 1171471)) (node (lf 29140480991253) (lf 9150449830861283524624) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 8264979114614571089974) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 127558315704388) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165808402568) (lf 1008913529384468508) (lf 7453367409167124955186) (lf 101165808402568)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 8855446067257749012544) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975724) (lf 127552475791368) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346513) (lf 1080971125167358006) (lf 1062977068696698950) (lf 4362346513)) (node (lf 47834057990151) (lf 1116992771199516712) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 882780300131205128) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 6272640659568023879692) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 1062950674377408532) (lf 40134926016521)) (node (lf 61026049810471) (lf 8264843985735028801552) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 7084369478396991160372) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974509) (lf 860288695038050342) (lf 1974509) (lf 1974509))) (node (node (lf 18143082815497) (lf 3219847) (lf 1044956070835617828) (lf 18143082815497)) (node (lf 1098979476296319140) (lf 9298122862643030704144) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769431) (lf 8855401025763917086774) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515480) (lf 990902975072010314) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12550627467) (lf 119859854393384) (lf 9003001997752602951730) (lf 12550627467)) (node (lf 8389091381) (lf 9150449837458353291292) (lf 8389091381) (lf 8389091381)) (node (lf 106390194929471084095537184) (lf 8855419050058031251528) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 9002776794681489833992) (lf 2105583) (lf 2105583))) (node (node (lf 1351843) (lf 900825483422752832) (lf 1099005867192123484) (lf 1351843)) (node (lf 1646665) (lf 927851479636181032) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 860278797688422412) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408159) (lf 8117396131735627300876) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 882782498684698636) (lf 90117)) (node (lf 29139809902597) (lf 927848738507571264) (lf 29139809902597) (lf 29139809902597)) (node (lf 1477220814650114056) (lf 1135017065582231592) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8255266859) (lf 882810539720867852) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731907719) (lf 3457359) (lf 107758045659156) (lf 9731907719)) (node (lf 11745452199) (lf 819734300642836496) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 9150404814656219037748) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 909818390569893926) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 7231889380094826070054) (lf 1224996691971768328)) (node (lf 1499191) (lf 8855446040869469945872) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 9298167919530025418806) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 13872528070710125068344) (lf 1098989367538212938) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 51129237069837) (lf 136352529055784) (lf 882806687940509752) (lf 51129237069837)) (node (lf 8389042205) (lf 8265042150715703230492) (lf 8389042205) (lf 8389042205)) (node (lf 876645) (lf 9298167929425630068808) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 9002812823478508863496) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3440943) (lf 1099005861823414284) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 981894683016511560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 1135043453861691432) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 1062926485121916940) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476885643) (lf 3490139) (lf 127558113525780) (lf 11476885643)) (node (lf 32439284441139) (lf 9150368766067990708240) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 7600959377255090946100) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159669) (lf 127558315491370) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570256915) (lf 864780748316999696) (lf 1044942876830105638) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 1080949679992406044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 9150593969139103825978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 127558114336860) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 878304193998700596) (lf 9003002001051137835064) (lf 270351)) (node (lf 11806492703664705568800) (lf 9150666010240467468316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 9298140915524447191126) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 1062924286098604040) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 990883183660941332) (lf 4630814725)) (node (lf 1333088032240467976) (lf 1008923977362178134) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1941707) (lf 7600923345159537033262) (lf 1941707) (lf 1941707)) (node (lf 7584211051) (lf 15570821140) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246859) (lf 3342691) (lf 7231925407792333471780) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 8043618164838932889616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400389) (lf 8265123228703135580212) (lf 16443400389) (lf 16443400389)) (node (lf 136905641205941) (lf 891820484734795844) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237139) (lf 819744752848519196) (lf 1044942877098541098) (lf 1237139)) (node (lf 11511308765289750364200) (lf 7600869292068403839004) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353243) (lf 9150512907644345892928) (lf 16980353243) (lf 16980353243)) (node (lf 8389566573) (lf 8117197971152999383048) (lf 8389566573) (lf 8389566573))) (node (node (lf 1826971) (lf 1116999922052169780) (lf 1044956072983101508) (lf 1826971)) (node (lf 11953940559313576148996) (lf 981883680853491752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 107764958093380) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 1062926485121302540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 990889780730806292) (lf 11208302727)) (node (lf 1400973) (lf 1135043458626453624) (lf 1400973) (lf 1400973)) (node (lf 1062970471896088716) (lf 8265105211006091182126) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 945860936114782244) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3277173) (lf 9002893903664964468772) (lf 5301985295)) (node (lf 7852204085) (lf 8855337954478412857360) (lf 7852204085) (lf 7852204085)) (node (lf 47834326425623) (lf 7896071254737473241142) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 909835982755938374) (lf 16577880279) (lf 16577880279))) (node (node (lf 12349341832) (lf 1134996726765027356) (lf 9002893911361545863218) (lf 12349341832)) (node (lf 138001260109979) (lf 7896044218846057807900) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 9298276011418640646208) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7231862342004387381256) (lf 1056891) (lf 1056891))) (node (node (lf 12953329821) (lf 900822190994817082) (lf 1062960569982320714) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 1080966172666970152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 990866691188293640) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 6789167508031340363788) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 90119) (lf 3326245) (lf 9002893890470824935436) (lf 90119)) (node (lf 10773348921001831055364) (lf 981891934036115520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147973) (lf 1008923970718318632) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 909804096918732812) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490069641) (lf 3227987) (lf 1098986069003108372) (lf 13490069641)) (node (lf 16040452263) (lf 927820693310341136) (lf 16040452263) (lf 16040452263)) (node (lf 16175079631) (lf 8264979113515059462196) (lf 16175079631) (lf 16175079631)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 3506559) (lf 8707628905994274553894) (lf 9731940489)) (node (lf 65424767508503) (lf 9298239956233342550032) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961290) (lf 7600923351756606799930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283625) (lf 127558315819090) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 819750800632234030) (lf 891813887195267128) (lf 51129237020685)) (node (lf 1564735) (lf 7896134290838605381660) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 8043744299713359953998) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 882780299661443080) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3162419) (lf 801730896981164052) (lf 1597587)) (node (lf 127005338427527) (lf 1080973869248479299) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328513094792527882) (lf 7379508373079091216430) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 90166329114644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3277149) (lf 1099008059235991572) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 7379508356586416799760) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078690807826) (lf 8855337974269622157364) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 990896933328093234) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 8707773021182350671910) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 6862972507520915324956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 9298276008120105762874) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 1098999263142862940) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 900827139937992756) (lf 891820484265033796) (lf 188431)) (node (lf 1597507) (lf 837765192095219752) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9150666042126304673878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 9003074032256896827400) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 828755793682972692) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 1135024766928781398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13624713357) (lf 8855301942174068244526) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 129749620613140) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 3309933) (lf 9002812838871671652388) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 9297996761853464100880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16376365266) (lf 8855446060660679245876) (lf 16376365266) (lf 16376365266)) (node (lf 16980549813) (lf 945863680263340100) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 900827138327379996) (lf 127554758049834) (lf 12282159251)) (node (lf 12953526455) (lf 8855247889082935050268) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 8855401031261475225664) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 765686706262409224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 837769597188259894) (lf 1099005865581510724) (lf 1564815)) (node (lf 13490495621) (lf 1135006070465789992) (lf 13490495621) (lf 13490495621)) (node (lf 9003074085041038983332) (lf 74773166194696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 6789140486433576091660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 882806686598234132) (lf 11208417415)) (node (lf 1351821) (lf 6715317483540607893520) (lf 1351821) (lf 1351821)) (node (lf 12322848423038629232654) (lf 9150566940944269787182) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 202318730371182) (lf 127556167958564) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 11745222795) (lf 3375481) (lf 1044946175230820388) (lf 11745222795)) (node (lf 7852171285) (lf 8043708236831480463376) (lf 7852171285) (lf 7852171285)) (node (lf 135804116066455) (lf 9298023804341949300790) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 127556637155398) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 102265520603176) (lf 1044946176170344498) (lf 6107389979)) (node (lf 1126004372998078618) (lf 9297996768450533867548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 9150512912042392404040) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 747672310840082440) (lf 1007727) (lf 1007727))) (node (node (lf 1843361) (lf 981886984287633466) (lf 1062964968028831826) (lf 1843361)) (node (lf 127008023060679) (lf 927847081589604392) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 1062924286098661384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227925) (lf 7231925394598193938444) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 9002920912068589207564) (lf 1138821)) (node (lf 15369412773) (lf 1008913531800387648) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 1008926169741606952) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 105012756414476) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3178841) (lf 111056580591636) (lf 2885787659)) (node (lf 1433745) (lf 1080943082922639376) (lf 1433745) (lf 1433745)) (node (lf 1646737) (lf 7379562419573154644020) (lf 1646737) (lf 1646737)) (node (lf 16443662515) (lf 1062954526560845862) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187977) (lf 878287698908119056) (lf 801731999043043366) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 819740897712603164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 8855301948771138011194) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 120952655151192) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971467575436) (lf 900827139535339566) (lf 8707773031077955321912) (lf 87971467575436)) (node (lf 516143) (lf 8043744272225569259548) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 8265123242996786741326) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 909817289648668692) (lf 1409359877)) (node (lf 1035927981061849222) (lf 981897981551394894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 8855247898978539700270) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 107758515421204) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 3408225) (lf 7453232293481722200100) (lf 1206973497100812292)) (node (lf 102816619602099) (lf 8855247882485865283600) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 8265069185507607035956) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 882810542673657912) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 1008913528579162128) (lf 1062977066549215270) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 8264925057125391384604) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567305453124927516) (lf 8265042170506912530496) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315707) (lf 134155989409908) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 981891933230809140) (lf 8117477227315245695044) (lf 1319067)) (node (lf 680003) (lf 1116988373152940072) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9298167939321234718810) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 801717702841499660) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3178821) (lf 127554757672980) (lf 1105927)) (node (lf 12550791339) (lf 1135026963804553306) (lf 12550791339) (lf 12550791339)) (node (lf 1810629) (lf 8043681231726390607918) (lf 1810629) (lf 1810629)) (node (lf 16175194343) (lf 765702102982148132) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3408241) (lf 828752497295687716) (lf 10537246853)) (node (lf 3557187621) (lf 8043645186436697161744) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 990899676537126980) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 9003074050948594499626) (lf 14429905047)) (node (lf 16711622837) (lf 7084369465202851627036) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 8855419045659984740416) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 945830694041583624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830097) (lf 927848737836482614) (lf 127556637098054) (lf 2214830097)) (node (lf 47834058006599) (lf 927841584031383592) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 860288693024784392) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 738667310608580620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3195211) (lf 101160975794196) (lf 1122313)) (node (lf 129753781928076) (lf 7600761199080276983824) (lf 129753781928076) (lf 129753781928076)) (node (lf 13893197967) (lf 9150666020136072118318) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 1098968476817285156) (lf 1974511) (lf 1974511))) (node (node (lf 13892968591) (lf 3506553) (lf 127554355396644) (lf 13892968591)) (node (lf 134702322573477) (lf 8043744265628499492880) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553853078) (lf 9150512902146787754038) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440164409) (lf 945866978798223434) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14698127515) (lf 113262784528424) (lf 1098976173398622258) (lf 14698127515)) (node (lf 4362559517) (lf 8043645193033766928412) (lf 4362559517) (lf 4362559517)) (node (lf 53332555800609) (lf 8855401035659521736776) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138689183988937637950) (lf 7453250292487068925960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 319523) (lf 1116994973108994106) (lf 134155988795480) (lf 319523)) (node (lf 8486430125394151096454) (lf 1080969471201902632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 76972189450252) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391773) (lf 9002812825677532119052) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1098955282677694476) (lf 1138823)) (node (lf 30239724199943) (lf 1135012670153392192) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 1117015860944044072) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 127556167761932) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3342681) (lf 120952453791764) (lf 10403029131)) (node (lf 1974465) (lf 7084333429808762830864) (lf 1974465) (lf 1974465)) (node (lf 16175079625) (lf 8265006135112823734324) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 882798991828877354) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 878300893047848976) (lf 9002812839971183280166) (lf 5570207763)) (node (lf 101717107859607) (lf 927827290380107804) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 8855337977568157040698) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315186360) (lf 129755190755416) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120956816408716) (lf 1116999921649516590) (lf 1062950674377670712) (lf 120956816408716)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 9298239990318203011150) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 1044946173351772168) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 127554354970644) (lf 2483134469)) (node (lf 31338833174537) (lf 1135020366734786638) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 7084387489496965791790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 115455096930324) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3514795) (lf 6789167521225479897124) (lf 86321394720907)) (node (lf 133603213615283) (lf 8043600150440423374864) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 8043744285419708792884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662517) (lf 122607895248952) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931262867980292) (lf 89620666974236) (lf 7453313361573549899818) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 6715425576528734748700) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 7896134310629814681664) (lf 15101305051) (lf 15101305051)) (node (lf 9298289549712696230074) (lf 630578715964833800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 1080962877555081268) (lf 990899676335767620) (lf 1826977)) (node (lf 1728707) (lf 864790088797028392) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9150666047623862812768) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 909804095509004300) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 891810587452260372) (lf 4764803079)) (node (lf 15772115115) (lf 1135030264486920288) (lf 15772115115) (lf 15772115115)) (node (lf 1810573) (lf 9298059828740921819182) (lf 1810573) (lf 1810573)) (node (lf 16040911055) (lf 891817740586237988) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3506545) (lf 9002839860469435924516) (lf 1140973579)) (node (lf 64324987412517) (lf 9298023783451228373008) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 9150422830154240180278) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 1062957277017636932) (lf 16712130803) (lf 16712130803))) (node (node (lf 10738647176) (lf 1080953531236483100) (lf 882803389405626418) (lf 10738647176)) (node (lf 3959840811) (lf 9297978754052024352796) (lf 3959840811) (lf 3959840811)) (node (lf 1810589) (lf 9150593972437638709312) (lf 1810589) (lf 1810589)) (node (lf 1153060609606975708) (lf 1062924286098046984) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830161) (lf 1116999922186387510) (lf 1099005865715728454) (lf 6509830161)) (node (lf 56630687883271) (lf 1135007169977434152) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 891787499385962504) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 6567788564747913576460) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 1098979471933243412) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 8855139796094808195088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 7379517383576880857140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 882810541465698342) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 1062977066414997540) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 8265123208911926280208) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526426882121) (lf 9150548930943806783542) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259515448) (lf 127556906377290) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111115) (lf 123156241842216) (lf 1062977067354521650) (lf 14698111115)) (node (lf 8389091357) (lf 9298023790048298139676) (lf 8389091357) (lf 8389091357)) (node (lf 12987084341976450695200) (lf 9150566955237920948296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 7231925392399170682888) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 900827140743299136) (lf 9003074078436385194076) (lf 1368227)) (node (lf 48933166964805) (lf 963880277192015912) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 860280996711710732) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 1044936278015410188) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 8117450174931155845132) (lf 155653)) (node (lf 55528894308389) (lf 963875884313002048) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061188665352) (lf 963883575726948392) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7181262891) (lf 882782499154460684) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490004103) (lf 3490127) (lf 990899676335603732) (lf 13490004103)) (node (lf 11745452175) (lf 837748699420753936) (lf 11745452175) (lf 11745452175)) (node (lf 15101190345) (lf 9297978767246163886132) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 945860936248999974) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 3383707) (lf 7453250308979743342630) (lf 9731956873)) (node (lf 31339772796967) (lf 9150593946049359642640) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 115461539430482) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214830093) (lf 138549404860456) (lf 8117450199120411656248) (lf 2214830093)) (node (lf 1423172670513905692) (lf 8855337961075482624028) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 942181) (lf 9150666034429723279432) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 828737104132898824) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3457327) (lf 9003074034455920082956) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1008916278633300040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174300683) (lf 6715425586424339398702) (lf 58829174300683) (lf 58829174300683)) (node (lf 1639378441600868458) (lf 1098983321835044876) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624369291) (lf 3539291) (lf 1098999263142838292) (lf 13624369291)) (node (lf 63225878454323) (lf 6715425569931664982032) (lf 63225878454323) (lf 63225878454323)) (node (lf 50033618214931) (lf 7896107282434980642868) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867109) (lf 882810542271004722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 864770297789153296) (lf 8707745999584586399782) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1116978477548240924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 127558113550428) (lf 8389615675) (lf 8389615675))) (node (node (lf 516129) (lf 864790088797028387) (lf 1062977067757174840) (lf 516129)) (node (lf 12953526433) (lf 9298239962830412316700) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 8855446079352376918102) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 1044956068956569608) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 127554489204756) (lf 9463472261)) (node (lf 1333096278779019272) (lf 1080981569252753494) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1663117) (lf 7896071250339426730030) (lf 1663117) (lf 1663117)) (node (lf 7584211047) (lf 15570034708) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155211) (lf 3178861) (lf 7305712384087305895972) (lf 1155211)) (node (lf 8929061901273753084066) (lf 8264979093723850162192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482309) (lf 8855419039062914973748) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 909834889686761540) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237127) (lf 837759151358033948) (lf 9002893906963499352106) (lf 1237127)) (node (lf 106115288719541) (lf 7896017197248293535772) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 9298086860234290741312) (lf 14832853149) (lf 14832853149)) (node (lf 8389566557) (lf 1044912088490803208) (lf 8389566557) (lf 8389566557))) (node (node (lf 1237135) (lf 1135006073083625524) (lf 8707854102468317904964) (lf 1237135)) (node (lf 11953940559313576148996) (lf 1008905279020367912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 15571083327) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 1098955282677137420) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 127555294609428) (lf 13355786375)) (node (lf 1941675) (lf 702640709391581200) (lf 1941675) (lf 1941675)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 105014367027236) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 3309941) (lf 1044943976207532068) (lf 9731956875)) (node (lf 31339638464533) (lf 9150485859658302554128) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 108858027212870) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1044943977147056178) (lf 1269787)) (node (lf 138001260044443) (lf 8264979100320919928860) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 7896134315027861192776) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 738665111585325064) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 900827140340645946) (lf 1098989367538155594) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1116994970222805032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 127556167729160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 1044928581433901068) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 891789697939456012) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1008911876090232867) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 1080981565829988392) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 945860934504169484) (lf 15906726059) (lf 15906726059))) (node (node (lf 900799099506311300) (lf 3277139) (lf 127556636950548) (lf 900799099506311300)) (node (lf 96218744414351) (lf 963849490866176016) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101190289) (lf 8855274923874838855732) (lf 15101190289) (lf 15101190289)) (node (lf 16577896691) (lf 990883183862710310) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 3539327) (lf 9002776811174164250662) (lf 9731940489)) (node (lf 65424633258023) (lf 9298275985030361579536) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 7896071256936496496698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1062964968028889170) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361941) (lf 837765199141748782) (lf 1044943977549709368) (lf 6241361941)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 8265105228598277226574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 8117450172732132589576) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 828752495148040212) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1080973874818842696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 7600869301964008489006) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 105014500835348) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3342685) (lf 6272640672762163413028) (lf 15944059559947)) (node (lf 92487031319406406334308386) (lf 7896017190651223769104) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 9150485879449511854132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 127556168073266) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 127554489614374) (lf 14161240211)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 7600959383852160712768) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 129757942898796) (lf 16980599003) (lf 16980599003))) (node (node (lf 516111) (lf 927848737702264884) (lf 1044943978355015748) (lf 516111)) (node (lf 565315) (lf 864786790262095912) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298276023513268551766) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 738667307118788620) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 882798990016725012) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1008926176385433690) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906611403) (lf 9150449847353957941294) (lf 15906611403) (lf 15906611403)) (node (lf 7449960495) (lf 134153237331988) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3342701) (lf 7231952429390097743908) (lf 10537279629)) (node (lf 1482805) (lf 7379562399781945344016) (lf 1482805) (lf 1482805)) (node (lf 16376283332) (lf 9150593965840568942644) (lf 16376283332) (lf 16376283332)) (node (lf 16443547829) (lf 107758045659199) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 927831143905607708) (lf 9003001993354556440618) (lf 14429642899)) (node (lf 136902151184567) (lf 9150395794262824747036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 9150548936441364922432) (lf 1843421) (lf 1843421)) (node (lf 139105067245789) (lf 801715503818244104) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826959) (lf 864791194952532022) (lf 9003074065242245660740) (lf 1826959)) (node (lf 1876165) (lf 837769590141796392) (lf 1876165) (lf 1876165)) (node (lf 1892455) (lf 860277697908342792) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 891813885987192852) (lf 13355901063)) (node (lf 1941669) (lf 6862891436130552741904) (lf 1941669) (lf 1941669)) (node (lf 12322920488879339945998) (lf 8855446057362144362542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 202318730371180) (lf 127558315442212) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 13892706443) (lf 3424633) (lf 945846087607533604) (lf 13892706443)) (node (lf 64324987297813) (lf 8265069165716397735952) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 8265042165009354391606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 127558315720774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 105564055535656) (lf 9002920932959310135346) (lf 10537361555)) (node (lf 1126004372998013082) (lf 7379562406379015110684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 9298086864632337252424) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 1044926382142177288) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 1008908582051905594) (lf 9003074072938827055186) (lf 15100813457)) (node (lf 127008023109831) (lf 963875879145439272) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 1098983321566609416) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 801717705391882252) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3522857) (lf 945832893468000268) (lf 1204357)) (node (lf 1026919682161262724) (lf 1080969474624847936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 1080983764853276712) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 76972190007308) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3211609) (lf 127556905418772) (lf 5033271307)) (node (lf 1974447) (lf 1116971880478474256) (lf 1974447) (lf 1974447)) (node (lf 1974497) (lf 7600923348458071916596) (lf 1974497) (lf 1974497)) (node (lf 16577880275) (lf 1098983323579875366) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319057) (lf 89619861667856) (lf 8117369124431514189862) (lf 1319057)) (node (lf 101717107957927) (lf 837755296490520604) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 9150449853951027707962) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 15570034776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489084556) (lf 927848737299611694) (lf 8707809059874974351416) (lf 990879889489084556)) (node (lf 1581247) (lf 8265105201110486532124) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 891787498916200456) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 945846087204503572) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 9150395804158429397038) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 108864469516308) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930122) (lf 3440993) (lf 8117315080136474017828) (lf 1206980094371930122)) (node (lf 100617462112403) (lf 9150395787665754980368) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134419) (lf 8855364995867386429492) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 882806688410271800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243008891726479364) (lf 1080971122617221136) (lf 1099005863568244774) (lf 1243008891726479364)) (node (lf 35737953558569) (lf 8855220867485170778140) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441861148) (lf 8855337980866691924032) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250203) (lf 134155988795487) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 1008905283517022260) (lf 1044946177378304068) (lf 1319063)) (node (lf 1614019) (lf 1135002771930857512) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9150666044325327929434) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 828739301008375820) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1098971775351734292) (lf 1006706695)) (node (lf 11745452171) (lf 1080987068958376032) (lf 11745452171) (lf 11745452171)) (node (lf 1941701) (lf 8265042160611307880494) (lf 1941701) (lf 1941701)) (node (lf 16175194319) (lf 860285396368900132) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155205) (lf 3441009) (lf 8117396144929766834212) (lf 1155205)) (node (lf 3557187605) (lf 8265006115321614434320) (lf 3557187605) (lf 3557187605)) (node (lf 48934106587207) (lf 9298276004821570879540) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 127556503724100) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376969) (lf 981874339434151964) (lf 828760193877082162) (lf 12416376969)) (node (lf 16711688377) (lf 7379517370382741323804) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 9150566950839874437184) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 74772696432648) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 963877534855512118) (lf 1062958370959065158) (lf 4362346525)) (node (lf 47833655336967) (lf 1008906378532012072) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 828737104602660872) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 8117306059743079727116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3244363) (lf 990893079265738772) (lf 22541129293831)) (node (lf 1433647) (lf 7895909104260166680592) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 9298276001523035996206) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 860280998456541222) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 1062939679261392932) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 8265105194513416765456) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 8043744286519220420662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 111063492919370) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12550627475) (lf 117660831105064) (lf 1044956071775141938) (lf 12550627475)) (node (lf 8389140539) (lf 8265006121918684200988) (lf 8389140539) (lf 8389140539)) (node (lf 12987084341976450695256) (lf 9298122893429356281928) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 1044928581165465608) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 1135009371618508858) (lf 1099008059235991640) (lf 352291)) (node (lf 8486466154191170060422) (lf 1116998268757737512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 860277698176778252) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522845) (lf 7748461250260765179916) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1044956069225005068) (lf 1204359)) (node (lf 56628540203047) (lf 1135014321366990912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 1135030259721961512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 127552744841228) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3359067) (lf 15569977364) (lf 11476770955)) (node (lf 1974417) (lf 7379481334988652527632) (lf 1974417) (lf 1974417)) (node (lf 15101141137) (lf 8855301945472603127860) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 105014769680426) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 878301992559493136) (lf 828753596807315494) (lf 3422740499)) (node (lf 135802102669479) (lf 963856087935942684) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 9150485882748046737466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968632) (lf 129749620613208) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120957017759884) (lf 1135002774548742190) (lf 1098979471933505592) (lf 120957017759884)) (node (lf 1581121) (lf 8855446047466539712540) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 8265123247394833252438) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 945830694444744712) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 1098968476816801812) (lf 4630618117)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 8264979110216524578862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 12818513940) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3539297) (lf 765702102512386084) (lf 9731940491)) (node (lf 102816619585683) (lf 8264961079325340647440) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8265105214304626065460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 127556168122424) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022086335799300) (lf 783715955829489692) (lf 828755795830571050) (lf 1243022086335799300)) (node (lf 66524816023605) (lf 6862999529118679597084) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 8043708263219759530048) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 6051162634893771505672) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1080962874132160564) (lf 127556502880324) (lf 1269911)) (node (lf 1613893) (lf 900818886352863272) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 9298240000213807661152) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 945832893064839180) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 909824986230177812) (lf 4765048839)) (node (lf 102816082649227) (lf 1117024662070427760) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941645) (lf 7896134300734210031662) (lf 1941645) (lf 1941645)) (node (lf 16040911023) (lf 891802892548751396) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 3539313) (lf 882795692824231972) (lf 1140973575)) (node (lf 64324987412501) (lf 7896107262643771342864) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 9297996782744185028662) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 1062957271447494724) (lf 16712130791) (lf 16712130791))) (node (node (lf 12349341846) (lf 1080971123422527516) (lf 8117450195821876772914) (lf 12349341846)) (node (lf 94905178124557991190806554) (lf 7084387479601361141788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353181) (lf 9298167925027583557696) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 1098953083653881864) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6510092321) (lf 1135007172595253302) (lf 9003074066341757288518) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 864793387331960872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 909801897895477256) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 7453232280287582666764) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 891820483057057812) (lf 9740205138888510980100)) (node (lf 11142328850567594852390) (lf 9150287701274697891856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695945) (lf 7600878312461798129716) (lf 1695945) (lf 1695945)) (node (lf 1974505) (lf 882796792805621798) (lf 1974505) (lf 1974505))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 1099005863434027044) (lf 1224988445433233416)) (node (lf 1098979476296319140) (lf 8855419019271705673744) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769417) (lf 9298122883533751631926) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 127556905590858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 123158389325864) (lf 1099005864373551154) (lf 14698373275)) (node (lf 4362510365) (lf 7600959364060951412764) (lf 4362510365) (lf 4362510365)) (node (lf 12987084341976450662432) (lf 9298140907827865796680) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 801715506368626696) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 927847081589604387) (lf 1099008067020685420) (lf 1400995)) (node (lf 40136939708425) (lf 981894675969933352) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 860285394758287372) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 8707691942095406694412) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 1044942875085275148) (lf 286725)) (node (lf 10773132748219717271556) (lf 963877535526600768) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1477229061188648968) (lf 1008919572671741992) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16040960235) (lf 891789698409218060) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 3539279) (lf 127556502716436) (lf 9731907717)) (node (lf 16040452267) (lf 864770297587630096) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 7084387492795500675124) (lf 16174932169) (lf 16174932169)) (node (lf 7986896947) (lf 105014501244966) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 3441023) (lf 8117333095634495160358) (lf 9731956873)) (node (lf 31339772698647) (lf 9298167898639304491024) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 9298276005921082507318) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 990907373118521426) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6241394717) (lf 810743601377476654) (lf 1044942878038065208) (lf 6241394717)) (node (lf 1423205656265441332) (lf 9150485866255372320796) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 827459) (lf 9298239987019668127816) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 1044936277746974728) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3506479) (lf 747687700647411732) (lf 1597579)) (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 6862999539014284247086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 1098955282677751820) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3178845) (lf 129757942218772) (lf 13624500363)) (node (lf 63225878470707) (lf 6862999522521609830416) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026183699) (lf 8043681235024925491252) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 945860937054306354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 878307490117713936) (lf 1044943976341749798) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1134992876326158364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9150666026733141884986) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 127558315901020) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 864790095440904244) (lf 1099005864776204344) (lf 778273)) (node (lf 17248559289) (lf 9298275991627431346204) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 9150593984532266614870) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 1062977064535949320) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 1062940778772611092) (lf 11074084997)) (node (lf 1333096278779002888) (lf 1080981571400237142) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 14832722117) (lf 8043645202929371578414) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 15571083284) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3244397) (lf 801730899531415588) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 8855274904083629555728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184259268) (lf 9150566944242804670516) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549861) (lf 909834883244310596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1499287) (lf 864780749122306076) (lf 1044943976610185258) (lf 1499287)) (node (lf 12416639157) (lf 8043591149838238384156) (lf 12416639157) (lf 12416639157)) (node (lf 16980353243) (lf 8043744292016778559552) (lf 16980353243) (lf 16980353243)) (node (lf 8389501021) (lf 9002641686692668473352) (lf 8389501021) (lf 8389501021))) (node (node (lf 1564823) (lf 1135006070465912884) (lf 9003002007648207601732) (lf 1564823)) (node (lf 1459221259480481796) (lf 1080962874132037672) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547813) (lf 630578720997998600) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 6125057699778824273932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 1062947375842476052) (lf 11208351879)) (node (lf 11476967565) (lf 6420169578360718196752) (lf 11476967565) (lf 11476967565)) (node (lf 61028197556295) (lf 9150548926545760272430) (lf 61028197556295) (lf 61028197556295)) (node (lf 202317723713644) (lf 990896932388569124) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9731956871) (lf 3342709) (lf 9002902910864219226148) (lf 9731956871)) (node (lf 3557072917) (lf 9298059812248247402512) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 8855301946572114755638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 990900776048754758) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 107214061027368) (lf 9002902918560800620594) (lf 3959660571)) (node (lf 855786745484361882) (lf 8855274910680699322396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 8043708267617806041160) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1044925282630533128) (lf 1056879) (lf 1056879))) (node (node (lf 1319057) (lf 927843788759089210) (lf 1062977068965134410) (lf 1319057)) (node (lf 118211393167559) (lf 1135009369000722472) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 127552476405768) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 9002776796880513089548) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1044943974596919308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1008911880586788928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 1117010363385823272) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 945832893937762316) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3359063) (lf 1062958370958917652) (lf 1138699)) (node (lf 8781505959233624260750) (lf 981863889644093456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843401) (lf 9150422829054728552500) (lf 1843401) (lf 1843401)) (node (lf 16846332147) (lf 127556167974950) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187981) (lf 109964249595939) (lf 7231925408891845099558) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 783712100156768284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 8043645209526441345082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 1098993770618060882) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361933) (lf 864786796906020910) (lf 909828285704781880) (lf 6241361933)) (node (lf 516155) (lf 8855364982673246896156) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 8855401038958056620110) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1044942874816839688) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3277107) (lf 882795691481792532) (lf 1089541)) (node (lf 1035927981531652258) (lf 1117002671837872200) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 7896017207143898185774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 105015306240020) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559941) (lf 3318163) (lf 6567788577942053109796) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 8043591143241168617488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 9298059832039456702516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 127558315556914) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 981874338628845584) (lf 1044956070969835558) (lf 14161436819)) (node (lf 35737953558581) (lf 7379481341585722294300) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 7896107289032050409536) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 129757942218847) (lf 16980598971) (lf 16980598971))) (node (node (lf 778255) (lf 963877534721294388) (lf 8707755023276515573828) (lf 778255)) (node (lf 581699) (lf 1008901980485435432) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8855446081551400173658) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 747674506507747340) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 909820588183601172) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 1080983770423492698) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832722061) (lf 9298023799943902789678) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 860278799299035172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187981) (lf 3285391) (lf 7453313358275015016484) (lf 1187981)) (node (lf 3825639475) (lf 7600923328666862616592) (lf 3825639475) (lf 3825639475)) (node (lf 134155184259268) (lf 9298167918430513791028) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 107758515585092) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 1062977066817650730) (lf 12282159239)) (node (lf 16711622839) (lf 9297969746852769595420) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 9298122889031309770816) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 828737101985120264) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 909835982286176326) (lf 8191210140627507527822)) (node (lf 1613957) (lf 864791188308672552) (lf 1613957) (lf 1613957)) (node (lf 7449927751) (lf 738665112055087112) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 909828284765110292) (lf 13356032135)) (node (lf 1941645) (lf 7084252365015470014480) (lf 1941645) (lf 1941645)) (node (lf 12322920488879339913230) (lf 9150593962542034059310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 1062954526426628132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 3449251) (lf 1044950573277397028) (lf 11745222791)) (node (lf 101716973740197) (lf 9150512881256066826256) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 9150485880549023481910) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 107215269134376) (lf 127555294920754) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 7600923335263932383260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 8043744296414825070664) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 6567806576947399835656) (lf 909407) (lf 909407))) (node (node (lf 15101075617) (lf 1008913531397734458) (lf 127558113525848) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 981890277923356712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063176) (lf 1098953083654496264) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293461) (lf 1044932979480477708) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 990868890010189836) (lf 1335429)) (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1135026961187029032) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 990896930777956364) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3277145) (lf 1098989367538040852) (lf 5033517067)) (node (lf 12953444497) (lf 1134986279256391696) (lf 12953444497) (lf 12953444497)) (node (lf 1843345) (lf 7896071253637961613364) (lf 1843345) (lf 1843345)) (node (lf 16577880243) (lf 1098969576328912934) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 107212047712272) (lf 1044932981225308198) (lf 1204243)) (node (lf 101717107957911) (lf 864776894657396764) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 9298023806540972556346) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284664) (lf 15571083352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120957017759898) (lf 963877534318641198) (lf 990893079266000952) (lf 120957017759898)) (node (lf 1564859) (lf 9150548916650155622428) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 9150593980134220103758) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1044943974328483848) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 90165859352596) (lf 4630585349)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698504331) (lf 9297969756748374245422) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 108858027065364) (lf 1974509) (lf 1974509))) (node (node (lf 1206980094170578948) (lf 3473761) (lf 1044926384021225508) (lf 1206980094170578948)) (node (lf 133602945179827) (lf 9297969740255699828752) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309248211) (lf 9150512901047276126260) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 891813887665029176) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243022086335799314) (lf 1116999919636250640) (lf 9003074048749571244070) (lf 1243022086335799314)) (node (lf 66524816023607) (lf 9150368772665060474908) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846489067548) (lf 9150485886046581620800) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250171) (lf 134155989672052) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 1008913530995081268) (lf 8707773037675025088580) (lf 1319055)) (node (lf 1630403) (lf 819754091852234792) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9298239996915272777818) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 882782497342128140) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 828760191729549332) (lf 1543577607)) (node (lf 15772016811) (lf 1117015865977405536) (lf 15772016811) (lf 15772016811)) (node (lf 1613965) (lf 8855337970971087274030) (lf 1613965) (lf 1613965)) (node (lf 16040943823) (lf 882810541331480612) (lf 16040943823) (lf 16040943823))) (node (node (lf 1286285) (lf 3457393) (lf 1044936279626022948) (lf 1286285)) (node (lf 7852171315) (lf 8855301925681393827856) (lf 7852171315) (lf 7852171315)) (node (lf 65426915254355) (lf 7084387493895012302902) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 127556502937668) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 1008895937198424092) (lf 9002839868166017318962) (lf 12416458889)) (node (lf 1116998273120780468) (lf 8264961085922410414108) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103322218653) (lf 9298140903429819285568) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 990866690986377224) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 1044956073117319238) (lf 6509830173)) (node (lf 56630687948871) (lf 1080963973643681832) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 882810539452432392) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 1044925282898968588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 127555697311764) (lf 22541129293829)) (node (lf 25841409253391) (lf 8043483056850111528976) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 6863008549512073887796) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 860285396503117862) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 3187075) (lf 1098968476817227812) (lf 1187857)) (node (lf 101167217918116) (lf 8855401004873196158992) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287348809) (lf 8265105215404137693238) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 111057050468426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 119857706909736) (lf 8707854092572713254962) (lf 14698111123)) (node (lf 3959857181) (lf 8855301932278463594524) (lf 3959857181) (lf 3959857181)) (node (lf 12986944728738600517664) (lf 8265123239698251857992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 8707628889501600137224) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 900825483422728227) (lf 1062977070173093980) (lf 417827)) (node (lf 8486466157489704943750) (lf 1135012667535654952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465800) (lf 738667311078342668) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359007) (lf 828739303156154380) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 9003001976861882023948) (lf 1335431)) (node (lf 56628003266567) (lf 927851487487967304) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 1117024657037197352) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 127558315245580) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3391835) (lf 129749620555796) (lf 11476787339)) (node (lf 131954281660560) (lf 8043564121643404345360) (lf 131954281660560) (lf 131954281660560)) (node (lf 1080987069697294480) (lf 9150449850652492824628) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2007157) (lf 990885382885965866) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 837759150552727568) (lf 1044936279760240678) (lf 5570224147)) (node (lf 100617327796375) (lf 981870486713860124) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 9298059835337991585850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 134153237332056) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 819754099167117364) (lf 1044956072177795128) (lf 270363)) (node (lf 4362543137) (lf 9150593952646429409308) (lf 4362543137) (lf 4362543137)) (node (lf 1892515) (lf 8855419057754612645974) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 1044950571398348808) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 828753594659684372) (lf 2483200005)) (node (lf 10920724715757726105608) (lf 981902379597906006) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663173) (lf 9297996778346138517550) (lf 1663173) (lf 1663173)) (node (lf 2072813) (lf 6376062996) (lf 2072813) (lf 2072813))) (node (node (lf 9731940491) (lf 3162467) (lf 1044928583044513828) (lf 9731940491)) (node (lf 133603213631667) (lf 9150404794865009737744) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832787653) (lf 8855401024664405458996) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028021) (lf 1098983324787834936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 810737553593761820) (lf 882798991359115306) (lf 1237015)) (node (lf 66524279119913) (lf 7084360458003596869660) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 8265069192104676802624) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067573) (lf 7231754255613330292744) (lf 8658067573) (lf 8658067573))) (node (node (lf 1269903) (lf 1080971125033140276) (lf 1062957271447437380) (lf 1269903)) (node (lf 1459221259681833026) (lf 927840484519739432) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 76971719688204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 945853783786012692) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 1135039058432458864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611397) (lf 8265069182209072152622) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 909832139095752740) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3178869) (lf 1044942876695887908) (lf 3154255887)) (node (lf 3825639461) (lf 8043681215233716191248) (lf 3825639461) (lf 3825639461)) (node (lf 65426915254295) (lf 7379562420672666271798) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130775) (lf 1098986074036666436) (lf 16712130775) (lf 16712130775))) (node (node (lf 12349259912) (lf 1116982328255512604) (lf 1044942877635412018) (lf 12349259912)) (node (lf 102816351084699) (lf 7379535384781250838556) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 9150666030031676768320) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 6272631650169745866760) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319069) (lf 864793393975787578) (lf 945866978328461386) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 900822184887795752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 945860934235734024) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 8117315066942334484492) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 909834881834975252) (lf 9740205152082650513412)) (node (lf 11142328850567594852366) (lf 9297861653864642740240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843407) (lf 8264961099116549947444) (lf 1843407) (lf 1843407)) (node (lf 2105585) (lf 891803992060379174) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784716) (lf 3416479) (lf 9003074047650059616292) (lf 1224996691971784716)) (node (lf 134152566751396) (lf 9150566924451595370512) (lf 134152566751396) (lf 134152566751396)) (node (lf 12691900407449987498056) (lf 8855446061760190873654) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13872496543863466033208) (lf 127558315753546) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8043618171440365453450) (lf 131952334995496) (lf 9003074055346641010738) (lf 8043618171440365453450)) (node (lf 8389140533) (lf 7896107269240841109532) (lf 8389140533) (lf 8389140533)) (node (lf 1153045214564941984) (lf 8855446071655795523656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 1044932979212042248) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1008916274136809512) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 860288693293219852) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p35732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba982c34f264516a62d49304a59b07e496652478ada491a0cec1ff033949661cc92588c5307ec31453438dd633029a0c119055e4aac09d533f97b208cc2ec841ca67b051c0ad47f98ff206c299dc04107894ce696183c4a66f16f42f893358b361b3a408c8ef10214cce0a4930902b520de4778836a663094c1b3532f82e2064a996c22d045e00442c782148d5b1ab41e2932b90b62392988c11926214ca63f788e4a64f018c037841c81df01bc2f183f681d703bc075802c878b0eb41e253258b3a0084118532387321b840a38326a64315843d385788a9f153c2bf520582f2481298fc14926154c760bd80e5039d4c6e2dd85f48feb21443fa53198e5e0da22bec5610af9194632986510b554c5e1cc814706453d5e45a88ed91de23b27a1cf43031a063c79d4f439eae06247a153158bb217c2989c7770efe1d5a988c3ad008204e496183c4a61f0eec1da84cca61b05bc0608192a61715b437383eb09e54c262b68bd925f21b9c279530783d60572821c3b90c2e16aa7efd04303123f7a982c59d004208ca1b5c39706d54c0e0f5857e903f211440f5301a5e64bfe0ef81bd032d4bf697b92f884bb0b2c016825d25f705e41b652f980c608ca97bc5e10bba1e4297ac25306d10abe0fb82aea5e7077c0ac52f18e5e0daa93cc7ab24f10ea63d783a88fa722bc3e952ef83f6176411752ed872a07a41d452eb81be0e4432487a3251248b63358821a45a2082974c0df05010db61cb836ca5cf0e5c397836ca5cb07d4049824aa5c7197432c85aaa5c307d40498250a5bf107423a83f6a5bb46f41fe91d2a5b71dfc3ba871aa5b30524278521f8762181490f92d0a5af00f41e352d5836606f40ad52d3872e1a3c3498368a5a307d404b8250a59f1a4426443c78b620f1a3e0c5b10bfe0eb40fa8093007a1f0242dc8af10b505860d981bd02c14b362e4804f04294b2e2e386cea593046c01f82ed24924b1e91f81388fdf22bc3f752c5875a062c9279255258721743f8c8450fe14b062cc859b0e752f662f18bd8a57f0e543dd81ef07514af63d7875ca5771e8c95cc649256f22dc95ac8d911ae19aa47ec6490726037c13f48d391fa23fc46952b38ac21e8c2bd52b18b5e00d493352718b5e49c2957c5b30bfe07d4049926b049e4ab69148800a55720ac3f452a9876e15bc2b683f6a54f1c243888790a1c3025c127482b91ee20aa0b1c1630b6e16cc8e64163a1c216bc871415f82be06d40b143c3825e12f2188c391062101f601b83c300fa1f4442a5281871a4a02952c03707854a8e18a8bd8858300b40a582c1064d4a861c687a325064a24423929f920a20823f9c5610af6064445988ff0fe54a760a48160a4ff1b5c93f529b8f461584323846f253319ac94bd22d10f94a5639587290b5508c60fd823097b307ec5ec5293872a0ea2948c5bd0d7a17c2947c5bd0e1e17c2598c29116614a360b4850ea517192433552898c92086414044b78e6212dc29052878ac20774940857b250b213445cc8bb11714a0e1c88335250307741d1527f87220864324828103560c4a93ec14703d20d2c0b0527b872e1cdc93cc6510f2149de2b485510afd067634e812f058d066e0cd81b3033949be2c6926f0c4d495616e8119027546762e8805d07c51f4647c87d08f97043420d808c8b5b16b48cc85c10b7e16f48699183233a010c93388090f96216c8cc85bf230617041d690d30086495238ec72f0f211c6638e87770e3149d64638804a4e71d0431343bf875a0efa938c7430c4d49be46288f7117d49b63a086ae841307c4104526b83e200ec10752698bfa188a933c1f105d2083a932c3ad078d498e2ff8622a4c3077c0ae525f87864976313925b90ae231e47488c6902f1d0c35747c78f8e238c35747c184a2205c3e08853078d49663758153064d495e089808ca4ab16b41e3487190e223dc4295253823604e2928c87111ee2002927c5b500820f1a926c69b0e720b22925c11b027549262db82ed041d491e375815309e149160eb81b10af21fdc48288b0a4870ecc341811b095d490609d923f900e1fb646787eca47b06c444f88ff0ff148ee43888f70fa948e6382870b0f2148de0c580b8a46b1cb429046298bb20c6c03582328c4b18a42c18624a46717f431352318e6e0da2275c4eb0dd91d862b7865f08f51d7e3af87750ec1489600480032449219e2e085c72395203e40788af10cd486e90d8816a45f1dcc3358903245b2414468522b91ee21c242fc7c110bd48a647b8816800f001c00185ff049d489e0a481ce911b1f1c44648618cea17ca417c7c7105d1f0e3e18860a44b17f4215522390ea23a44454fb184c23ec2910c2611fc9487e215921d90f2207290dc8f7118948663cb866aa42f19f42f948798f9621e2406c8f710191f1646387c511c21aba90ac82d103323a440c52138206484645b87e391b21f8a907c14d02a200b20a5c14f029600b2906c145028600b2674c0df02012f660378232865f33a419e832f06762f62674d20d19d20cc45fa520d86660cfc5e7520b836a06f40cc520983be051c0b05207836e06fc0cc420b83e2082a902c77d0eea09641b65203a4060b8c16782df2195480e90182d705d24302901d0db05a6455a900c06700d6073a1e0c3ad078147fe8ff9201006200d47d65201a3fe3d2401d8f3aa3ff00cc01c803f1e79) (ReplayFast.packedGroup 6 0x33349ed8cd51386270466887a325ea327c14f863f06e6323c12992e7036606f40df817d02ea05e4663852b243e0cb419a8c8302b200b411383290f0e0a3a0acc0d504e6011c0ac52f599a22ad45e493db19aa1ebc97a863f27a94bd63d181d30af64ae497a53db83a61e649ec88b70fc64ed4668838125724bd464f53d98a5e1e642bd53d786e60e046478cd50c7e1cbc3d685530eb94f56293852b0eba1cb466352278ada489a9e9c86d116d4f4644884e6a79f1cb49e6c173272d4dce9b98668a797186c23153c989624b62069c0d303294e9639693a4a78f202c42e53c5a42215f29e1d29f0fbd4f0612b8618a77f052c19453bd81c611ba064c7390a4902f606480bd00594eee36c814109cd4ee60a38326a6f7191c9bd53b78d6e1d5a9dac491090232b465b807925494ece0b5850ea76306dc0e2815aa75f090c1238217065a0cd464193ad828e0ca29d5c06304614ea62ec8230a74f05cc29153a5896214729d1c64708d94e8603c8100a73f178c1fa539d852630d29cdc1690a5a4e66391850ea72f10c429153958b6649ac9c9d2750c4d4e460b9938f81ae4e360ef819483c303340f08194a6db074c23f936d196e1f94323938b91b619aa9c4c431270f05f439c85228cdb1e1c27946678cda1d9c333538583ae15ea9b5c48326d54e0e3f2884ca703011c10a537f9172209a9bec15f028e0d5a9bdc0e108d94de632383d308dd4dde42788dca6eb011c99941ed83da153a9b9d3650af94dc60f2857ea6df4c74046536d8202038423f8cb6a6d732dc9b4c6470cd54d9e2bd93659172236a97ed2fd02014d8e43e87dea6c3193c140535f8bb24be29aec10126b74bf43355359911a21629abc7230a194d5607087cca6a704ec9a8c00d016d4d3e9a2934da42204029a5c8b90af51ff642d87fca67f207c3ff53338b820852998c173198d4c7602f8061039d484e9099344a61306c446152fd8fce237297ac29118691ab62da86aca5d316ec98a52c98a4e1342962c1df02b5030e061802ca54b0384080528d82a61bac92384b3065604bc16452878f3214bc2bc5283825e1a74164425d83fe0972160c399058149162b09244a4bf0eb492f527f83f64cfa93cc1fb266549ce0fd92fc8fe7075c3f9407d875a01f2936c33924fd499e0fd9308a46f00e491b52558b5e49b2924c5af24e5487e1c69286a1c30e5c998454f8ad2153a486c56b2639242e39592789213025c90f490787264ba2482c39b25e923fe0f892c8878f0eb41e348f9875a4a9247bc041258923be30290e091d3158c94648e3807e492246cc5b724cd22ee3d39282915f010492a47cb808a1f2a155c1f70555081e0f8820687470e341d1427f872609fa126c1f5049909460fa8250849f07d4127442f876210ba451c1d919d115ee2b0857a87bb0ebc1ee43e3875e0f8a189c3910625088e0f98222844b07cc112428187260a0213dc39304f510ae1d8842a861f0e44187427d872609f2106c1f10419092e0fa824a841f07c410742b183ee0ac2156c1f70559214602083c0895b0ecc25643df875e0f7a1f0c3af07c10f961d783e489530ecc25444ab876612aa287c5630a1d11b62b3846c8a17158c28547f790a21fda427c851109d20f6428883c90532144414481590a220523f3c8510fcd06c645d81b0910b22ec44248459176228a3f2c8bb0fc9003e422800e9017211440547dd908a1f72419c84510651f2645787c8913322bc44c47db915e1f6a46bc8d911ad220e46c888290db2364436482591b22092409c8d910252246477889090d723bc435489f91fe227a45fc905117d1f3648287cc913b241444e488f920a223a43ec90510f921064828840906b241441a48cf919e238a455c8cf1155225e46788969087233c421483f919e20fa454c8e9115121d647488748faf23a43eb489591f222522c6c8f70b191efe47b87be911323dc444477392121dca481c90d0ee5230e48587729183241c3b948bf92061dca2c6c8bf0b191ffe461858c8ffb23042c641b18ffa06c23fdc7fb03611fde3ff81b08f9b1fdc0d8400f8f9a003a3e4c7c9001d1efe3df800ea69311c421e435d871e0d72288c5630a2114362b1850c89cb159427244e78aca139a235c56708d511be2b3846e88530ec4214442d876210b2213c3b1084d12be1d984ae8af315842bc45758ac215d22bbc5610aed4c860ee9320a6330e5c98c52358ad648d21d4c39507514c0e2b49302a5f307ec97c52d98ada4b62821c1fd20854bc61cb92f0a68f0d4497652a38bc64a8a9a2c1db25654c8e3d39280a5a3181496843c38d3a0f0a927c3ad249d49ae2d9926aa4ef079493b524d83fe49328cec3af233912de2b584b6a4630e5c91848678b92219a147c39b051d08560fc821488f715bc23d451d8ad6147221ec3b908790c961cc832486530e64194432b87320caa1b7c39706dd0da61cb836886cf0e5c1b3423383f608ca117c1fb045d08d60fd8234858707fc16142c783fe0b1a25ec3bb097908b60fd822c87eb0edc1fa44f58ada13d2279c56d09e513c62b684f086470e64191432787320c9a165c1ff05950b160ff82c4859307fc164425f83fa097a1fbc3b707ed0fce1db83f287df0edc1f743f1876e0fc2276c56d09d913be2b684ee8aff15a42bf45258ad61492290c56b0a41147e2b5851e8a4715ac29140ef876e)) (q (ReplayFast.packedGroup 6 0x521473c82f505de3a543ac8e770e860d6c5b554879d263a3c3c283970efa0e545ae835b1cee0bcc74a87590e862deaa42ce8f0f0a0e5c3be9487066a2c541ad83751cee521459354879d1e1e141cb877d07322d441ad83751cee2d6ca42c2f30eb1520e34982c4a9030dcc648547f812602daa3ec35b28f717fc97054798fae2012a37c401078951b60c9818928d72cfc59e8375169d51a601f923f827248fc1065431808650c2a2ec68b024a12b2747c397073251747278e8f1cee0b140ce86931d0a38b447f8e949d1f5174727946b1d1e0e641ca8c79072e31dc0dc81c106b60dcc73a8b3b04c6064aa2ed46928ce39dc9668e7b1d1e3a5471694790082517434282af10621fbc09c5467872e0e6416282c30b26005410a545da8ba0b7473b5465a8da0d5a747d46f28ce393ca3994650b6e3a3aa32ce2d28f2519c727803f28ca04e43f68807041d51e61cb8399022e04641618e7691cf239ca3bc80b041d51d633e829ea8e7071c0dc815ca8e34844a1a5467a8d251bc3be878b0e26071c0dc85c128cd51bea328399072a05641ab8e79066e0ce45dd546d8efa1e2c389546b85b238b2a34c1c70372171ca33c215008e056aa32d45d1cee517c71682d905ba393c74a9463808e51862e38214a8bb0e5c1cc945ca8bf071c0dc815a9d1f3a3c3878e94a8bb0b1416185930d26005471682151d2a0bb4727545b86a60572a2cc3990736515e031822ca8ab0e3c39288bea8a706dc0df9402a8a351446498375191151461bc837f1a11513e02183bf278e082a34bc69b0d2d0cce36b82a306660c3aa26c03f040d512e35b86c725c5511e0f581490afe51163bb84f2a6974d2c2a68d10a697156c5ae94471a2a1304293869f0f3e15642a08d1726962b04a258d13268a22dc46b94451a164da46895445a68a22d4476879f08fa342427e94450df1512e29384c10ab62d74a2385410ab2345c9a58ac11a2a120433e84911a1634249ec84fd28954d2e687829d0e4634543cf81d70ac2344c1498c3b07261924a22934b1185512e0c4909ca7c3038c9f054498292056aa23c6bd0d8a345c1c18c86a88b1b4436a92d91a1950260ed80e1281215f2a21c17d0e721482a20c7a90d7a1c5a073c7b30e2d039607280e70059021e0b7816d0107021c041802ca87f4e0c1d1543d8dd20caaa1dc7990a5215eaa1cc7b3286f15342bf4c3583b630d2a1ac1db0af950ce36c8141062550c62dc83c4a85f052c01682b5064d50b636b8312a857469437b91fca85306340c78fbea84f36b4a1384f91af614a46c4542796fe14bc6ba4dad89fa13dc6d085291b5950960a984f4a8471b5437e542182da064a094c12d0252073aa0fc41b0bed50761cb8171039d506e0ef80c302b550162ad80d3280a00b29fcc14127f14ece39393b2a79f151c9e753b582e24bc22fcc8bf276917de2fb858f0bf14f6607081d327b2506690880fea82f094c1b653f1a7e203faa0ac4b109e15036a0681770585504e2e186cea82312e4264540d833a5034162540f83ae4f62a06c69b0a41502e3bf924d064d50262369407910622daa02c16d0329500e06b8192a803054c27953ff829213ca41ec83d1205133e25e84cea7ef4fdc258877f0a414ff61dd83b90a3d4fee0b881968187156c0de814502864e3406980c2a7f31b6418853f78962147c2788437241d4f4621b817b0a4522069e88880a7eb050436c9308a7e705dc0e753df8a824e229cec4b1248d4e5e10b8244a6d702cc950c7dd10b933561cb93de99a312842644ccd8e5a4e5a660c84502d21c8c0d884d90a1907b63d681ec996f156495e48b3913e22ca656c1df0325327e9c1932299070d2c95f4c3581c203fa0d2d3c7078905660ac829d02b2125c0d24bc984a64b9a14bc16d02de00b20d2cccd19a24a840d181a503ba327c0ac8483196e191c2498cad0f460a5c61a8bc926d64a6c46883d3253e330494482810292320c10b834b19a94a866668159090632dc95080e327394a86668815927e6327c2418cb70c8e124c65687a305262f2461a92a126d6320c94d88d111ba0f4c94f884f19820a041d181530dd6085c1968328a7e7056408987a3052e2f2461a936b0726234494f928924fa320a9f8c7e30ff54ed64688668a75f1eec2bf419980f24d720acc19902b24d0e2aa93e4956b05c49734199956a066414a8c3501be2f2414d8c9f199a076c2488481276a32b465b87e10fbe1f8c03c864f10224a7c43e884b120e11bc99188bb046e0f4c6419343275d4fbe0ef92d50325335637583288333066466a815927db035c9f5c55f03354fa63bb877f0eb94f9e3ee88cca7cb035c0cd4c8f84be09ca0cccccd02b2035c0cc8291193e056406b8375191e077c997419999a22ad461a829f0f46078c0cc92b926894f8e3718790a7c3193c23653df8e660dac34bc6970f214f76327827ea7b74d2423153d7909a22e42be53d5807a02da9b6c73706d94cc625885210efe13c20ccc5270a524cc40cc52f583d6331e0a3815c969b07bc4e1c7ad0a9d270606f80fe82b32ad45a68bc902b2125424793d719a232b464f80790f7607bc9b687970a9e33520accb4d17922ad40e98ccd27b633540ac8491090219fc33c93b5195a32dc9ea87df0fc6038443e88b70af615dc3b387a709ee11bc64f8cc107a215640a484f30efe4af20accab51792) (q (ReplayFast.packedGroup 6 0x1fbc09e818d1d5613049298ea6905b20b46fa4e638f4e15ea72ac2b1115e0dec3574e518b72010c1074ceb841e0464963482d99d638bc1768eb08c1b12b403d8e031d4a36b47188e5102320b6401f8e55041e160c2c285b31db6183474c835b289a0ac410c882d1032093272acea51c62046416c8e809ca3046416c803f04de3b6c13185b31d32083c1ad880110560aaa704c82b100133ae16d82d91c990a9e1ad8e091bf604641d6839907360e540c6837b06e6385c9198e210eaa33ac62782a7043b36b40f983970736087410d87ff0f7e17ec047825e86870c141a14e29801a0ac26fac5b900863a2a2c3c84f11e912b603d8e551cae37d42568e2905aa395c6d6839707320e6c2c38e5106b6309e6138e6718ed161e16a8119075a1834a6585871cde17ec73885b10d0a398a733c2191771398e6d681f30f0a1df41cc839b0d3e1d0c3ac8c3724de087464244ad895a38a26e9c8cf119112b672a84ad05fd37363d086fd11ea213c1d148338f420e8a256c119059a12b42c585851cce3a52256c2cd0232161c728835b00820ac441984ac8b0f1834a658e6f0bf616c473344ad90ba0f1c74a407b872e0e6403d84ad0b0e395c6fa8dd3059a398c73886931c520b2c7878015003a38a402081390fda21641e283f9021e39e40468dcc9cf310047324e6780820e5c1ca926510ba215c3f888c70276189c0c6838106f64d2c7334e6380f6161c6fa8e9500f6523c2c38e63095a37d46e982cd1cae39e47144ed18f7e1fa26e9d48f072e0e6416182c5022e1a4c6e94e5b881e17ba6e9ce711cc6395c7148e5b1ba63a561378e6e9cb71e143be826f0eb1161e2c394669ba701041cb839505d61d0c40b8c91194223941b98e948b0f161c72d84ad291e374c768826b1be13b461668ed11cf3046c0208e79102d3b461358e0c8b0f161c762c39707321a4c17982c49cb709b41358e209bff0bbca3344ad80f612b42da8e571ba709ac70144ad80f6523c1cb83991ba637fc34982cb058a0bcc08b8e63095a38a26ffce710b0f09ac71244ad808216c42c285871b5a07cc1cb83990d260b2c162801d059a0bcc7358df51cde183472881390fd2222425684d308a2397c04b87bf00b201746e68e5b0bae104c1fa4dd38542395ca4d82f31dbd01ee1508dad00f616e42db949b1dbe0b341788eb31c6208dc01f8f0f258e513203dcec500f6010ca478dad03e6374ca438f091da2523c784811b008636b47998ded1d7a37fc11b923e9d7f166c2c985f49bff0e5c1cc82cd05ca0b143498ebe9bbf499492d86229ba7521c721407b80f6043c6f8407b9b5a374c11b80f71d8a010c172820d10121fbc3e9807b1bbe37fa787c1171e1d377ea47810b24a6377a6ffcdad008608dc172820d10121fbca4794c49ba73b14021948f1ba6043c7068df11bfe53446f68e24a9a30bb4a67820c9ba736b411c8dd31be2042c6e44dd39b5a010ca4781f31ba638346ff8ded1c4a3b4617694cf11c537b61cb83991bd9374e6d682391ba60bb47684dd38216374a6f6c69305e20b126e9c399072a374c6f68de50e1e0bc41ab4ed19b5a08e4021948f041e042ca678dde9d8b0a847018e311da23b12a67c11b258d01ee02c807a9da30b34176949a9d8b09bc76d803f291e3b2410788011012201491487ef118e492c0c68ed1089e3b14a6782631d31533e2ff862706f64b4240bc683102d533614e85f2a9970e5c1cd9498a993043404654c7a4a63c12a62d2531c1937e61058df9101118361cb839b0c1a5262a61c5ff24915306283842ca4eb49d431154bf87360e5414f54bd819e0a7aa5dc095085552e62ff85fd1d42524c77d54b786b65222704cdfb29263822a5ac7d5245610aaa59d47d296320743ed947ea95f1d1c71654ad86b63a62a55c6910b553c3e08d83970732523c16586931e1d52a604980951d32524c762533f8c0a4cfc96854a79daa16e47354e7b808639eaa52c399072a0d5aa51c5a10d9d528616c8e30a8cb0e641ca9464834b010c0d2549f872e0e641cd949f045906960d2820ca93f0074165859b045d527602d807ea9370e5c1cc8edf29063a92a4cc09d04bd525e04980b2a92b00d44015493872e0e6ca48c617014e097a74ac7ef02753a4e302842a9b5b36b4a2c945e900701fc3e8c7d11006082a747c5b71e6508d62f1806f046938b62d9820f24ea48ca6d6cdad1c593a2e932947710b93a1e04a8e8590121f6c05b4e7b834a083a73bc06507e939d604b86050859393e04a80b69b5b39dc6d68e8b1cf63a3c1668e751c9e3a0601f92c69cf739d4727803f1d1e0b3410785b90b6639ec22f8e929b5b39d472781f11b5a3a544718e751c9e39dc01f8e8f059a20243f794909b5b517c73a8e4f007e3a3c1668dad1cf616e47408809041d3a0673a8e4f0b7200fc6fcc85b24c936b62938e8f038e1e140e0878b0d8a1b2c2618e871d0a1484278818d1cee39d4727803f1d1e0b3409d87e90fd61fb444488a9100e105c6fc8e810a0e14cc2558dad09f235ea6fcce751c9e3a3c166844b089237e49358e92a923063409d4e77823604647428e77291f0e5c1cc948d825e1a74165548ba8f202caa44c003000a094490a82b0a90f0e6c1ca9474a90b20a44814e7584d639d273cd329027139d67168df91d1e1e141cb877d0372070413682611d26064c73a8189290e) (ReplayFast.packedGroup 6 0x16bc1da82a51dfe17f41d881cd039215b40dd856b07863abc72381f70d0a046416e84bf1e4e056c92a846911be2394776922b0b1a1fbc1eb9225027111a62b6856f08d10f561ea8af91c3d11465c983fb1dd9112608c82dd02710f56224860b1db200f41528eff08a23c9c04a83b1039a15b42b588f71e160eec1e18eaf1c8e3c5c0fb8119031604d43f487ed0f7e21641e08b9307aa3bb247bc45119a2182e0e681c90ada06ec2b784c31e163c5c0ad84d51dda11a6032840d07e1114622884c51db111467238039039a13047858f17023613547768b93078221743f8818902691126798844908b23c9a224cf37054a3bfc04a84511c8e062c05b87d90fda1122228c0391c8d112601c818b05d604f2152ce4708a2387c2b6856b077211a478583c31d5e15bc1528f310c161124226843d1db23c9c01188f7097a1a4479b42a588a2387c01c8c451d46024c2b6856b077211a478583c31d5e04641528ed9088e3c9c0c580b70fb21fb409a42a588a2387c01c856d0ad60ee42348f0b07863abc08c856f075a0a9421e8023097a1a4479b92d705ba0f6e717885c854b16c41d68c451d4617fc2288e1f0072024c2b6856b077211a478583c31d5e04640fa81cd0b32168425e801d25ae1f04954885310ba3bb43df87f107b604e4152858c88a315b42b583b908d23c2c1e18eaf02321144798844f08963c9c76c85b10082499462ec85d0fe2063409a4c458ad615bc57bc0a70c2e10f2270c693059111a60e681c903763c5c0ad84d51dda104457b446789c61384234846726112e4e2b6856f07f210041f880651bd12be61378f3095ef15b42b5856f07de0fc42cc801b087929160218df894834ca435748dd81c64f720e6c1c9037607340ae477b83ae188695b857a839b07342b681c30ad62904310845d08b218cc9c68f2715ee368c2958b988c4329040e686631e622914793877b08ae111476c8eff0b6217f446e83c710a6217442b922b0fe2231c31085290a5e10b400681351c8d2376021826b1cd91dee79381c31c3e4e3457b88dd0ef61e0c2b6875d17312bde2b6856b0a5214bc5c94a41839a198c31b8f3114822916220845308b63bfc76c8e1f007a521a520c1cd0ad215b431b8f310ad636745218f271482115c2228ed91dfe141c78583c31d5e2914723804102320f1c574d2c3026929162b4856d0ad636743c1877b0a5a1d746d44a419e4e15a42b681c31c3e4e345ca88dd8316391a44ac50110ab225442a4789839206ec0ad41cd8ada0734522856f1b1e0cb43c48d4b06a20d2c1aa82910532303465f8cf91b56319457b86d70432037c3278e9105024cb44118e6d106e0b4c18747898ada15bc6c785691b4a07240dd87a703ba4a0442687e50f122bdc070810100e6056a3c4c5690ada36943d39281108e4a7c42688850ad6367c523856f1b1e07243c48293181a3194071864f0502085c10c8cf906560f0c785921f0a0e4f820e6c32d0ada15bc57c81cd0f46237469d81dd2502213442588b911ae2904574829318ba19aa520c56b0ade15b46c587830ef64d14a1d86670a4e364430d875c91bb1e8c57c832d0ada191c33588db11ba1f94427932314822b445988c350a4e02aca694a41865a191c3d1866b11ba213c99188d1253e2be46e2856d0526124c0898bed188a34bc6f480e305024a6c944823907fa338c7368ed9068e4b320e6caf9065a15a42b6856f1b1a352467a8af50526033c631856f0ad215b46c680e3065a33d457a87a50c8e290452181cd039206ec0e1866b0226236c46888dd110a4a7c427846f08da0a049ee83a307a2107c10b824903aa01c40549405172933d63d2864703b21f463e883a295f337142b4856d0ade0d2c1aa82910532317457c8d8d181633dc6d38c6315ea03849448cb78f3a48b257cc78315f231a631f8cb698bb15b42b786490c8e3172598c7a3256e4d1257cc29905220d2c1a881bb0386500c2b68b3118d233d45568af9070629d2634cbc1163a0e0c6084b31966230bc1c18c6899eb076c3d1856d0ad64bac95c8cf5287633f2a69c56d038615ac9918d470a564e345b847d1a56a212a040c7d10101534627d84fd1815532e1dd83c2a98b01941f854c18f5a155c9b854898e7205f41b654878bfa377e2d88ddea73f01bc9cf54678f621c6a38ec7ab0e394aae08c868505ba04e495582b0a84b1764738534b812a5302963c2b1242a51ea7b0cf6105b60b747a44f619e9a0bb47b044af8b1612ba920c5d707e548fe3f687d89d630bac0c4924a9d57166c1194ea785ce062474ad241041d048e04a80b281230ecc09180910f7d3a2e04a8e818bfa10aa73cc2eb102e062447287ef249539c618a82329ccf1cbc3ac4e35862a0b1a717c7f10271385e1fd83c49c1b1dfc3bb86c90eb1382637594249be300ec01a8f3e9b9309640bc8366905b049416982b11c12083a256c82d0b0a08244009229105612b2416c2ad291220bc40382068c1b00fc1ad811904a2206c914882f10020ac42c2820e895b0ab4155858b001a0942153c4ad00f6183402185b9105a37246fe8df105b20464107880110122014405882b0fde231c09d818d054e385c15884c10d1638326e4ce2f05a6010c2dc820f1012216c1e287ef1c5e399c71e840107f6390c6e48e351cdf01943e54e67823204e2717c5b9008638bc173820f1012)))) (q (q (ReplayFast.packedGroup 6 0x3552653ccaf195214a4653559b968e2d242948b4eab330e0c6b155978bb60fbaacac2d522ad564e6b08b7706f6344aac8cb7b0a56355a381d5510e052dae1b8837d06fe2daaabac6932ae928be51795912b2613e45104a2f945e295aac9c4fd2b214b7e96f85db0839314627e84f918a12e5e27b8b96945f292427b8a2eab23290c27d8a26ab1f13f427c8d2eab1b1e6c6df52538d8e494aac5c37d06fe2e9aac4c37d06e22da2ac3d58516960dcc646558586fa0dc45b3558386fa0dfc5d25581a3ae0ff48e1557f93f6252c1be89aa8133026c04c81ceaafb004400980f4aa5f1b541e9952f09cd36ae15193f8981f306c27b8c0e9b0b4d94a984d739ae636ac27b8d849ae713f427c8d72aaf706f419355798992134434886ceaaef0eec1da84c6aaeb553c26655738a821472ab7c17d2add55c62958169248955be2a084b6aadb1504290556b843250caab4c885109955961e995650af9559e2e985f2aacb501c9de5563803e0fcaab0c2191ed955361a3954caabf0f24268555d837a0dbaaadc55b033555660fd81ff0649555e2e985f08caf196c32b555585760daaaa9d5510b55054627884ed02a20fcaaa8c3bb076e13b2aa7c1ff07761a742d5554d856e4ee2aa5c2dd218d05ae393816b0a19552687283fd21bd551e2d9820a8ecb1a742664703a41e13ca259c4b325b11bfe38187650dfd55162599246aa8703d40e7554183ae29ba9d3c5470a452206071814107a61b64440454b8a964e9aa9fc79f0af954f6011801d01e954ee1599258aa73054c19544e5828213929f0c7790f0e1c4a9eec79f183d3da69ee93e12a7243f27b0cf611ed154e616e82ed219120f61c886d9107a50caa9bc1b30a412206440846eaa6b06f419555338f4615f2a98c7a30ae94f869ee903aa18b4f84862552f835611ba96ed2dd1f4154b60219264aa571b342e54081806a0202a94c6cd079a172aa7fd4ff080d549e91492e0a3471d1c3a191a2aa4b17441f2552382a60ca28eccfa723920ff48ec5521806a010c7b8551f910a11ba189c8350625547621f84530a453d861008f611eba0b647c1551ba4a210b2a8cc54d24a9545e19c8ce6aa2b2fcc19b8bd6aa2701ac11950e786aa17da862d0e720620b74862551188b615faa87d283065554363cf94f6aa17151c3ab550982fa0dbaa83c06f04613da67b08f68aa0b161c38055038a8212c426346fd8f2a1a9c37e53d3a7a615f2a80c0331ec553fe43688f0a9fb0f4c27354fba45223baa7cc129097953de27e81cd839a15f205cc6d70e0102d605c8003016949062098065248153d67ab857ca9e723b446a4ed19da204eaa78c127058d53be03283f2a9db04ac16354eb8b26163c18a8e71003a0b2a416c68b1059183616a860ca67f0ec499f42c18b4a0b0292fc5b124bd53a604984689c2f00f470b481785d6205a73cc5af1cf151661a38cc6818706d40615273a8b249caa73c5b1077d4a160ed9284a9cb00ec1054eaf807e3aba38ec3970e393ac601c8eb0a9c700f493253cd8b6248ca069c55b01a527060ec89c0a65b07e4996528987264a226f8c0431be133362a38ccc8a9315249e652d7875a4b5a477c1f511dd238e0f888e2a68f1ebc9a349f5a9c653944fa837312c553961ba83811289538e4ef8a1b06f6251aa70c09329bf17fc12754dd8b6a51baa00c6eb28010d0e2e985d50f210b4611b82d10685536e36b8310a9b3094ca4454d78af6501c23754d582e61482a69c06d07e153262ed83f2a84701a40e7540581c211aaa01d40320c20b4c81b540385ce0b5486353f3869208ba9f0d3e105b60b6484853e1a0b60bb48b353dda7ba45f41769064a7bb0b6c16c90a8a78b4ebc6d68ebd1d423ab41ad830509594ebe6d682371d79480697b920104654ca634b82c89e6f13e479b53219152222a975cc6f01be2c12954c37106e62d2232bc6570b554a1606f94192689487e3d3921ea5030384323846ea4ab07bc9d752538ef21e043ab490d8f521c4a2b5c1e7121a020c2b593f2a497078c949522d8d8a1c62912c6471661484e0ed943a9e6f1e7ca114f318d0a0aba793c10f093d3c5e17882c69e170d2c0ae4eff8d2212f2776c6930d9d3b66961813a9d5f0b941064ea78b8e0bd410a4ea38b8e0bd4025c04b042912be28384af26952e562968b949d2300041e24e6d86e604ea723c31506ad38be01f8ea69c3f1fbc9294df985ea518a6f4c0452991371625e84cc9b470c54163801d1ce1367e17a92cc9b1f00fc09c4cfd8b8e0bcc9c0480380b2200a67cc315058933de0ed921299c70b3410a4cd184023196055827288a311449324c63a4563a2a62ec1dd0f4e0e8c9429320988b4a841e244a78f7e129c2c64b93970e14ac6c04af981c2076c47bd3c50201182e089849e88d3063c05b445190ba1f7405b4449a8fe4a841e343d591da23021e1c05d0ba20f82152c6831482492a0e6cf570e0106ee72382a51db206ec79383c31e160f54020811b03990f0e0dd8f2707aa0a9476c856d0ad60eec1e18eaf1c8e010408c81cd98ba0f1a0ddc1c90376391c2248f0b1e2e07340ad4449854a3b64020845110ba1fc42b6856b07760f0c2608eaf08923cda0e6c1cd0ada15bc26a8eed08225312228c3d5054a3b642d883bf08a23c5a152c2a51e1607340e481bb1e2e056c26a84691dd90a961ea860b1e6e) (ReplayFast.packedGroup 6 0x5a36037968ca187430c17682db20b15526aa48f66ad1b178c1f9568b8dce13ca862c3ff2189430e81782dd21855a2634b82c4ad0f1a6434a879089eb1b8c3c8869909e94e86347868d0f214d860ec93a09d77038c9b04eb99d763ae40e756858c9e086448355f18f4e0774af856838dba1b6c2d555bf8c5e56fab39c1d92ce55a06a79950eacff051c0f5834f02b959f60ec80e10f4a59ee323935cacf30d4c2fb5677869e4eb2b3ac6df0e2559cea1f8100acdf17a4b3756718f4650d2b37c5ed25291d5e3d4875690431e7406f928b10424a22b36c14902b959ae2088aeaacd31e74a1a88b5116e23b446b86f92ccf1db433556658dbe13ca457c5b5115e1a1452056638c92037c0cc566187de565cb2fc5df0f2159761a185eeacb7163c10a552fa8a254bab2cd2d5032951a627d9468abef07ec14745558aaa066a77fc4d11dfe1322034c06907e1558e324950eaa5f34e41b88d1e996f192465b8280aa1f1e7433554858ace0e4c3279485050151a6323879d0cd6235446d889128d15416a1f80fea9fb0764aea5469910a54ba57fc59f2ac52bf636a84fb29f92bce34982ca95d701940464487aa0a0e8a199c72d06662bfc24386bd15871dd43bf8716890f1cb42438ad306660d5457f43338e5a121c569829b0e5a121c569833315f92aee3ce95f6953f054ca0092472a0e543a199c79d0e5a2a7c324872f15860e3c38f9347155e24bc1a58a8f1576086436b8333107220dc41288c1035e4a22497c1e9075117ae365875e8aaf1afc3af4487890e0e7414f44878e5a2a7c2438aff0e5a24c449785eb0efe126e35e890c890f1cb43978ac30936121c293921f15f6155c1b98a7689371cb41a08a8e890f1e84396872f15860e3c38f946915be126c2438afb15d61584991864f15e551a63d0872d0e5e2b0c1c787750e3e4f5c57d848b15d651a41d181d10afd51a6327856715e721344238885117e4ef436a86d707a22bcca008abaa7af1e840ee932309fa4f5a2f5c5eb0bce4a5209ec885104d04de2dc811b28d1001609e8005026d595e2eb84130be51dee3d1877aacab0dd458a5643876e590ab29cbdf16320dcc5f4565196de342c1bd8d44ac9f2c5c5fb837b17b92e961ba8ba4ab4f57a4ad3564d8f461e646b0564b96ea35742968d50ac9330742968b20ac23360c69983811705385e2d88e16902f16bc40b4e79807239e297dc25925f557ee2dc9610abd7186cafd55b58f3e56d2acfc79d2b3d153e0f5854ea77b193c9de54dd806e5372aa6c6e52a99152e396854a89671b8c25955238dd6548aa83c5e32a0d129e1d984a688cf159c2334cc18ac633029fbd3fd27ed4b7eaf592deabf31b2c1804cefabf254ca5e8cbd119de0ce41a08cde981f156436584d097f7303c5fd4cef99de0cd469b54c988ea5322b02c66f2c09591e879823722595916890823721b9590e2ed85aaac83496c1df45d38ba616fc2f9563f848a2044424563d86b64aaab1dc0a306be04ac0bf563982aa073a330c5d30cc158de1f39400ac6b018cb065633837a14820d2c5b90349089602e8224ac2f585cb18c33506823402b17cd4909f6356ab16cfa52c5743e411c912eac5317741174cd996ae0dcc66c53678f464d9c3345627831252cab12c26d0eb12f465f48c01066e2f42b11c5d32c4317042f9561f97d2487c5ff561d8b82555ab0dd13321f608e47d356198bb611d433056179ab60ce4672561597e22f5419b8c1aa3b70ff48ed4e93812e3a4ab09cfd704723f829e3c5b521f9447e72890b7a78e50c27b6d0b71ece3e1c11b8f6ca16f447c11d823d216d447e86b8239223d58462d890faac1f16cc2dc91c8ac1b1774118560b8bba0a2c11846ad806e1ab2b04c6850d5d581e34186aeac0b174cb01c5bb0be553465f88b2106e62f82310c7a30c412fee6008bff09f22fea607d4d1181d442601481ff263205fa85fd0bf04724422b00c5b1237957fe02086acabfb00fc7a8420d8b660832afdc5b102c51b2636485caabf31e8c95b55d58f4257541d155f7a56e54caafac7a50745513e2dc944eabe71e943345531aa624d969b28666abe34f5c99155ef87fa403aaf6c7a326e557ae1db83b5083957a6af4837507022d92af4cd2506e62e82af3c12f0999579639181690a5a1432af1c3711a555786af0837507022da2af0cba706e634aaaefc5c31dd953b61b694ed06d1554e2599552abbb1e7c27c94f51e6d576eae58adaabb306f40e280a92419575e0b9938cabab161c37f55d395b60e0c554422380ba088aae0c37f2b8157463c087790abe18fc3ae55cbab9629bc1bd8ac0ab9f0ddc1bc8b7a94db0df41b88a6cab9b0dfc1bc8d14ab6b1e84ada4c5f81c2037c62f55cb86ea0e04536543783d650daae4c45b24a9571e2948b72ab8b07742be55c38c7e4af2ae0c3791a2556fe31d85aa839b1e7c36a84f9039914f629e8756aaf70accabd836aaa4b0174a9255bd83b65432addd5bb06fe0e0453455bb94fe0df455b55b98a823712adbd28309914ede3c08779276d56d63ca8d5caa8f00ecaa355b386ee3452ad8c3771a1156be85190f905b245d2ad6c259015156ae270928309994f4e9e98404ab53010c01f9082ab4f2dd4688837b1ab956961b98d20ab470dd45af43f78bb60fdaad0c693058d561eac38c9d1a260ddc5bb559f8f3e1e846ac559d8a56)) (q (ReplayFast.packedGroup 6 0x11a604a846898ef080415082cd295e3c4461cc2ff0443087c2628090843f087c78d826d1cca088475485b9077a38f415381191c5d0886a478221077a1332110c3bd00f616e434f8e3d1e1e38ba10fc3970732087c78f82211d523b143498e65058a2eae1668df4844308845d5822101560ef410082a68443384c1108e9d06b61f02110c221007a010c70982671cc908861cd839729223bd41de8e3d02320b5411080ab04ce0a9a110ce13012a5b8210fc5b1075a0e5c1cd821f1d3a524477a8c391c2600f496b809510a621743f88e3d05d617f46d682211d52523ca634221905607cc34281190b1a1efc1108f30987717046714c3984ce5af4732421f9c7a30ec96b8c39043e3aa261dce3d077a01ec754924f18730b7408c8c2780820f6a5d5c26b1cc9087e2ff85b1077a0eb46d681f3291e01ec71e8f05007a024c96b811b0d06214c3df92290b1a087ca70456d8ada4f8a59ec697059505de0bb84b90a3d040e144823081fb03f40d1810291031e74424884b11da235cb338700905f06f41b5478d8af622cc287473f81c24a6a35fc23b0e011a2639995548d0f1cbc95e4603a6ca4d12291c7b50a4518061a093228bf3086406f8649120e4f0c08044ad8f021e343bc8343251d0ece1a683a18dc21c6a1c5c649070f1e8c95b9670855f0494157438583fa07e4139430d8402430c8b182d9211509e62d885b523f902c601d820f28f202c213bc5990b2217c210dc59d0b2a17c2104c59f0b2e17c20c2c1fd2bed04ce9238bd8823b5004a839522812304cc166811d1cae024474c826504c63b6c701926b295220243ed96e51c61024609982cd023a395c6d68397073202441ad8ea5291a01ec764803b030a3b7c6f68eb31c6208dca678206830b0474048835b1d4a01ec72b803b07320e5ca468ec911b220243f78eb11c61024608e8e57072e0e641048ea5291a01ec764803b012237b42fc8e311dbe20243f78eb081230e641cb82091d4a523476483b3023a395c03d803b295204cc1668dad03e6370c1c58eb3046e081c4008809100e48a43ed88430496094413c82770c060c3410d8309060e1f24048811705961a4c76f8385030a06c446183a10e7e0e1a1c2c38901620e1439f81d926110c3608e8e571b5a3acc11b839707322f32104c133059a047472b8dad061a18047598237060a08242c184ac8c030c3408e8e570bf200ec15345f982660b3408e8e571b5a0e6c1ca8207041e236411c85b3294e3b7c6eb8edb0cee1c3c2fb808b053d0c3609982cd1b5a2004914882b0bf20c342c582b1055a003410c824a861b200418685f9a452047497082a6861b20044158133059a36b42c586010c0617fc156830d072a0e5c5ee8edb1b860e2c2fc867917c517e63d285f88267047472b8dad072e0e641cd868702660b4c61341338d0e047472b86891c0600eca5081328d13098ca5641338d0e047472b8dad073204cc76f86891d6608dc1828bb68d1352943878ed482671a1c7188119023a0a9c72b88e310121fbc0c481328d0f047472b839707323a94a4d948d1d9223fc718439f84361efa155c2cf18ed04764408ea50d7e370c6d6839707160e641ca8b3d1d660c141358e0304da098461c8edb1d32335c167947d073e0e8413c8277103620bc15582ad02420474344868726112cf64408ea51c62046459e82cd05ea3b7c3428baa96a336b41cb8399162a08645a84bab91023a94136826104d630e476d8e99258e380a59ece3111023a941cb81b9038209ac61c81931c060b540c48b3c8d7f2eac35f8dff1d491afe7188397037207041cd826b18721afc7014bab975622047528c3984c252b2440c07b04da220476d4bab9d660e5c1cc839b072a30e461d833517555b9e2389240adcb00e40c480b6a9ef1f74466927091030e5c1cc948d1d8a3b2476f8e791c611afe0c9818916550c4e3278880817313f43cf8339043202e4a7b88eb03420c4a25dc6bf09755b8e2ff8626adc3062409d87eb0fae02da9b5d36b11f15b7e47586faadbb19f438d56db8d821acc2d556cb8bae0fba348c69125b105ee0bd96caadb3052496256d790be0f72925c2632911148e1a6924a88771cc42d5843b0a455356347869129a95b560be873906d55b4e1aa92ecada3175c73b56cf8b0e1bea911d2232d495b361aa829ead9705dc01656c986a6057a25dc7a906a61c5a0a8c4bb0dc60542ab9c4352ae5195632a9566819305f406447318e621cd42d556c78b6e1d141749606a6b316d49ac56c58baa1b8c2d556c38506541a001c5670ac6000ab60d6a5031621dc45585329137202c44d56bf807a5a9443883c4ad7b0ba46fa56bb80762362217c5670ac6025c302842ead73159c2b185650ac236741f38d92ad3b5aacb4e8530aceb1ec4b3a56b78092103457556b5918a48ca001c86310be21d4429842900060f12b52c5670ac65a92b59c26f1e5d4d661e293592d631a0c2b1856509514c862b185650d0614c499084a88a63158c2b087410a615abe2b285610a0212ac4448892ad5b09ac73956ab8ace158c2fe8426ad5309b479c56a7912e1402b52c09508515a8e0c584ab264214cab50c18b0a6512ae2b18565023612aab4fc4292d3b48ac453569b8dbe4b62b4cc2cd223d5a5e1358e26855f1a2c15756958bfa10b2b49c7b326055a46023806301195a3e1cc86e10f21) (q (ReplayFast.packedGroup 6 0x57ee91e8a1308fe280aa35c3b907761c94a35523dab5a273c50c87952902154c4c8839307720eec2b081d70a5e48f42bc88b11172230ca2a946aab5b154c4c886490c9e285c2408a02a47b13e4660d213140d273eaf6855313220e4cac98a130ac21e640eb852f1f3e281cad68a0b02d21c8c4e7946d198227ec23e8a030c9e230c26b84df247a14324e7cf9f140e154c4c883932ae205044e795f78dc24c94b3b55ed8aa6264406f80e3124e120c50155ad876a0ee41dd80c90a8256b436284c6ab5b27841bc89a8ab271ecca1b45538526154a066c3b5077203342af8462aaef0ed41dc8462aaab1e74aa8c0e12cf5550e18e8232aa7f076c9b35539876e0eec27749e587720eec4f280c91445533e30d8668a98f06cc94954b1a962295c3d18a5ca9631e743cf8a54a95b586c3a3962ca957078c1d45207a40e0a3a2a9c2910aa54bf6333807925f952a632395eca9030edca404553852a154aa52d3fd1415528e2ad8948a8db0eec27e84f714325a6c5034abb89fa2aea909c3b7077625be0a484ee8aa7154c4b74f9f8dbe55422a9d4411406285c323892701c2154c50e87971f3e484c509946d0332526e24789faa8db074c9e5d34312913e7e493807913f6123c4938553143a285ca208a0314263e7c505852924493e7e0ed8647076a0ee47cf93fd12924f6429780ab27964d9a7cfc5272449154e1dc83bb0aa6526c5054553a8da285c493944114060ed41db855300f227ec2a78a13083a086c91285272945153e3d6854e8aa7285ca208a030c8e03849ae8a130f5a154c9d188870fce04040e992771291154e2ca859d0776154c24785f31f4a141c7cf546d942e249ca208a030c8e0384010801900e60234a36935d83b61e8c9ae54a38d7a55daa50c3b90776526e39685470a39520636886d527fe281aa20c65f288151b62478a12a8d7278439180c91415484e07081db02021f8c45b93452426503c2938a0b27fa2522a20c3b7077203cc23d53fd82e64ff29e1cc350ec34f0c46e41c981e61d820a7c34d0dc20e6419383250392053cb058790998f0d3c663541d83be50729fbc38104414f8e1108b6b29014e0e1bd8d08a6f34de44e3c2e9138d4de69bc903d05ae40aa9bcc2d505d6432a718c1671c61397ea438e5e9cef177c3758e76a6e70d2c98b40b98dae02e299cc34b2a454b3e0bc95aca58f13f49e950c38bbe1b7c73b430da1860c3295bc54127ed3a961db83eb29563a92303c6070c121e4291ac0992a854186850903705b6418290dc63d0c6216aa871c74f0ea61342798c6e128813c7eac98f1b9e362d9c1c08d289e370dcc5d24f118b22528a787c54724693c163c387790e353bd6b0795fb21bd0ece3da83b29dbf1ddc2784edb8706345a76ac14d09e1399e3d78e669d9340ec16a90c89d730edc1f595450b553ace543833715053aa65f8833717a938a61ad8e2904a13a9636f84f09d3b094c1474e9982d2087a732c0e109ee4de4a0396709caf0e4c23393bc9c7b075c295857a9c631c9c10f4c79867231e2717d533116a21ac20248d383b654fa332c74911a61992709c1472a25380e99c80049bff1baca9c430d861a438a6ebd4b128f504ce09980ee9b8709841474ce387a21072648c01b0026023263bc47129a530e6b53886496bb19f42fb4b518bb2485a59cc01b0026495a595c7ef0009271e17382d320d1239e0e281b70112056a459c6e12ced205e9c180fc8fdb0acc982439f8daa13ec38042718c4e486c96842698f6a5b4a10fc1d70a564acc459850c843b4b3c36741cb843e02440dc81c11c7a087413481cb031a13147884269898a065a0e5c27104d2072c3c283970efa06e41cd839516522cfc1cf857f0eba2d2430d863503ba1e9cac3864926e50e7e10f8091098a0872138c21d1c7a0b9c16a8e651d8a3aa2134c21d043e02442628e3d03960e5c0dc81c1072a3c440cb818d044351ac5b595cf16b9087671e81cb072e0e641cd8f1f05d609a4732803f0b6e09c41078801100e202c46782211e361d0c40b8c91138e321461b8f05291e3aa408c868506b60872110ce3d1e3e0bac138826f044109c61348e651c7a3c7c175821f01221e143be873d0eb60e7c25f8f0484d33c7c3c2877d2c4a38f4175826b044338f40e58397037207041ca946d1c25087610e8e9c839738f411082691d52523c0e58e651d8a132a0e5c2691d52523c78282211e22063408d82cd1b5a071c0e581b9038200fc09d87ed0fde201c47296c71e3e37b475c8237289908861108f1f04d23aa4a478f05059a071c0dc82711e361d0c71e88e7073f1a0c1cf427184422cac1348ea9291e3c1478f82cd1c7a09c4732803f299e2362595c2211e3e09a4754948f1e0a071c0dc8e131c7a00e475887ed100e2364473ce6505de05721cfc5b7007e239c357426996a239946d681f30f0a0e5c3be81b903820e641cd8e3d023230e47888197031a2cac74e949104d2099c77a8f1b0eba384c1d880950e8e00e42348b5b16720e7c3ea4b2b872e0e6c1ad8b2a98732d44732826b1c7a06e40e08e13032606241108b511cca09b478f8dad0f0a1df41cc839b1e361d643a18b2716b6086459c4b518542080461c8f11037231dc74e835b072e07041cd8e3d032e0634595cb51165531de63b803b04c6384a63bc39b072e524477a826518ee3c6a66bc4c505fd) (ReplayFast.packedGroup 6 0x4fc2ac82e705be1654a01930f20e63bb4387909c827f26ac2ac8941076a0edc1dc83bb13920dec1c089a30aa603244c489b30726122424789b709c637d48d5813f2371138e3cc95708913037c071891b091226b209fc3b7077604fc27184ef135d129e1da83bb099110b62ad93e48447088c85e842d077643b41dc90e9076a43742838fd3012a168c3ea87dd245621741e285832696129c87845a3adca40da283c22304c642f2216c3b521ba00f41318fd284470ee487480270b4a00ac111881d25a20d64164835b218d0f6609283c110a648ac44487bf08560f64a2e4223877243a43028097077643b41da90dd10b621e4216850721e2129c1df40278446009c7e983bb076a12ee22d84c8804f088c1dd90ed004e0b3401e903702360f6e1ed83c0894f16c422c90f484475a64013c3b50976437416680270446200425395a9041d129e1da90dd084616542ce85b3237e46f433b824f883617ca111c3b5077246c42d490dd0b3a48a411185b30b6e46fc8de91c104de099433b9003227e4a3c04a824f230609d4992964484470ed41dc91b10b5243740f883bb23720edc8d583ab04464c9489096450ba2460c2c686830d164704178915a844748ac91485a903e209d4477913f0506098c890900300ba174401d8095094e10b2013c0cd084601cc0139441052a0a4c4b989812cfa245a013c3b5059a4c948908027227e088c40095a9040d088e1da83b923620edc8d585a5005648a440692d104460d641ad83030596456a013c3b5076e46ac99291210ba201741dc91b10b5207c41dd91b9004e168c132826304be46fc80180c90b66551c01d809512f2129c40045a98bfa18142d491be89770ed4148829b05324c9413483510436460c95f964712fa259c4c0891713064aec4694423897616541da859d076e108c90b92dc8b53099489f44a585660c94191877f105d108e21184bb0b2a167425285a9121e485c4b8912d047608e44df90f2894b1294487cfa1097616542ce9216894b12ec2528423121e0d1c25d89910b2a167490b9198932325c42ca859d047a485c879490f92e209b41308991121e26fe1da83bb23320bd4266490f876a0ee411d914b23c247c4896960111f24c94429827529f5129621184bb00420ed42ce8f8b12e212948c1823b237a44844c88232894b16541da859d06a617d48de442389760ed44a4842321ba12941da8991237912961da89ab0b4a00ac163915b05b2420a211c4bb129226ac2d2802b08460b1ca0144238976108c4d584a5121e0cec4b8490fa4fa0332252c94921a60eec87683b921d226ac4878371094a141c4f2490f8b2a1674066834d0bea43ca252c9ab073a0dfc62e957f1462530451344238976252421189ab094a0b4c48744a58976252421184a5289e08f411c899123320c5489649918b2a16742f985f5052a57da487c5950b3a513c11c916f222617cc14a9324894b169401582c7094a25c411c85a92225129616989aa884712ec4d585a500563d9421182c70949108e7b289bf1f0a16e44c884bb1356108c252cf7d05b23d52211c4bb076e0eec7048a2107723e647ce8f95121e169401583ab062a0b247b5835900ba279425283c510a6217c3df8423078526fe25d89ab05ca3d524c8c03700863d924a4c595003208523a4c5b9041512ee24783b7076a107433e8949076e0ed420e867d0e9229543d395c5117a213c991832d0436260445d833b13b226fc37093b9241212ec1598f1a8e930edc1da841d0cfa1d244c8848905320a4c51a80cd04364c944be899901c61e9494588d1253e4a2445989d693230edc1da841d0cfa26443d294b113a709a406649918e9224cc4c8839d12660edc1da841d0cfa0a7ca208a3519ea26a6196815e9323154c06689990c92037c4be866b11a24a7c944927d13ad1d261db83b5083a19f43d187492b8a2526066826904351d263d183b7076a107445b88d70cd6191c32488bd109e19f4249847d125626540ed85532bea086c4b9832d06760cd44d689d30dc2482425d8633929e0e0451e42238ba2088a0f0c77f0eb103362a983b7077626441c98749143a18cc4d48a1313c251b4066894903ae57b4ad684832942078424c8a031416285c29587a32aca4914503813f09dd03363a48a1d0c6618fc06649e18c66124c4fd41e18e922874a508a0b0c6605940b489490abe07824d4c6330e9207b450e46338aa60a7c3a48a1d0c661eac2ac957701ae25243ae875f0e5e1b2c4f083771351273e0df81b7032d249e06f890183b603fa3a4c7491982284c4e789490a4e14a4a5248fb815603fa3a4c9cf1292156c3a4861b1982284c3cc8553132255dc05588fb2796249a47dc9cf019625223a4ccc114261e644e7894928d6154c4c883932b5a395c9fe8a0b0a5223eca408a191f3e281ca0c8749120222e4422857b0aea067ca4dc4d70a19506672b83b50776506247dc7990ac20ed41dd88bf11f61d24a0cc69f098d4f2e06f923d83b650642bd4e57939e528a660d3cb139f0dec4e74afd8ef250da4e7ccc11cae0684afd89cf14321e54ad6855313220e4ca35948107760ee44f080c91416158c4608891247a284c57e949a9caf57eca3583bb077227840648a0b0a5a05a44e78a190f2a52042a98991072656b42b188c3108a14349cc8885120657b43fb95391cae281aa9cc13f2a71))))) (q (q (q (ReplayFast.packedGroup 6 0x21541e041e38a9a156452d8541149a1c8c2ad89592426290c2b2848903c628bc52b84910daa1e5452a87f9245d078e1c184a5136d03261a892928057032424881e3043e13dc064854d0aca134c01582a1145e4c142ac855b0a822744518894b14460e440a0879902d2075c24084991c7a287c1dc8928843f03242a681e309a600ac150821f144e28bc982855b0a82275c4ac8a4d028205a424485650902126451a893307a6074c07087fb11064ef414a8998843f1244064c54d03c6136c064821f076a134c51785590ab6296c2fa8958876b153426d80c9043e0ed41db841d092611f422c8073126628d41dd854d0a461fa40e980e10ff2266408087df253e142413f4489871a0e4c2a98998843f15340f1802b0542149c1da83b709ee087c20e849308fa01cc2c481db268a22dc3f1810101c2037c3b885590ab618cc2a9421f8f4613dc2b284d3145e4c142ac855b0a822744518894b14460e4436c940f03ae1c8c4588489043e22fa26dc54d03c6159401582a114aa13e427b8a5d145a15642ad8541260a29844ae8a4f13b205a41c8814103ae124c23e940f126a28dc1dcd355116103262a681e301920ee44cc845909b6236c4688885253e165429289328b2b124c2418a27146a0f4c9de452591fa1426124827289b71fe433587970777156452d43b98a9a03240f185950b3a0ee449984930be50ee62a987a5071a510451a87f90aca0ee41dd80f703b233d4070849f0cd60cb420d88db11a2221494093a302c2136c26e922f0f9a1c7c284852514991fe63238649146a51044cc40c983c600ac1508527019216240ed934511622cc4324922509ee1fe43b894410ab6253a3fcc4f70a4e1dec324821f0ee251042a08a328ee3265423e8992843f192432087710ed615941db83b902d2087c26c87cd01b211ec2ac8a3d132a1fa61c085528b1313dc27c8565125224dc98285590ab6150448e8939122624c41c886d90e46122423e892a89131e8c32384888193124c06441e3a426078a291c55b12b1122624488c283c7148c2c480cd03c6254c01582a1070626bc2d2c35105ed16260f189530702148e2ac8a4a83c700ac2ae8a4b055e12944d7837f019a148c4ea82a313d205c40f18192855f292c2d285950fd100ae2d28595242600ac15789530aba292c2c487e983be064c98781bd02e21b3c0ae89e906a20dd406645898aba292c25289af04d20dfc06642af80560abc2ad855912c90abe015854d0ab6256415784f912c11296362930e855f0ed41dd8269019a0dfc4a086c50999086e1a892be80571534015858909f2156452d84f909f61bbc1bd8383070227bc4db82af0aa603340c48999264a0d444be829b094a086c4eb821920891626909854d1486075c2ac8a4b06f60e0c1c089e9135e154c0668997264a0d444ba829b053212940af8a47125a275403985f8891322e471e40c98b2a1674a66402b8a9a484c1dc83bb091200ac51f80c90a8627a41bd8a4a805712241db83bb0b1213dc01582af0fd213547e782e71f711fa67e882e71f790abe1da83bb055e13547e8911f20010abe1da83b71ffe447c7e7402b831213dc2d2802b076a0edc1dc83bb0ff21354157903120fa16e473d82cd06fa0b7c16382c9019a1fa483647f989ee06242d2802b076a0ee41dd82af210240d488f82cd06fa0b7c16382c9019a41c43f4c0c9069a29422c4c5411499122690985890fd220bc1da83bb09121fe2417c3810ab2298a3f4c0cd04d228bc23e8a388b13484c29385590fd21fe42a980cd0b1209a4524458985360a6441780e104d2075c0b4899b14ba52c453183930c9e1c8c2c484d9043d20be13489368ff30e041be8a6313921b141a983008fd3295c52d85f58702274a2d4c853105d16262b181b10ff2230c44f949a89131af426644238aa60334134899a87b30d2c1ce8553264a4c5a1d5c0950c0a0942157c3b70776417c26a905a83874b0c1e0402783861e42010c6e1064900661dd83b5004246e41dc91b1004e165400c8215059a0abc179915b0d160f64130913e855f009c1da8021238209b401083b5077646e42fa91bf1cf2420a010c3b90756108c013848923ca37e48c783bb23be17d401e80210b2a167400c8215059a0bcc84991690236062409d87e910560abc1818305046644a2244c3b9075617d401e85950b3a16d424492d7078a478c1fc886123c112261d583bb0772477c2fa885d0fe23ac484943ab804e09b41d543d9824a0d6c158921525a10eae2fa8095007a009c21183ab076e0eec24485830b1216d42d891f523aa47ac8f8937505e645c42d483d88913245c24485fd0bea025401e842300e60f1492f885310ba215c91587dd118e10ac05980b724d21e5c0e99550922f17d404a803d0b520f1442e87dd016603dc21180210032023420d91f0921f3a2c43cd22b10a6538a2fac02704d617d2406c17106cd17d601385950032085480c880d0d8a108c2ca859d0be9203680c84230b2a167440688790dde17d620d85f490f30ed4801901b0776009c2ca8019042a405443c82cd2bfe3efa43cc6830d16406c1798fec905f16e4a71480d87f2108c01085950b3a0064a66808c8b530fe42ca859d242e47c22d1c2df1be9141e2dc8a44804f009c244c3f90846044c211802100320232111d3f727c504fe926851c804f088c013842d094e) (ReplayFast.packedGroup 6 0x20743ed8191131618347ed419183f207ec7e38189204d02c60ff81fd06ce05c44a78385019225c44c482190322251c19a80b103fe07f41b4836702e20e144a3879b091a0dbc4aa894f131206f40d981650eea1c7c3bf89650a1a128428883a3109220dca1984f112a114460ec810f1221123606488a1114a20944278ebb26460e8c4a6895703b2123448840b1870a07fc0fe836702e225c44a78989032203241b78219036605941b487750e3e0d640fc8273088607fc0fc81fb03fa02c44c88fc68163251c1bf80c912aa07fc0fd81fd0cca263401d898f220a444404992e10b06193441680b10a22241c41488a4931f00ec0fd81fd25a202544b2910708be440c7428e5092cb25944aa498d83f207ec0fe90ad25a242ca332c95503f207ec40e87db0cca117c4c589652169199640e87db0cca262e01d898e8ccb07e40fd81fd215a42c401e947e832303241c281ff03fa0d9c0b88971129e262410c83690e3e0dbc1ac81f903f60e04504852d0322262c139898d089a199485690b31f8e4b4440e845f0fb642c401e898e8ccb07fc0fd81fd0cca26467ed8fd91fba181404b860d8c1a3eba332c381019200ec31b898f142a1f6c324879710122364332498f819209d40fd81fd0c6e0a7c07b949701660254882498d83fa0e041b78a090a5a03240ff836702e225c44a78989043207ec7ef498b84de14260ff81f903f607f485c9119221644c4227912b0c0a025c306904683230dbc1c28381141214b41c181fd03f2186c3a182730fea064406785088feb07e40fd81fd215a441c88684c51bea440a0c8c1f903fa186c13981fb0322116c85a41918bfe07e40fe861b04e602ac1ac81ff03f616cc0c89115223613148878e51100248a4968844f222106461b78385141207fc0fe836702ca0da438f83591316143445287f5032200fc675498b8d1652dc4164989939a0e044a1497192da0e0449d49698d3e0bfa4b2c5270a5215fc4ab438585320e124a7c1ff03f607f41b483670efe54d248cc1b52525165e30d8c64870b0a6c13489650abe08242cb8985070a25a22cbc5970b4e1b3c0ff81f91ed2061648c80c9137606140ac455f83fe07ec9b9438583fe07f41bc838312d6203449d41859042267a064c385129e03240c289ed12e2283c1ba837314b2157c4ab438581920a4c1c24987ac8e46624bcc7a32ce222dc46b936892cb07fc0fc85a4870b25c41c2492b8ab217aa1c2c92b070a03240c2829513e2260c1b9895a926b0d1c0ff81fb262d24ae1c280c9052a28521c2c0c9030a0e144c1895c870b032449a894f0cc6127c4b289790192061449a898313ea24ac31f80ab0709260e0fc81fd01ae09cc4c0c459033525e60c2896b06ea0dcc4c2855f1275259633180c9126a27fc4c08965081210444bc496583b61e8caa8807312c9260650a86470f4603840ed856103f608242078973244a19ac45980ab0a4e23444e6839112fa28140a087cd02ca060c9c6894692fb0524b324979819224d44ff80e1083a0f4494d49758d7a1c624b9c7a30c8e4d6c61a4971852203224b3c3c908c525961e4841c8abf07ec0fe855f2ba2035c903496181c259ca49bc95706e627b2495c1ff03f624dc1b9892b129924de0ff81fb13ce24ae61a87e310964c8c49b892a92bb248c48f8373122125660ee9366929f125c4a7495383b257d24a7c0c9091e005c00f808d03f607f457e894ba7620a3a4a4c341094d06160ff81fd06ce0da40df878103092506b098f4492570cd4495493d838a0a3a49ac0f30cbe0612498c6472be50326498893d0192263c49a899d125a0dcc4c64935819224d44c74931926224e606b8637070924c6064898f1262267449ac38106ea24f449a898c926f0cb498b493583fe07f4406493183f207f449880cf126718fc1394931853e0326064898d03fe07e44988933130e0a6c134834b0412262c15190c905ce4192499c351126307fc0fc893105ee261a498c0c9131a0ddc1bc893d29562672064c1ff03fa24c41b381b306d21dd4064493183fe07f4406893d130e4c641c1899c86df05f41b7492d83fe07f498c492b93960dcc4a149298cb20a3a48ec7a12ce5246e3bf8777298e0daa48bca95151a13e4548491380321af43bf966f121923ee0ee88618c8e129a42acd83170614b46bb482fa73e1fe673b93ac8fa301043e847e98dba17923e8cae907891dc6024808c8c6714bc90f45f592d6247c03c89e28b3b25144f6852b13d5165649f89b50a5626c22c4c37b1941154e0eb81d503a62b52292c72d274d0dbe0ff81fd0e720dba291c4b12d3514260ea81d31245136e33c8272894f1e943e844a58b6a0f1224cc36d0595122623d849e87771b8419443b983d20d2c1d443b78f3e15d21dac33726450cc619c95bc85e723ec23142af83b64d320f1c2b305ed00ae3279564803300ac00c40cd866255aa015c02b094d022e1a78f308057116c01581e32426022c27c82af12a6033452589490d964c3a066c37b07060e044f489af019a07a41a89293261e0574130877505e65572157c1e3011613e437792130aba0aba045d21303c615c401583b5076e28bc4c1930f05e60bd40af808b126e0eec1dc89610847077c0c983d9837a05721ddc1db00e60334211829b07b229742fc89da87730edc1da930f0d960e0453143b7894a0ed64a4802a843f)) (q (ReplayFast.packedGroup 6 0x12c42774963a5a223724afc1eb02b525761fd900e92b71e3c0ad406d80da508a4abc5ed0bd216aa4aac7a3270925469be92c4929f077c0b08192929b4bdc2ec81ba928f03c401649458ab21d7a063c93304b638342d540bb83be06f40c980bb018e1e3a4a1c545272124fe0b481d70f1924ee0ed934e8dc713b4a0086e3058d24e614a94908b3f167c2ec85d700e200b2189cb2d16a62dbc1898b70926f1e1c3bc8714926b14e42bf81b52829093e2ec824e8bb7176cb2f40198032486a499c0192b7d248e00c96da8877006421d473180321cc248fc0192d8905ee00c817a852f006414b4915803259ba488c0192d05228e00c93be91430064aec46578032195a2b5c0190ad520f600c944a8107006404140878032021a072c01901c920b600c942e904b0064a0d47f580324b8a061c019018502f600c80bc8ca30064328425d803209723ecc0192529052e00c814a8f1f006490647838032483a016c019005916ae00c85aa8d33156c9fd45138d32144c25e4749803248e430a96da8cd348dc3a087d90fba233c46686af0b164922332c2d9223d183603c88a28c0b044c0ad45f58a5e2cc22ced0bf1ee9009e0e080268583164c1604597868223ea198c6d70661088e1ce8222829f1ed40a744ad8f1e12b21cfc79d073d05462cd81508b2b1cb4a85455f81c24d820c8c5a70321144602187488a131e9cae2448d8b724f1a1dac7a72c9903ae00c8275019203aa1c2d5b909a10b062cd9574805713dc01541f58aca20f20f6c1f5267d064637282c0830b0dc4ae740cf8a524e62058c1d90fbe1f8c94f884b120e1d9c1d140179306005a00fc6df0935005e0648275002e033c00f829e802f02c40f68016819f125400b401f81622d3400bc1ff03fa02c498c80cf030a007c067801703fe07f4058931913e2256c1bb8508803f033c14c81fd019207e4324848d04e602ac00f92850ef6244200fc0cf053207f400f81ff01624c6406485272b861d7c396859d0d961af42ca8377122224ec410895e819f06444a381ff03fa02c498c89df06ee269c5078017142a03240fc863f04e602ac067895d0b2e4a120c8c1fd016207e449981ff03fa02c498c8937002e007c06480ab03220dcc1be89f113421924067895d04de0e1494283b50a4e155c4f9430f866a487a0c8c10f03fe07f40589319128a0dc449f80c9002e256c32489370156007c4ae826f070a4a141da85270aae257a00bc01f002e07fc0fe80b1263203240fc829b0c6a0a74139895d0156064449b8511128a24ec1ad8219066a22ec4248847106e4a7c187876d120d1446064837312d622ec42687e5138106460fc81fd016218d4139829b0cc6007c00b81ff26321cf406481fb141e251c4ef896d06b60ddc10c9119215e189446288cd2456202c728910f0896118488891150a5639d200fc1ff03fa02c498c8511003e0a6c4e6894713be0ddc49a89a6803f06440ff81fd01624c642af89cb268e007a2cbc5270bd514460fe80b103fe4c64288894512860dc449a893e8a2307f405881ff26320dcc1be89cb126a2682284d3471375123631f80b089171b8424d42a38ab24fa2010c1470655005e010829b004202c40648017127625ec4bf82990c921e8c48a88fd104e4a7c45c88d1268a38f4334852712ee186c39692bc802f00840ff81fd01624c6400b818593da255c1bb93471369005e01081ff03fa02c498c80c9053206144f8891f0c921e8c47e929f11a2533c00b4185816203240ff81fb03fa09a49a3855f030a007c10c82a32201007e4a18377133d005e010829903f207f413980b1004a07ec2cf845b088a115cae1875f0e5a442400b801f252242fa00fc0b10e7a07fc0fc81fd1eee3d7c7b78f732a420b4c716401788b6570c3c18395019209d400f8017011a11f40f4892f02aa48d2010c021141e064405880c903f207f414e8635124609cc05593c3090227fa010c02103fe07f40589319019207e41b9895703220a7431a895d04e602ac9e18481129906460c880b0804307fc0fe80b1263227b40ff81fd01624c6424589df019209d414f81ff03fa02c498c896b0192247c06f894503ae07e431a82730156123413d82191396008442687e501f608e411d837d21760d1c4d0402183fe07ec9918601065a00844f9448d8192247c06f88270fca03ec24885f4891702c414e81918c7e06421c2c84b11ae21343f280c903f207f4af98597138102c624580cf01620e14aad89f4891702c40648275070a0a7c49c838513e9117e0b9854527190dbe065955a8323032413a81f903fa52f413940b1870a03240ff81fd06de0da41b3894f0e3e05940b880b1143626144ee8a5312c60cd40ea82190322117c246850e88bf032445088a5104a213c75d93232bea28ec52c848b14bd064606480b1130a253c4ee8219070a286c0ff81fd06ce05c44b1836f14a60d640fc81fb083e0644139837d138a1234284845f216a263491488c5279a335c858445f8a1207fc1ac81f908be25a43fa42718c0a09c2246c0c904ea14ac52c8497092a0a7a22fd2d10b6648a4b5a4191816226144a789dd03fe07f41b3817112c609bc20f80c904320e1450d81f903f60df40c890ad1fb2063c4c591070fb6117c4048e5122050646058838503fe07f41b3817112c60d644c2894f13ba09bc20f80c9043207ec9688605012e) (q (ReplayFast.packedGroup 6 0x40d426850f59682324c1c08cae8adb15b43c840e99c26079c03580e9046143b63d5875ca1bb55241738f30896f12dc2d550c783aa0e8a05dc33b06820562043c0bb0216021c65640bb81764b12813c72f204d42fe3968790a17b1b5435f8ebaa1771e043ae50b99f4244b411c90f28c4716c4b208622a167494c85950b5842e08bc4a6cdad129942ce9db8650a163534ca83943d07dd215642a8a33171214ac6be414b837a02a40a550af86c604ac16550ad86da05d452e83689efb0e640a5802d039e04ac19540e381c6521267dc2b31ef928de51b84fd09ee33ec19a8d4c89eb13d4b4585aaa127010c7e5508380823eb2840c6e70bc90fae37383ea97a72f4c19b8bea865f0e5c0e741bb865e06ea3abc6bd0ead41f65928b13066e2c5a838c129099941863c7815ca0bf2fa4af88bfe93db1ec4389878b0f621c4cb3a89eca0b71bac0a9832905de37fa4f6c77f13d931e66ff968d280106ee0dd8159068231e2821cbdb17ee0cdc61150358a261332818c5d50dd9409e3d58758a03727bc34b82fea02b1b949dc500f838a06dc0ae50018c3216aa7ffc7370e66255a7f6c3c909993f7e1a1928e8e031e743804fdd8f3e1e546de4fdb8b6a16e4af590fe9fb305a46874f6f8f0e1de438b49db872e1e444ed8f6e9fa31e2c0e384f29f7f1dfc7df4fcf92221c4a7e3c52f2b8d3efe30c86e49f7b1ce4a844fb98bca16aa31cc6390c5a1b927d7c9ef28253e7e4f792ca9f3b01b41fa4f9580d608b27c5c6e50f213d1680395ef1e893df61a393b89eef075c0e98a909ee71e444a686e5046505360ce814c8c1318247b7c7330b5515b62b686e70b553dae7b590f285b3418416c954b21ed25764ae90069ed7437c1fd90e487d70fac2f24f5fa85647c27aac55908c53cc68438f5907fa4232372c6e90dca16aa76cc2750192197432c892327c1184e30987909d6315b48214e858e0e1c343c84a41948204ea73dd143228e0ff47ba4e7992221c5273bc5e12a85395e10b8dad0d2e0c8430385aa9c5b1ea43ac4e098efe1dd438a4e0397ea13e45f64ceb857200b2674c1df244d335e35d830099ab1d3c4f74cc393de16aa660c15702aa026265ec15702aa073a652c297039d31960df81c50261317621c80a8984f5a4c24f4bb78f1e49825a6c4c309dd1d863b08ce8968f096c30c4b3d8e62147251fca3f29192cb601c8afd8fde1f6c9a94ae99d0a081a1ddc3bb065217542f74a8d8b6616dc855468b8d160562531c92313ad29862fe951a896f12dc21e4a5f86be09ca52ec697058d296e66783811935146e28d8a588ce319c4ab34a598c2610f252bc519004d29563a3862494a70a6c1ab4a5181ae25da527d63f074502c6058855e949b063c11044198832114c089867d148a127a525c095031600e405b923f000929261b2825e948f1cb40bf4a45892a5a4c2fb4a43a50628fe9c394ca8d171a2c51ec4fd09f632f251dc17b086e02a251cc3550f6a1c5a16cd06105da0b648b94a37ac6258ba51ac43f114128ce2978529170128c60bc8a2f82ea00b2516c4f7192d19562df84190caa012421f848308f603c404640b1866a08640584a278732051c0e74a238f3e076c03c92c681d3079c07481ce92330acc48c4a21896255ca50fc4b10a82510a50ec6750b76595a50dc539282a1ddc2bf4a19aa2a0d04a8b4a1783d659b250ac5b92a59284e3fa8a0f81d60a3a035c06b00ce073a505c2930459282605181ce940f0384323819883770cbc5db8159066e2eea036c1bb00d9176e0dd85da931706ec4c5474983761d22502c1bb2d11280e0dd92348c0f06ec30349ff837650724fdc1bb167913d60dd84f493eb06ec99449f38376597204cc1bb013127c60dd968693df06ec9d049ed837659824f5c1bb26dd27a60dd968e93cf06ec900434383760d0a38ec1bb0e391a5e0dd8696825306ec09449e5837633524f1c1bb2639242e0dd890a93c306ec93949df83764a9a4eec1bb2471276e0dd927a8f2306ec3c841cf8376073a4ecc1bb2d0e53e24ebc9110e2d1e262cd86950ad34eac19541bb8f1206ec33e856893ab19f4b3c49d38cfa507a4e8d26b0076522a4e6c59b0b2617ca345cca909f23292158c68b0561272e14182729393164c2f842dd8b6a0b724e2c3412bc1270600696e4937f04640e149bba9961332401c0350472200a4dbd327046526d62e380470d8a085216ec2dd262112be9158889095d26164c2852f0a522d1a2b7c1190add0f6e02083da936719dc2fb49b18bb217ca4d7c70f16b926b62948b1e9357010470149a7851e0a7a0e1c041038604ea4d1c4d523390b6e2db82db2c11268627e84f91ae9267ea3b88cc933b1bbc5ae499b8d5e162c938499996562022457c2dd115d246e53f8a770a5229e2305c91b171115be613924e8ad315a42b7841b0c15265e45c81b109ba15f24caced9078d264e60e86a7183526462ac86bd2625263e194832b068e0b224c6d3af1cd5246ead18b6c89cb1b642724919868a246cabd83270eea24622abc63f0aad262e05181572c711ad636186b50b55237e34285af0e8617fc35788df245220ac71446e3a9120b2a0a6c6e3029a13ba4c4c5bd0e1e3bb24c2cb490a5a330a4c1c7b7286d25fe36f871692f7035c656497783be0f649c649718f4619aa4b6c07302bd25ae06f893a92d31e8c324929892cb) (ReplayFast.packedGroup 6 0x55e4264835512221c3c3868923053e3b641cd94ab093e3a9420887e90512073c52b90f697cf30fc5f3821919b93ede7db911f24920f0442e87dd1faa40cc7d6846920715306266819d26f11e2e3bf87870f1615b2197c32f058d52f624f94b7888652aaa58cbd927c552ae9f18bd903913f560c4818d1fa94dfe9bf8eba95932b241b98a7ca94b0acc67d877f06d1291e117894d0e5e085c6d6822f045a3e544a6801b003a291a8edcbb916220dcc5dd507d9f52476c8e54b59a0fa2d4e5a98341066a2d62a51c38117d5528656d852f14dd527627e92f6a93713f4890542f8e4e24fa9e6c79f29ea28263cf86f893cb2794a1793cc929f28244a740718f1e01c2a49c6e527594eee9dd8bec94130344060878f25e5027e04f8a08a79b27949e651a3a34646a43a291a0a9170d84a11541b8dba506aa42c5ff24e95206add95d314dd43d69a990f4a8f32a1c5328381152d377e01e8dde829707140a549db8bca276a82bc2d705d6415a152c2eb05493ac6a498eb0a8ef14b46d849ad8a5e26b297dc55d09a133ae97d8ceb06d151b614a9506a8d71adc36385aa9dab0b2ca468ed4a8bb241c11d810097fb2ffc5f48b1917fa14ac90f544b8426172a93ac5b324ea083a882c68b220a4482a20c25b06d950be12d85aaa85701bc45154199a660d046c04c01a8322fa45de833d18010a963a182a4a5ef578497b54238c2a1cea9fad68d27e91a4688a82c689eb05242b684f50f0e1a44b2147b983d21ee4949541d82925004b4582328e9307f43a4541b8efe1b6c3284eb39d662a527cec5d71f39506605d8d37067e324a62ec02d18ba16aaa08d0d3223e460a267c5a1088210d426753fd868616aa9fbc5bf26294fd6a9183ef29a6177c19453e38cbe4f8a9dbd199276e43ca9f1c0f3051d4f369b685aa8ddb1e442ed86ec864b1b9419253cb8b6246929e3c03700823d3a308c6110c2a27729e1c1bf051d1ac688a82ca8d571ac42c286aaa52f4a5c94053bf8a5250ec49d88b1035222749ab53b7847a3e829d7c0ef08394e9e52184c6a74340fc11c8f4ea7332f64a899664a71b14b457d5385a73e13b69238bd909da13bc2f09512a6fb1b84a3353738bae17ca9b7c12b06d94dae88a82c8a6d306742654d2b86ee0e0c6955103a2064402667d5f50746567c6dd4c8b99160dd466753679ffe0da297bd2f71a2a0dec6b15353a6a634e41c18b6ca61f1c344f7930ea6c30a2c1955355a38637d487c51bda37a37d4879535386fe0df45c4534f9a7234cc2948d30a69b300c1c08b18a69734441bc8d5ca67f5144a978caea66b444c0bf5329a23e4b84a3c9007210e5b9404a91b498bf317cb394fb98fea0a3c12b86e51f7147c63c0828e93a340644e891f0a64b41c41c2531d8e2627c44ab531187025692987c73b1d09421612982c105953ede8429005031a3eda97bd5e116f142160c7818921094b8e3bc828ea5c348fc10752cb8e9e1d2c7c5527b89a249ec266492b8c7e24aa963c6c509a14af61738e509f7f1e1c7df52a98b1e4cd288ac12722290fae1f587d88ca7194c2f243a18f660e82953d18d23314a6e11487e8a52b145c23152918e9a1cb4947ca5908c54a269c39282a50f5684349832f8256049c19782c4a4f7145425e52738452006285fc04726664e042e387188c271ebc85f460f8c1e184a934c541282119b630a86111d0913d633684f4a31b461c1fd918c9cf318ec73c523f808648fa3adc7a90eb5426e0db847a9f170e647c55017a02e062484d521384ae484a929c6e9275549362cc85910be51d963b28384a49337d4841c03d210548fe01d803f1f6d48e63bf87750e2548de91b9490965b06245965237adaa2bda4e4c59b139148d61c08d08a43b07f4097948d04b200b2878d1bb223e43c290dc4592abd4856960894ca42708a42d546238bfa188a907c2e705a6419273ac8ef243a39d2906c3bd1ed529162478a44a4130ffca4e493f8a5624fa4c7c147131d237e16b88de89d7177c27547898d3a1e22903c5b32dc51b8e34986e2a4031514a084449807a1122160c5a10581444e39991129fbb1e747ee4a2183ae4a1a39ac7351441195632a84189e2f1a4c78b498985e22622857c69b215d47ae20996d0929b085c4a651e58bc21e428f1c56527e93a967529664a3bf00dc9b551c18f3e4b1a4acc64712b146e63ce9368953f1bac54f518f83be5962416d559105945be92c82292a9d45a617382e920f5456e0ef930d176d451ea4494ca8ca3005c3285131a91a13324c5c09f131544b61a393aca2434484894d12906fe0e045a45105a20a0df41c1958f1ac5296e52d8b48a25756645bc512999360e0c5ba5121974235741be8ccea2331e7c6b148a3aab2228a88ac12b039d444e15d8368a22328dc5fd412382464f9c934510f9632300c1c08be896a72de419c8b52a21b05249ff878b09e9442e886910a96cb2d948878c9b06ee3442887d2a906fa322a5b2cb7525522d92886d64f07020dcc5f3510b964e595458b510985720d9a3cac7950d4e1bea883cbc5183a0e0c5904c87ab6605622c4c589190d3b6e0c28edaa20b441427e958b16f144165bf84f9170d1e0e3c184f0a207182c1c0900186e6347a328c651200116562ca817ea2032fa4620821919bd193e051825e83eb34bc6208cdf1a5a1e6432781f4a1ef13240948efea06b)))) (q (q (ReplayFast.packedGroup 6 0x1d4c73c478b8f16554a35cc1fb0d71420632e929a9caf1e8c945428d80ce0a3232dc65b2101176e2b885da8c271cdca20451b872a184a052c0a50a35265e2b08996925b07fc72b40c7925a031a8f1c39123c545be8b79522a67b585cb0a4db98c8619142c64b9b9b722e7c5d38529173524f615b86e506521fd449e483d831e06347da42bb857620f275cc3c901052ba601d8ae89b733ae4297852b1b714cd6163936f05894ca606a8050864f052c193412b858e0b1409592e6a1b7436c8b4c2df05c60b8481e50dba2d2436c175902ca64f022498ec08500591e2e3bb878aa5df076c5544ceb99d60b2a974c1db2a811826304836ca46b0d0419c8ab8a3e34454161512b88aa020a874d5db2b962b2c1b98a7e844308840ac50c59ec2431416c503780c61dc2800cb21164a13e458e49c197b207244e04fd3a06e43a45258fd2851b0a341164ac995922b623b2d5e70ec923ee47d83569ce3005471ace350b3639c2246d001091a437a858c39705853f26032841129913eb61fd8ee89bff37fc8584f498fe2001248fc91f27fd3b6e161869b06d934ae27c8cbe93e71d2c3a789f280e301c40164b699a562e9c1bc8b689d7351dc6df4e7583ae15f2658cc23183614bc5924a4d87d615b20e1c1890385092e1ad824a937f00dc0208f4881830304068802c9267030406889be8d731d2c3a786b9126526fe0ef895a931332246498373168108d69cf92470469251e1b88b1491f71b940104691833a1332305c66729e61c02043d2d32825020e1328083010e09b41378443002e01440f592488b4b0c5c18c8363004e073a2c4c60b1cea48d41ac837b0c1513a669a8d8707570e045c24221ab1644aa0c2cfa9047244d208acd8907062e1a084c35703d64cf2077c5890442088c76d408789d209a427489bf09d20d4c27480ef07f2262422c826f04da0994041863f0526042400b8115010e061434a92d506cd06162d2910a822b0d3c274410987f204242dd89b08213541c10b8dad0212045407b8017065a3d1473d95491be2251c2cd86dd0886120ca4b87d50fba1f6c914885d1012285446c907d0d8a4b741a78691010e4ffc89084f7030a32c465f88fb192d06160c282d307564562077c4e904d203ba4e0d507045a58a4033847a937f1c3c4e040ef81de13a422c8989022a0d4c31f933f27f643d24c4c443002e099424f829f1a4a4f8c0e48229273e551400c4947869e08ba077c49301dd16261118589044103be274826901dd1a560ce84c881df03bc274808304ca116414f86950e1e557a34aced9129503be2748695092603ba34ac291069a1a3611692ef264d03be10b8dad09d2020c00b829f051618f4318845908fa2444077841d0e1e1c4498e84c681df2f6475c80ee89d313a408a826f0886020c00b826504da014492444e98d1a0d4434a84e91f591a561a3868d88b218f431f957889d3124c27445a5ac5a29344a044e98c7e020c132826d04de13a42dd92e92aae116422184d1266e262402880170b4a22847e4815a81c7086407145db9fba1e643d18dc081db03b44a344e988b213a43c089bf074e0e5431f84d106a23eba274c9bf0106107422c8395074e0a448f88787002e176c26384e90d2a0d2c37645db872a176c8f8868d003147c630396190f2126fe22c863f0f7a0fe4132826d04de13448f89413059a0bc44df51f1853e0e6c34686bb0d2647c44f752cb86e22d7a8a3d147250549fe3bc85e4a49322840ad5215831240ea8f8c29f051600860108356a1030fb48404933929a24ca871cc7b10422ef2857c78b09e141c62dd9372a0670b9c174908aa053348c6ad8373173d0d8e0e7836326d540760c4901ca00312342db91ca87d71e041f54fd5a42a08c27e4c1b7134d3ede9f1829e9d4b283c14f4e75a00234e2692d4ab053d322e645934b06fe0dc4692417982f257d266ed32724fd20c60a484f10eee20c2645cc8b1935295e22184889427005c88983670fea4f0a10ed49f043920f615c8a1290631dfc3c3856c8f130b1c0a1815a843b08bc7ca90af1299020e041854d0106153c0ab81550f12170c1969693043a0b341a382f10d76123c92a8113053e09d4132857f0eea0da4a0f877d0ef21ddc3c9826f00e6005c136861b08fe110c00c883124ce2f6414490f70a0a20f47b58df5236a39d48a1483d83363edc5be8a7112c22db2418c19b0bca20c41e8910b033620f446a86671e3d20f64358811080637d4123478981061534268456981d647c20bcd3770ccd044622c9692820b40ec17590fc8107295c41e83470732005c1498111020a05541a7856b0106170c0bc87551e223bb495486e50ad105e62e18399043a43dc8718ea52801020e513839920e21334041878902f22a7c93d483d94ae0d1c1cc80171382170c0aa834f06960a7c41e8f111dda1ef47d786e526c120f62e1862f107a4b2a52bc11319ba0fe452b83511f5b09947d64a578226295a7d6d4bd053d3a9635b874b0bb624ca714c29f2956127a66ec11314ae0b341a989c105e2507c132826d04de11644dfc443106320c47db89bf21bd270622c84d0937f49244e08fad137e3f22418d11f210e4ca48038b2d0b06161440e883122be38a48a14c3fa66a12f24e0c3c110ba1f7461f81891382070a61fd02929d240e252bc15702aa005c132863f0c7a18c422c844309a2) (ReplayFast.packedGroup 6 0x3ceaa13c041007a3f1240bc81712a5415e82b959520f54f0639593c0a82702f40434ab584c62ad24d3c263134d07863bb81e0922b005c48a4ea584c23a929fec7510e9a27bc9fe540d8f421bea9f7c5bf13614f768419264a78711fc57b4e8780763a1ca724da3a8fe4f9cb714cd5a872127a37bc6470c9231822d2d0d70dee43f2197c5a5065d19be2c9858f1b4518ae3d585bd0e9618ac3378cd527f94eee0899393808e2baa9bbc19d288650329b9c3530d8a2b0a93fc88112a5290634281191481167e27c88d281cb039414e81130b3e16fc20a85f29c5b38b43d193dc9c5b30643ce8c1a922b245471642518bfe094285dd185223e4352622c03d188a4f52841d23f21052c763bc90ba926b24d45908c1d181612c493f4935926a14bc2958c110962305a49acb1d164e12c44d645398a7212c449a857f0efe54da4f8c9f10ada12f29b7c41b2cf1023600a801d01194d8602f80f4a6970fb42794f9788023e5a977c3ed0f153e5e1fd8f96a5970c74117512b8cf2020a872c63722552f3e9dd8bce9ecf43947b34dd38e821aac6e99232a5430f2c028528b831211226ffd5071bfd04f69de813d11b9405ea149016a4b71db4a865253970e34dc1c08d88a4930c5419750e587fe439290ec69729161e428a7c7790f021d62897c14302b9444e191925327713f3e2e58fce998716cc9c995468cdb1714386866d1985262687a92f11311440e0ea8860a1f310047b3498993123b26764837d259529267ab87008eab08f47c747538eaa1d4a013c0a3004e18545244fe587e20fbc008965a9fb71d7430a872f0c9d182604a9694885717fc70941639fb6058a007c00f10f610aa2cac0170c11032e7338594817b044c05e80cb27de02f27e9c34b275a1ddc9494edb84f2472c2d791c89d9356c45b6435f86be47c2226d2310899384e2d7862724b6493a05ec10f0179372635e89449a5734ac0ac4da98a8210dc23140bd822602f40af4a2d846e448a505cdad072e440a05ec113017926469078ec88937244c71644979322126a0f3d39f051e4f8cacb40bd89260a647098497017a0a7407b808304c2079c17a82ef2cf236a46e441e7892e079c0ad92d5028e098414e80bd0106050ca248a0b06ae0d9c51680ee9c27079c0ad94490906534a6d4d21b18ee00f496b92a11b5137267a290071f82408c16e8fee9b53525c05a818920a536867f2902311be3fba63bd14f2042429c8fe917b007258f2516c6bd206a38b2505c15b028e0b043c4449783ce056c0a392d528be02f4028829d0926125c516835306a259e400b895b14160a4c49582591f2a442c2c495a725ee28d627e90b8945b079c05e8051053a020c14c801712b6282c12c80a71eaa03ba505c95b02b605140a193b12892492451d84411dfd279e3a191d8838307040df91151e2d27468cf907703163fea1b7c36f233d02f608980bd01964fbc05e466993be17da2d3ca2d1925113688985aa817f251407740bd8226079c0ad8143002e051405e82990b4e02fc22a8945089a03bc00b815b04b20f3c3c745a78226079c0ad8143002e051405e85a704c21132302c5af0cd1169e22a80bf05fe4ec40f3815b0286005c0a280bd25aa289c13983cf08a64874265456ba43e34e2290cedb0f1111361e78a3481d316fc074436fa1f208dc89740bf817e044c0af40e9a6e6195205fc36f0226079c05f86b30d8a0d3c3c483550c0a0f3c00b895b1b9203ba05fc4970226181414e80e906a21ef41e4967905ea0d1c17884c5098617140f3945f28924b540ad8145017e2fec2268b952c5a384c4f3822d25820a0c1b3444d853a1ef400b851f0a4231dc3bf87811416113205fc29d079203a4b3c84c523de0f240748017017e0a74b3c82f5059a0f3c21f89d11fa503a630285c50d9e12cc1e484c5092e367c14e85c5255217bc36785a71e223bb4196869f077a079c14c835711f60e640a380e902b606fc039856b1b421a2cad78b9590aa2e6ca1384fb1b522e546ce4da19b4a21546d08b9a817f079c02680bf12b536962fb91ee8c0b1af40f386cb05320d5c0a386049af735fc6d284fb1b7527460f380f712b6115404780bf13a12e4e6bd8b929b4353fc37f4d7b89fa13e49454b939af62e4c2958b969af735ec27b8da0a53756745bc528b96fe14ac6b7527f8a5a14bc6094fc79f8e5642939c4350b553cee01e8f3aa437472c8af914311be472225ac023096a1e0a0a6d401029942c63918d5094bb42c452e51e58ab2134275ccb7916ea13e45b845e98bd205626c6c5610aca159c6c64ceb810a256a155c305055528be3bb927e927b4bbc64d40fb83b250fc07d48a186ce37245174731845e58a496091e486bb059c1ae45e9956213e4556444d8f22179439842b7925a4052043c0870c6e3ae2043c26d04ca005c04386370602057c17b8cd70112021415b829f03d24a4c0ae94590eea050c67542b780324c7c1e482b708b2132409786e309790ade31e8631127a0adc939408784de099400b863f0c7a021c2f481e90792057cabc815d0112113445045e9810e18f431880170f6a244438d85e914c5021e132928b243618fc043842d01dd4a2e318863f04de099400b928b08b20f2435989230992255c96d931f0846110c521836901dd31961478c65141d4a2e38c8e798836057a5dccbb917960dd45dd47538c5e)) (q (ReplayFast.packedGroup 6 0x53e0a782950495053e2ec822f062a02cc0a790ab0cee0994118835b20a9053e2ec822f062a02cc9d4801b0cfa08c4149814f06b6164412f905484973934145828320aa08c41ac867b06b602ca118c231215602f432a42318bb2079c7ae861b0496541c117823121220c540a782930b7e422c1fe834d0bee4fcc9bc8c88869b40f40f38f5d25f6271a149c5d9045e17c42f9834d0925053e11885d9045e0c549d4801d2a0e18a4149878111f217c42f9814f0927124c14f48f98b2616fc47c96652daa371247cd08b0c3640f454681e71eba00d48ab42938c3608c481e8a8d03ce3d7401a85d9045e0c549d4801d2a0e18a472688f90b7e422c14991578bee4b2c42e880b138f4de472842938b7e39344ef96652069092e30d81e71eba393413a82830516092c82a85ff05263f14135903d006a2a3412692291002083c16688f90cde4de247cc5d903f617c42f98fff13bd0a4e05581e71eba51ec40e867d10b642848ef908b0b62100447c424b8506415414582751c9a19ec05989c7050641547e2809304ea092c40e885b1f8a0a0c2ec8293052a455c85582730b8217cc20784152142424470b908a938f079c7ae826b207a00d44e3826f21562a342ff820f255a093233dc315284a53ac00e89fb0e2219ec98a52fb951a42a401a880910b61054965c3f9078a422a961c23d292948ce0319256a41320fc7ae4fc98092495a41fc1e7215119a6a13945e8cab19dc2dd808713611466089865483cf044c0f386552115079e33e941f08362734089808d077a079c4be838483cf044c20d93bb143a2bac81e90ab008a079c7e242d1888207220f3c11304021044b5b8fc9211642a492091eb2dce175c2328477212e3a2c43d81e71016055c86d8e5083cf2d74b4d867d1c9a331c9cc922720920b440f3907a85a3044c5ae8cc70cfa2734926808d192219a4873829f29561464129873b25f605fa0f3d03d046e551c403883f065a085c089841b011a2734a0f86ef11660b440598301058d01a69cf93e300d2079a8e5c52f271945fe2ff874724bd196632c93c0864b4c5413b8324a2fb0d0419a8d06a2f30dcc5ac51738f621c5a8b6cfbf2771459e1fc944ea2c702f414f5139a9723cb27f1c26104d63f8a7eed5b505363f724f9d6d508be03ba228c03d08a104ee020813b25864992315c5c30c5627ca499c0171265446e05e96cc832f077c98680d702db077c00b8cad28424c9c96a409b83be005c0cb819b25aa026c0b680452639432e00b81df02ba057c044930d0f1d1a660ef86988e93077c00b932f261a03443c74697815603f2308c67d0c221d2423a82870cc10cbe34b832e9fe7138486d4f8394624b9a757cfc72c952b76119859b0d61266670686e491ef1dfc3bb894d2595121e3d08341090d20663cf84fd00f223da402c5b300760b7c40c8805041d245e5728add09f22b823e9d3ff122d052e0a58fbf065108c62ec82310022170499993f3262914460c680048817175c20585f2840f044c2098aea81d308dc75740b3a396432c059911b040e45f411c8f83083619f4074916326f237d2103d1cb2196081c404885b0a2228548b145118a22115c7f94511933245fc8e590cb0b66081c40288c7100248ac21f845322da45e404a92331d0e14b4b4a4207a396432c2888ff300764de41034511a396432c22b851122c503960318de88167472c86587d322fa176414a829322ae45fc2d991671f0600d489c80b327de458ca37917281670fe48b38f8301663fcc072845722c544e68be85d90fa60a54149915722fe459c7c191cb219600d42d9885d101644e28b3c7d322fa0a549af841b260a17da8abc0872c0502ce059917c8fa71f4c8be5139a6f2083a834c4170ee11f4e2ec822f260a19f49fb85f722c60fe4072d1cb21964de488f40b3a396432c01a947722fe02cca8380e522ce455c11e954710121f4c90491728167472c865947722fe00d414190692272207491480930fb6216c40080b32a8e19f403c943122c6477e20a93ee81cb0394a3a85d9069608ba072c6292396432ca3b917f0b6607ec14993a92a0e459c8b983ff01ca0254049916d2272120c91b40e5803a006c00880f723be03948b1506984ea0a0c83454778bb2472c86586770b7617cca3b823d22ae1054041547787f2472c865944f082a458a8e5d1cb04d63fcaa2fc3c52853206442b51cba39650a47c1937522f951060239256a853098489c803104da45fca2091630b62206442b83c522fa170433e9428a883472c966543f8bae485a0c8c1f90426084412a8191242550a61fc83fd0be6175c8b351cb9e760bea834d4e122713cee1368f3b1f06472c83492cd22c610048b9506984d641a48bf8ff3031250a48b185b1188a024ca1f5429a59a472e79d8f8304d6472ca149162a87f098489c5429a0d23fcc0c48033059a00143f5843f08a61f5c8b6846922f1498e03c8b26a39741a41358ff3031245fc1668f3b1f0616c48b98fa9880226aa79dd17f22fa044c13593751fe609848348039031244e4a3f87dd119a3cec2d891630cab5adc32a4f3ba4c6198c9b7499984da432c834826f1fe64de40c4899908aa458a4ccc9992579206604988190fae231ca3d80b706f65b8a421cfa9239610048f9481b90360e0c1c08bba90372c441bf8b16871351f41ad881b10860e2247cc3c511f2) (q (ReplayFast.packedGroup 6 0x48442bc1891fe11816166807d249e11b642b88c710b2233c23643e384da0bd422683891db605ac03e82ef059a149c1f1826b0e42066c30292651e922172302c7210a4e1d7c76d82cd15ee18148b087451481181639082cd0e8229045c48feb1ef6498c3024af78166402c8e6899ba96609848a248af915e29040198f9111be09847b843e3831a01f21c4c44d00fa115c229864b08a60e2417a826d089a05ac03e82ef059a266c1f14a0b84c245324cdd1f90e8647da1f1cfa523f245d48fb80330b5e29021c4c4572ab60bd41368945087e11340b5807d05de0b341f18b89164e098463b8da113363cec1c491509337368430285af007201e46d18f7487c709b403e82ef05ea0b343a287471e7609841f148e586b64542470d10118824dfc69648a5a8361c4a3e2c68526811c8601c84688de32e441ba8b608c4f16bc6e9453788c6120457b44698066010479f444d8cfa0d4c0b58351017a170498a961d2762072e6e1829e82d70d4431385410a6e0bd4266842d04da25140ab815506a602f41098347008e0bbc0fc826102d6495c5758c91011a5a44234844d13c602440e58fd114160e1475f8fac889b05fc61f968b089911a60468c910736284c0bf89ea82d7098429b82f5099a128431385410a9a10b413689450a4e0d4c05e804700e60bbc10081f9065a124404288a108d2154c37887210dea22d44588811113a1f14af2816b1a2d1f161238bee8e4335745f88d512bca091c40a88a48deb176c2bd46f188d2154c6678849109a204445c88450de20e04694816b1b6d1bc63788247151e579454b46f1a68a091c1c08c1c88d31bd42348a6516462c9c58f8b2103b24efa234c6f508d22e945b344698dea1e9437884688deb2dd45378b7716e62dec72693be8de3212440882468d5b0754419462785ea134429bc26b08a60bd413683c9128a02f4216851906a60d1c03e82cd0c4e1aac8fc9023059a01f400287eb11521f5c17a826d128a10b41a98347007202d4a7485370e8e09848a94537964e2e9c5ad8b89066214da355c18d0312407a313c6270c97063480e4627800a1fac3f788a9118e239423686270e8a47da313ca7f164e2e9c5ad8b89066214dc8fb446d8e8616bc4cd44698746076487444258f8a162c70943e3a2a640948f4835b165a207496841218b6a04643428e5480fb01f4234826d214d01f6136835300fa2d7207cc5c1287d01f6248835308d201f49b78f5a80fb11a42e09315208e17c42eb908f00ba0ebc2e683f905ea053c17790670d0a07dc7258e49213e0b3420a90890b6a537401b86ad10a6216437886f510be163446783e107c61abc32584dd0e4201f446180e1110a11b413584251f861efc07c8121261111a617a814f059a1d0c31384690d561f162d786af26564b5a355c26b05ea053c1778fb311be3ec2234c6ab08d20bd40a7826111be4132234c43f08d11aae23482ef087e4162313c26b05ea053c3a185af05de0b342c586851f66189c46588c910b6233c35592d70dde4164832841516b911a613582f5029e1d0c2d782ef08d21f142c586850c4e3ecc82c88cb007a216c1e347c584d611a417a814f0e8616bc16686af11ca238442d88c70c4e17f47dd92d720fd11a617a814f0e8616bc16684690d0a3d342fe87c50c4d3d3617a814f08d2237c130904e88d30984177826b1f66417417a814f0b5e1d0c2fe862711961f6c83d85191e9a00c4234845320c541ee832909520a641a61ad8270881b0194206925686370c6c7ca449b8d7a126a82ac8d120934a7c41a926c85031924140503d8b3655341194ff9809248ca486d3131219181e2d587d90c0e1d727e9c14d1485387e17792829477202401f82ed1c3d00960128a3a9f07005c7c144938b66124a3d6c1e91fa512d600a84b486c71e141b1453d8f5a14f27e2c11320d1195620886548207019c08146e78dce4d2a7dcc3bd210505d60ba9108838306cc0e04f5d88264eea726c1dd017a4ba261fc12d187d371616694c0999f4c8c6674cc3802e3ee2267c43f099d0aee0ff82ba864f556419349e5802e2792644c397215931163a592909477006c51d43638d360d8a574c01726cd15260fe92128a171c8c294850a893b127404340d382e6151400b854908621e140bb80d303be005c06181ce81a706dc06980ec8a7b1cb429e4a8d807649d21eac3d50df5298640d8bf717960df4593483d907a3fe40c49074945b4fd4a0049c78d8217b438c48f991f21e7c3d08d3291f336043d38d36907f28b486f467ba8e22402334d2db1e0a18622abc039078a21743f881e7188908c601c96e50312079e0068134829f19a42ab908b046240f4a2790a903ce053c7ae4669a142155c8458401241108c62ab908b214220fc7ae8401046242ac2d8826120aa09ac3348fc4829f08e411e9049029e41ea33bc5c11361195623894ee846309b42ab82310caa020c83d465588ba3f142219097012a1164852883f1eba40f411e91690bb3063c5744557a152105485481e71eba16fc118845708aa114c7e290ab214a176481e804f0be617dc99985d70336155c84890a10e8e063c1ff8b888bb310fc84b8453214a115485584571f8a176454684928bb342a40f38f5d0b7e08c411c89b12091124e04a954714c217f4743852d19850d36022966a8527077cb36424b808a2baa118c67d2151) (ReplayFast.packedGroup 6 0x4fa42f2860695bb08a4a1e4a4d9556328c6498cf5195529065058ffa907f20fc8c34a3ba1f608dc8994a0b9fae08dc7f0431ba42a3f5a03dc07b06350bbe03d82ee8c0f01ec30340b780f602da502c07b19791ac603d86b0940701ec56e461180f618424fdc07b264918ae03d862a93eb01ec66049f180f64ff24f7c07b13e10cbe03d832e86bf01ec1af49eb80f64872336c07b0cd9279e03d91f08e6301ec398483180f620c24f1c07b1499277e03d8fde89eb01ec27a46ed80f61bb24eec07b261d276603d936a938301ec7ce499b80f64452307c07b0c1d265603d90f68adb01ec2b6498d80f6406a4c5c07b1f5d253603d8f9e921701ec74248c780f63e52457c07b19d101ae03d806a90af01ec4ec406d80f601b23e2c07b13151e4603d8a048f0b01ec501477d80f627ea3a7c07b13e9026603d80988e4301ec4f746ab80f627aa342c07b244d0d0e03d8342825301ec094462780f6278a302c07b1215169603d89de8adf01ec4ee455780f61e420e7c07b039d131e0438272895b01ec7b9446d88620722234d415096258ca226c0651bd1027e03d809f04bd04ae0959318888f279c83e442ba4b62aea212c2a10d3e0bfa20cc07b03be3292206c14724c1102e36f941487c7170c0fd86932bbe16ac3a5874f12990ec6218847a8737005c8ad439988a6132a1cbc2eb0e8610921cac18b0aad0c1603e866f04290bfe17f807d05f50c0e1e684c685eb01f49c042ad8cfa4fba153c0bd2d6d099e37786c5059a189c0a7420b90a64b5a0f9c5bf0815071e16f82cf05c240aa0dcc5a521e501eea39807b077a06e413392cc83730bd4735807b08ae06e417a8e1a837306e405e84db297d06e601d81b91bda0bd413280bd072906e60dc82f51e6506e618282ad03720bd40f982a71bca00d41818f2d0416201c46782f5038e3c8c3a082db1d5a523c26541c780f60bd425f81c71c8507ce17a807b1b5a07cc05e8e43081a52fc47f88e31dd218dc7848801075e174489c948f0b1a1a14756430585ea39aa181c45500f50ab617a8e8e854f0bd46d682391bc9071e51d8f08837301ec0e381b90092056a09bc419012310fc23d407b80f6099417a809122563af2048c2a705ea0cb44c694a7012239ac021820b100220ac15682f5054e39ac16f832d131a0244a478f09026e390a156c2df1d420cb46d68ead278a0c141ad858b05590a9e136807b80f60bd404882a71d8a09841358ea11c363cb47218ead007a589a153c07b05ea0244153803d060602f46f68395a97e198c7358f2d2272483c93a430385ea529c153839b072e02ac1399491131a39ac77d8e4303123a1a03dc30300f60a9c3be87850eb236b41cb8399073609ac1308dfd1c4238946fd874306b62f9a181c09107360e5c181949104c200f417a8f2d072a02f4a5f94650cc60b346fa8e5e872b0bd486d94b91cd63ccc1c4c74327290c0e17a80911e5a3a8479987430856390a17ac395073619f48b142ef86861c6a13cc7a5218d07e60a6914683ef1ebc1d28283148d05ae03e92cc82770f2424f413580fa3a9c00a84e082434d4409a40b78b8201f40fc870f266e12b413b93fc80fb0b3403e844d016e0fe409d826704da0bd413c812108da4cea090c0b707f2113413682f504ce09e403e933b10b2233c42e87f110a620ac09d816b05de0b340908f8103ee063442b845b22ed07de1fc933b10b2233c42e87f110a620ac09081f684cf02dc1e4826705ea4b22133c26b04ce01f4226864b027609b41778189200e3fbc181902084cf02dc1e48266860716bc3a18447202241a4910426780fa05ac390826d05ea113476d813b05de0b341818feb04ce4022181c44d04da472403e813b038609b417a844d1db605ac390874305de0b341818441115e4562181ca0b22b9070e2fe809524e24f9cb72413b84da01f417782f501660c0c019838904d604ec8e6900b0312266a09dc26d05ea11341c48edb00fa0bbc0598119059a070c0c6813a838709ac03e830300660bbc17a80b304da070c80f91fb0d56231a0e1c2cd05ea01f4136844d05de02cc08c83891db609ac05b83f92676214c91484410386409480980970c09070e1fc81c287130f2405b430385ea05ac1368fab05de02cc03e826b1e8e00e40c494b304c23de2133c743148107de7d49170812f0d6c04b8250816f05ac03e838907c615bc0fb80b703120e241f1856f04da0bd42268edb05de0c0c8e3915d238a40143a1826686070e242b7844d08b6401a0fbc039006611a422d8f8c816f0bd4177807d04da05ac1c483e30ade265416680b7238a3e448b0845b088207dc08c9009236e0ec404a8ed10f8a016402d8303224a46bc4e0968c816f0bd4177807d04da05ac226838907c615bc4ca8edb016e45743a18a0b04cf11148d9906904ce4502505d005296609848a040b78882116c17a82ef00fa09b40b5838907c615bc4ca8a0b1fd6456404a85fd29ee02da505c2f505de01f4136816b089a0e241f1856f132a0b3476d8743115d265605991c7239a3e4c22d80331336402a463d4b3141515be17a807d04da11342b788c723fa01f417782f50166046402082cd1329231e1358189204518161308fe68adf0f8c03e82cd0c0a116c2b7844d05de45d2302c07d249e21743f882cd000a01f49278859119e21743f88853105609b417782cd0c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a63ba8468890b121422c8edc890b020c2208ec71c66159c745887b0fba0254b7244098ace158c2b0845f1b250fb61f68409090a38cc24785670ac6158423e8d931d9e12c4b578eca890b10242478a1c83cb11fc6b241958a7e05cc0f2819488130fb4719808308121214769818b0a6912162a685630ac215046bb44098ac6158420485510a8a35da204c5670ac610240f2819502e610ee23f8d668813158c2b095d71aed0fb602985670ac615942b085c50cea22a4293843f090a10246bb8d691ae22894a6a81730876195c0ca83ed21351026293920b00a610245a68a1d88fa3632242c6752416159c2b1856503ca06540b98a1d081212149b894451b15287602985630aca35bc2618edf24ed22a602984c50cea06040418e41007210fc77c96a5111748ec7274675810610fc2298675111514d62b385610a6a123c23e8b8c9117114c21f84551c82392c71c96a510ee22ac105467580a6130c1e4853503163c1c77c9223095514d62b3856116fa11fc5c1420b8ac615840c787470a69020e0418df2814f0fec29885010b025b5c44940839c2a029c70285650ac2020c44a8850810738740538e05008210041fd8dc70106381a053c0530986383c255888b1152131470c85630ac206342994083adce382c2528a1d1c45014e05386750106388c10580531872383c25f8e192d3a10fc7054c3980a6158c05386751be6490c4458875014e020c33a8e23041610fcb558e0a8ceb115c105c20b09a1185e01b80411b9514f61358dce8a63159c2b2856107f61404449889710be216433a44a5ad5621c41e3420b814e020c029845b0882388c7028e0b2d5648ac429924f1be5029e0538053094a16bc105853d0a62110471c4531807a16bc9328859115614c4720453d80a612941cb80a681f33d7408996911dce219474640a7894a014c61c80a7087e114c77c8531115a1fc429e818b01f2013c77e8c3b000914f661c80a7087e38e207cce611df238e429880f911c5029e61c8053094a3b1c6608c391d8e129404180530ace15946748ed30e8214c445588c929863a6c05393c30a7a10c42588d90814f029c2188878814f029c30b80830ac615942b093491b3a36cc98993fe99d330e42208ec699833b2c99084411da530e602984a51872070c7194c3988a6159c7458877115614c40e18e4090cb159c2b295248b6b02542b385632d3e16a202dc5670aca15841ff805b18720f7a252c083094a3b7421f8f01012a020c2528edd00a6159c2b1842910ee223445596b11e1a392c2d484bf1e511296432808300a616d401e8f1d04163cbc78084a51dde5b9c6568deb1e1a10049ac44a580a615942b083fb112a1292656c5670ac65b9c2eb84711bd60fbc20088d98962359a432c3f911b2102420a84170ace15947758de700b60f7c43288971e2a15942b0850091b3159c2b18561091e11f46568d9290f312c46c6442f885e3b1a33ace9107bd16a62b185612d41168e2b185611bba5b046f1420b90f25a92041c26d04de020c02940f9901622b2041c26508b2110c22a90e5010603e470285a31c0103e601d96bd1d363b1c10588d8810737dc72c8e531cd216d4049818f08a1014e07c8def0106014c79c845d08aa110c7138ee11e065a9443987c3197a3bc479a85d70cea16a4b108e728b53014c79c84551dc2110c781845d1c4e5a9491585a881f3014c79c80f9143a3cd207ccef100a63ce42b3856508ba110c7138f032d4a21cc3e18f350b7619d412795251d2d020e79a80f91ce60fe40298f390836105420786751bde3b8477880830b72016c9618ec08417494421740f9ad52014e029820b1e0610fc23880f9091e5ae4656d5031b1903e6029820b1e0611c407c861b0ace158c2b08d671ad214f42208d6d0e8e3caa487c06508225102105c0f9121e39cc1058ee10b625afcb4b420b8ac6158422b84531c4e5aac79588771156063c29940f980a6243c73983f901f23cd2029cf35121e39ccb4b8ef1195a014c6608dee80a73bc465683f9121e39cc2b38565008e146408992571dc25a440298e970ba20f9442f820a995b243c7398cad1bde33ac42f88531e6a14647708ce91c4e368601e8b5099d7011c2b3856507be014c79a841b24ad33a648796ac995b159c2b2805b07be219444b85610a023c825a8c5b10789243e5a88ee1121e32b42008f20995b2d4477090b7195932f62b3856500b60ff41ef4cad96a232f47704b5196a2115c7134b51921e159c2b28f35082a16fc6568ef100b62d44400885f07be33061ff8f2096a3243caa3823916a23a5a656cf3503e719f40f9490f9bde32b471385b30ace3cd428c8ee1198211044878f02998314647708cad1c4e186c2b2856108c65b9c7788f211c2e0fec44a4cad995a115c7704cad995a11147814cbda57a053a656c045021a159c2b185650bfa109c439922b0f86214ca1883f92cd637a4778805300c60f942e88e96943721f444e846f0ed614321cdc1eb0292286a068c42301a20e6a652c3fb046e449a63bc011003633aa61fc9532ad24a025b3c03f1d2905be0ec950481d7005c075825516cd05b6656816f02d92f9e499918e974b2d8496e4b678f1e073a5b0cf97235a0ffc7c74193a5aa077c4998192818f5534a5280c719f5121e0ec84868c57005c3154b2d8e56323a58fc3f107de0074270943c95ef) (ReplayFast.packedGroup 6 0xd4c1aa8707049613fc1f88825002212147538ef504c603bc530948106b252b42ce807904e23e6a27fd68d11664b640ce882525aa098c1b380ee895f19cc2ab44aba8ce430c0af44a98e1e49040af44a58cfa27b2242d1c908023e9a241d0f921bd11ce02f847a88bb0e6426643af875a0ebc8d54449900e162c3e3443b806a57f2217c4af0faa393a214c91b23962c042958b06884f11cc9b04409886a2cf21efc0951d0e393c2c194b487bb476c1ee8b1706ee2f721eec37d128d0f5601182bd04bd0f066a4958f1a990d362de83430be5014e2ae8053033507fe908967080a72ad44e7869303fe0d3416482c5002a0074029434d8d260bc41a640c984ea03243fa434d83be4fa497f89cf27f64c0404c86b1008a20b40318328800300041ea423d80024c2210fc001245d08360009454841700049f841e5800223020d8c0010ff506be00081b0834f00043e6419580021fda0a8c0010ee50436000890281d3000446140a7800222fa041d58f1a65016e035823280a7051c20c40339c121d6a005d33f101a43d2001c32f26f100060008003081e175c02985bd0be619f4001c0031e29000600180011dc9000e01980030082002c200810c8017002c0a8853d0105002e0a880a7000600cc02985650ac216e40058de7081e16f40ca8dd50cfa26c402d8dd10dde03a444d8502832b0654005c0330802002a0cac151014e014c6f3840f135d0546041844502a2020c001803300823bf425296b282a3029c7378082814f00040ca8eb702a20fe40538ddb01063bac0728e7f0aca158413587cb16ba39740a2897d046e05740f58c0a832b05441fc80011dd626bc0294151800600cc020810d8aca158410f8500814f000401980830802002c1358e5c80670004041803308ae3b0a019c1a7010600cc6ec810d069900ce0d380030106014c0198ed70bae0f0472c81510e1e3ad4172823d04de184400b8edd1d36083440080a724561514217415180a619f402d40f983d25122053c5650ac2202444c85008007020c0ca8083021e029c24780a7000238dcb5c800308fa21e2053c0a71b9610040a885630aca15846b880f91aed05460538dcb0802159c2b281e5014e372c20080030ace158c23f88d881f312c400140a7800238dc1a680828007000c72280011c6e10442eb8f5d2dce47ac7158e392d36010c252931b1c95000e71d80011c6e15942b086171b9610047228003081e267427f405b8b7a175c72d400b8aca158444a94308007158c2b28893112e222442c84a90b0a0f12000c0011e2a000c2b385650ac2029a001c1a71dae00060d3808300023b3c0d788730f86219473e805b01f23762000c083088a082c000886310ea000c1fd8f1d2d563bda001c85f10a6002c43188750ace158c0018583084d002ea738f008003020c22285670ac6159465e886502a20fec1ef83dd001600042c083c510a648ac2148ddd01f23a0a1f6c62b0e9615ba1e0c26b0105082e1378082835f020c22e84451dba5aac76341a788ae020a0cac4571c6505460418de11d123c5407cc41b01c9020e07c844101f2082c0418e3f02a20fec2008e451c6e5b9c6e5415182a20f040d385670ac610ea0a8c0831c7e03e410584431c9616c40a885311c6d054602980831c8a16f41e080f908e22bfcb6585d702a249ca041c1a7035e0fb40d381af032a11fc04185670aca06245c541af834e0f040d780f901064f0c0c4820b01064b5c42c88ab0ac6158429984491d3d0f0624781a6835f03e40d784431e5d06be07c820b0ac615842218f291e3a183c29988a71156222442c84ab10a23c341fd8cad1ddd03e604181af090a5a94915885310e61f0c43b88ab0812082c01e8483078228541fc83fb080203e47158e371eba372a07cc5b50bde03e42d14485881206bc10580830ac6158477c8e39031614cc455885910a228541fd84011dfa39847718f5d0b45102677b81af01065a9443b88ab0811120e0418f250b523912204c0831e2616a471f41af8a9a069e2b18561081214e46bb85671b261dbc0d381af0ed2120c24084848a73158c2b084090ace11f46c944098a82102229ac0bd14f1102629a86630812082c04185670ac615942b08481171a18dc307853925ae377c429858b111212a471d818b1e0d14e629a848110f114d605e85390a6a10243b781a7035e1da42b08675170629e45ce8199164114d620483f90a6a021c30746758cea020a29cc20b0c360ef429c84628ceb06240c78e408c1f183c0414539886214e2307ce4b03163ca229cc20b077a21e426444099302156c2048483090211f410583bd0ede158c0d381af0ed2158423184311aee12166d78afb0332304a234c0bd093d0fb629c877708d1082e04183ed00a6131421f84550986183c10584848c1f158c2b08ef91c725a8c779420bad4a21dc44688ab041616d42558f068417082c72045ef9cd216d47304551817a2bd229fc0bd15f512167258f010b6a3ca21f6c3ed07f2020c02984851da63b5c2de867d136239f429f8ec72d4a21ec43987dd0f86219476185d72c4217bc72c8611007653a474d453f8a7e3b4a2a2c67d00a616f41fc85ef0e1e1c2c382860f14c514fe33e80530b7a0fe44d88e7d0ede069c0d78769031e110c76e820b0e8e229c45688ab10be1f7440588c910ca02d43128ec30332175caa396211cb1)) (q (ReplayFast.packedGroup 6 0xf642ae8489059e0bdc66b86b106da098c3dc82cf04d2403c0f483d90d0a02f41ef848925261dd42ae82f719ae1ac41b68265059a057c31385f724ae1dc40178ef504d24afc5fd81e90522231c41f80051bea40ea167c3d903d24afc1ef900f0d0a09a4244868b21b616e4167447380ca11ca244c489017a057c1ec86aa8913011c0af43df82be02f404681e9252659b413487b90bee0a4401d8779257e403c1ec855d02ba1aac463802f00920114023964707be127c211c44108623bfa1efc4890bee534c232909d203243cc8f0818907bd02460768090822b04540ac417782be005c2118045176d04fe0bb813e80df01bca1243af8cde4c52167c2cd010e0b7c16783af0b5a40aa2dcc2cd05aa0b8417383af218216b60f4855d201e4a1a1d7d46302bd0016932885d0fe2202c00292bd06350aa600b94530831097e148825f098d093e04280891461092e47b93fe832339342a98b748223089c0c8410b85c60b840a740338d7a00ca01dc03b021604442309196822300ec137919b0c56434c3a38111007e021a088c62b21a600ec131913d04de466c90388cd101616cc30b820e821718ac869863712da3e1401d810b0b5a0fe412580e51bd24a9c02f867d0bee559c13489a6807700ec8cc405d8aba515a01dc03b03fa18ac869896d1f0a16b4089841b0cfa1464046824f139a4934a4985f7230609a414f8253059645541698df4807718ac8698ff7007607c44b68f850b5a44f408980172332106c33e8519011a093c2f989cd249a524c2fb9657230644742e6918b075e16e402e811123360aa44298a14855317fc04992290b1a1efca3d82a906b20b2c8aa4111888609a40888e288c5719a44b68f850c56106c0e1462b84da466c4b68f85121e09ac7fb866523064a9c31546698cfa4662332c96d021e3e12315c5b1007a2d44a14862a8c6f185ca08462b84c244f230bc2e7010d11b6236849e8c2310fc20e460f808626fa2f7c041007e54022e8c1eb289116d60a493308b534b041a145a38f421e6c6e0458b95ce2b341c08a7080070b3400190da8b070e9c3de458185ce0ba40a744bf807e0b9ca57442f8bb615f21e1d4cb023a0672133ceb3246a099a1c4c07d266504863ed87ef03160482176c665029d099e54a8ad9066a2afa0e1c1130b82011c1e1410f821e146422b8ffa821f021c13384c3021e070c17684bf01561464471880913a22caa0e1c267097e146422a91a5082e099c26180ab022640dc00b851908aa012421f81c30b925104130806102961c644a2883d0336468c9838388838710fc13384c3021e021c0e190ce84cf021c055851904ce1174262858113a210fc20b84c5022640dc28c80390b06434486a90cf023610ba2c1c5b323223a1c1b782e71495160621f84c5010e00e4055826128c620f416680050fd61f5c727947f22750e265ad8b27174e29fc5d083311711099e0438455007202ac229843f1ffa464c8ca91a10236062c217410f92da3e2428c91a6810f043c043845320d5021e1339079010e168a133c10f04ce116c7da42678156099c816896d1e9e41dc20d867d283e09a41c4906d20e6108c1fd911f21b61af49a94389adce595c83785bd0bfa40b40a790db0711099e1338f4f20ee124e08980470b8219f420d83c3849e559ca0f808d04d23a92133c03d077a01cc2c190770b8219f42f985d720da0ff42c0410f84ce41ac1e190790b62043c7da803d09250f0e13683c284cf0f0c136907904ce41da249c10f1f6a41d41e1883d0e8e368c130904a84cf0f0c83a8415087e2d74966826720dd0f0e0878493078641b483b896d1e9e021cb7384628787124c83583c307f641ca1e1c49320d625b47a78113205a447c86d9077092641ac816943110a6217c2c585bd0785124e0878fb50b1640b483a845520f216a4249843f20dd16a683b867d0b7e26c428c93a08b17162c2d1c96d1e9d162e20d9076821f41d422b906b021e09bc83c83f904d6098c816904b008645fa087d07704d640b4087907308ae41ac2c5840107f63d3c125906c8b1741ac50a885310be0f0c2de84d0878719f42fb89b10be640fc2eb906d078611946134585851658d2043d0770226021c31b960520e217dc1348111053e127c0798a568b070fe483593c70b0309b4135826120f23ed482585b128bd00de01e803700863cf22b7c7a70f3244622b3c74d0ea2155a2b2c4f92ce1158e3d080e102dd12661ec849905f50f660d983d88ac3005c3c585d7123d15760f481471e15151620785f6844b174411242d185a2127a29ecd8512e114e600d942a8a6719f4280c6c506a61c62138c67d04e21b841a7946684e309ac131867d088a115c13787b104e2172c45242718536098c339867d01ae1244222845704e209bc35e85010a660a7404687e90f62005c29c8a5d01de48c4491453986a619a435a45338d7a2e94298c6c521e9140633e86bd08ae0a6c06b8491088a09c4072850106a6140e5d290f48a0309bc3d88503052a1402281c6c128ce098ca0d45018e2a382427fc6e1216912ae3d0816e89531e7c33d44a5a36223bc89f44858efa0bfa138c4850d8a1204248968d09521af4138844d04d642e406b829b14c109c6138848589221204252427184e2124435e86c50536035c87a427189221204b46844508b6115c137829d002e134425486bd0956) (q (ReplayFast.packedGroup 6 0x1c22eac0bd0112239c4d392a08b5319f438785bd2aae1c3c33e933702621c3c33e801704ee1d42098c70f0cfa17dc33e870f02624cdc1e485bd0be24c7c2ea9557262a106c05e84c925aa4ec42d481e9117d16a614f8bc9115104c61e4848f0e1e16f433e85f12aae4c5405e90e505e20d4436584c9053e1ef44ef841b25aa4ec487089a7252a16a2038c01700e21e3c09847b78f6e4c0a460c79f0df63d5c2bd4587a81a161c41940b78cfa01f4a3193b10e1e02dc2de80bd262a58740e540b780fa518c9d88d9f0e1e03e414d927d03d202dcb0e89c9266e40c445fc51b132922be0ec81d514f522b607088ab8c8e4a649d145ef8bde40ba302d3e90c0912fe25f8086890b12141ab48a9a5060082453c3d5131d22967ff92da91474aac37d48a189ee50d244dc4f72be1226620f83d128090ea634390e50751225e2138045040e10923d4c7630ed619aa3a9cc412be2315238bc32f13211b665328a910a5e2a5a1f6cce50db23522019c7a90066580cb0286dd07da1c5a019c0170ea600ca44ac25327c522361448a2700b522260a1813090ef541c5ec939f22de491a433c7b513ad0ff67bf83fd22c9138e321925e89a70384323935c8933106c3e34425888a11ea0b2c4d31832126431a888902ca13e460681e92cda22244338c2110ee0d44212416590ce308443b8165084b0e0c5e34165884a0cb444481e909a630644338c2110ee288445a88910a5e1e6405e8a9306f659b45f18c0d12322f5c9498391028213943ba84a105222ec406f924509c60594ab68c14884b22240f484d31832219c6108877144222d44768837093218d41c18bc706f60d445f1966d123230345eb8f37084a4fe2444c87710ce30841c08bf290f7094ca524499893209a45f94499893221de2168b2290e7035c2ad832d12ed126643384988937504c24d4867885a24ac5e38b2306fa2fcc2ac863f0d0e0ddc5f144d389a64d0c59144d3aa322fcc2a784998702308217ac1d50a56398a176cd3707022e1a113c0110036089c45142ab8c8e1e8ca0442379ca2513484341638cda515a089c1670e4a08f2059c4fd172d0176148805d04c209ac023811301660bd41c4814f10ce408c9459150816707a4130804725261ddc3ba93ad02c64ccc10a8593266a02cc1b491a7226a2394155416384c207a489792930eee4eb43ba8499000a0bec20b82c0822722348e6887702c621ec87f91f510e6053c01f8113011a2254008806500be018c44491dd226e0f14176823710a602cc8d4885f140a46744d184d323da1a7493d489590e647f4449cde910f121ee43d888d8a3247f243dc87721fe473443d8045289e22268fa83fb23fa081c8ee487b90e647f443cc67d0f8d21de24991fc90e7106c8fe48658b6647f242cc5590c5a4fa2036c17f00d90c1603e8305002239c2428c3d1144520b69418c78830b061487e4825868225241d1876d2d9d206605593ea901b3024a518b1a8133095404c84c68ff71dfc28e47f782b257340ac95e31ac51f0eae087c28feb127c3f5c45708391fa64dd82fe8faf005c63b417382e616d23e6c2e7210d0bae6428ab7186e208466942d785d6053c16b906485d70b5417580b28f8f109c2fb47c3993a0dd4646473783ba076c56c447188e2118a32cc1db103116862c985a0818f031c67d462f8e6e2d1a213c41b06c9041e08384268b7301f4916407b837a01ea177c6dd05dd042e0859056804b004c01245a39f7216e229cc7a50b4510ee00885388087010c21d45c1822659aa25ac5c126290d7e3178658864b06fc1af4029805212d2065c7af0195082610483248f7f0ef49ee47b98ae22e4a3b9c39d199d1dbe0ed93be8ed3005c4cc475b947646923a8c5bd13e1044603e81108cdb051c88941fd83fa19b238acd731af519ee00b88a08907120c879435f83660d7a191c2b3064519d60c48a408467021c81d8237208907ee0fd859b046616862d08693202919be14a945682770a7c0e4813a8c6b18d460d95190c6a306c2a7863518364d0c3374635885a18d46118b250cea19ec5d9842d0ae218d46588299152a0f0c14d8c1e8cf718d421682910cdd18d631a8bf5085a19ec5924635817a2a5438a872f0c6a307c1488bb325764d1429395c28e9b4d8c61a471597ca10b4592892b06ee056231ac42d164a0a6c5fa863506e62f9231ac6350e5e1564876470b93ca1c161278160818f1ba4063467b86fa24ac0ac467587022fd2337cb2517ea0e046114053a76a014c81346698d3e1b4437d456181925832211c95d20310f0e95d934486cb19f40898519011a27341b287750ef21ecc3d487b50e161c4424f842326ea0f642b084d1099a0e14a81845901de194c1e1836a8ccb2aa464e8c9919424efc64d465381de169612982728ac30f648078977115e11048f5847a8847044c1b287110cfa1c2c4e6808d0a320e144be8f5d06010d96a1b867d139a044c648808d0a32127c2118561069e0d541c284d112fa540c2ad844100ca11dca648a050b4a05fc1b28d248ac325fc1c244238cfa044c24f924d011a1464360870f2ace595c2b0900f084611ea2f3c6dd0bce194a01bc0371be23d8c0188fcc8c6f19f4926462b85be3daa2f9c005053d024600b8091093d16e691f8fcd007240ba1efc5c1068617c2193cfbf064d0b3e05e9690800b07a49498775201e) (ReplayFast.packedGroup 6 0x221496293bd165d0eae36f83a984e21ec438d842702bd007e33e801e85eb052407081d9073a08ec1d18961243e213403985271172221496293bd08d62cbc20f82f5274a314a165c39d047607641d18bff05960b5614a8c548597211c94f884d110a4ef4b4283d1280233b213dc1d9073a08ec1d1884d1172060c2a7829901c209ec0b78819123d0a666b58d690b3e359213dc18303b20e7411d83a3108e4a7c42488ed12c20a54495827b06fa1a2a13dc39d047657c44ae87531b0242f46b841af852a2a7a0c1c27b04e2120424a8d6d1b06060c0d7897f243e01cc293918f10a906be0d78c028307300c2408d6d092a360c13d82710a46060c0d7c32d06760cd46578cf10dc21b148b941839aea03840ec838d074625fc90f816f109a01cc29388852bae5b245c48183035e265c0a0940519e2107c9828a43027d09ee0ec839d047636241d1884d1172221413d8481092a35b46c19435243e26842938149279212c44b2877f11321472149c5410b6909ee1ce823b092a360c90f8495073a08ec42a827b2db201cc24089611ad909ee24a8d83073a08ec6c489a12be107ee0ed85d3268634ca069c69305320d2cad0808d0f11003e069800f195600141a880d2801f034c0f480d303f610b45c2800f07520e0c6c341fb885a2e141bb8d1a81a7034c0fd80d709d107ee069955b09d1034e69a80d327d60b2a069c0d7059634d2007c0bd03f635fc57181db01a635e42ac8d870e461e645148a2b093e50ec2ad8465116222dc45e8b85253e22743f18169127e0decaf28381121234d41488c570726037c13d819501fe040413f8059023e02b4057864d001d07ee14995191a6a4d0c1d540d383f60b54274951901a507ee9a180d383f603dc24f854105aa361c0699389170a0dec68d42d585aa34d42f9c72d0a86570a16ac39d05aa250c27442d592860b2e5c2837d125632aa0fdc0bd15c5071e05e9413038e19e487285f2838f0994a0980bd002e0a44144828b038e0b54031903d0bb2178c00c41c785160a241488265017a0b5405e82650516253c2e186b928265a34872801700c640dc04681fb283a0f6417b801904520b2c371836d0eea4b6c22c81c6929f439418042d5a826439431e863105aa21dc2ecc67908fe295a16ad413002e5a3431f941321ca0b3416a8be9129e4d3216ac45508b239ec7a2954905aa024c2ec4555a1ca02f47b682650c7a18fc22a89a9052215548858a1300a20aea2aac0bd282626a413293e30cf2155424f49a98cf20a7c4ced0e51333504c0024451868a231a0f3c85d0fe2079c228498b850a094c4ec49819fe604da4bfc1db193e4a9212ac25506720d04670495d8476417a4a3d0c328cd1fe684e818b23dd1e1e0dd92a68ee30e9c1a8834b14b9177e055923c887750d4a0394048527153c6c341cf80f6009c0e7417394e205cc56f40f193522f4419680730bbe0b3c078840d017a08ec1498d37159a34d469685d32aa90a4e5e8832d0876078c1b9877081e32f440a3832d260e2f44078939d065a03c4149878717a20cb4a9d823b248e12843fc8d3516da34c47188d088ff31dc41b9843a8f0f50645ff45df97a255340a380bd047617dc19693ad06461fe43c385df093e03cc9f18cc3134e09941688e0d0336162248fcb8716fe2e0c27c850884772f44196823b10531bac9ff823d89024fd211dc29d047608f42ef88f9135201cc414834117fe2fec57c848117f120a66008bd1028e0cb433c815d03be0bb46c486cb0bd6150c22987e88ee32f7c1a08d1c8bbf2f440a3832d260d10ee58c8341170d08ee5e88147065a4c1c69988f91a6e2f445f48481065a4fd4696823b2802563a11dc29d159a076c2be8af9116208ec94f83f59d760a546204307a8da548a078c48118020cb45e880f122c602f423f82d1039210fc23689a9011a3bfa078c147017a4fd4417939f060e10ec979832301e21e1c24085f72ca6072c7b64307a73e0fd42ef93ac847b2a241a08ae4821b037c086823d10520c1c48345d383a607645b642d5ab023e920e3c4d1131605d477f4137838e021c17382d5218103ae2e993e081230f243b884532d2602f488d80eb054e0124046849f0cbe0242075c771017a446c1e48137260a114cb4992d502b6050c24f843f29560f3c07547718ee2057c3eb8fc48ee302f40ae815f00c21dc2432c06124ad04de229891f198e219409b835326d104de0ae815f0e323dbc0a491eb026d219666386c5250d16de2db8864923f02f40df93b1082e0124355491b8a32057a15bc229056d24662a084ca9207594c5e4910e91df297c0e746c9862e4a1a31dc63b0d910d6e82a9562824b0d6c09248e78a0a59244d6852b164d23964f582fe85633d9c8794125824a0ac246cc3c910a923262d9820e843b0c541d283a704390dae1b580ee91874deca0393448f0b08a415a8c5c8cab19542cc93488c97192c85144f1898213c23a8c2531f791c3e04686ab192205fa338cc33043232022f8c9e50ef9175e219847a8bab0a441d287848b7b06bc413828084ab33cc19a8d42816f02f403885bd016e09540af900f07b2011407286ab0ce207a433e89a68b533c9c22d969284ab02dc038887902bd04c636b8586816f39e4038c5bd0e1e02f405b867d262a04c44d785a905e20d442f895570982175c14f85d518ca0a1412a841b25aa)))) (q (q (ReplayFast.packedGroup 6 0x2a22319c0bd1539181605e8b028be302f456b45b9817a2aca2cfc0bd1521163605e8abc8a3b02f453b4515817a2a8a27fc0bd14d113be05e8a9689d302f4586449f817a2ae2249c0bd14dd122e05e8a7a891302f4535446b817a29f2228c0bd14e1109e05e8abe882702f458443fd817a2c2a1fdc0bd15a10fd605e8ad4875b02f456c43ab817a29d21d4c0bd14e50bd605e8a7e85ab02f458342cf817a2b6a165c0bd155d0a7e05e8a8e853b02f45694299933e481a146d24b0b1109ee1e7932883e3239c60b89ad1825077605b871a83870bc47764177a13a421c1fd908c8297011c16780bd2726495c648808d00c2017c0a59463259a0854130859302ee28140e1934303e20774459827a83bb4b340ee41f183864d0c023925700be05dc502814b042a164c13092cd28c6018405e808d19224e4c1a5827a8387011c92b805f02ee28140a582150b260984966946300c202f40468c9127260b3c0f881c3069610b413dc4cd09a249ec28a84f302fe1dfca7641f1808e495c02f8177140a052c10a8593259a518c03080bd011a4e4c0f8966524f507c614d925700be281405e808d03bb0d5ca00927a82ef011c0a582150b264b34a31937524ae018405e808d19224e4c13682cf217e1224002817703d609ec14681f103ba0784194428d800a0f6400f82c7131109ee16780bd0385052e05e82cf00fa122400281eb0296070e0d7849e829701f424481eb07b2001405e8c9102ee070c167814b19fa4c5c130836704d609ec249807d008e495c03080bd272601cc365828d098213bc2c492a721d2442c97b95a7138a28dcada8af909025942146c589254e108c97b95a716b213f43fc427b80fa043c262823b16b24cf4365949d202d052e03e80bd07b202349c9826d008e0b3c00b82ff0cfe19cc13d85c9087e0984135845308ba052c51f877d26da443213dc6730cfe0bfc023925700c202f40469393042609eca00968b0be109ee3b282fe838716e433e81c283e34dd405e9393259a1e1a0eec719254e2984110912101760cfc7af84fd19421d0c8f940658826019444941cf817a26a20d7c2611f6d060e1d687fd1b4103de1d28450800f17fc0f8858d0ffe200440f80071191030e14188f7053e0d141d283a7051a58a40e7408b8f62519c96d829509fd014e19d833d0c69012e22d804b0cf21d7a025c0b70922012c072844d0f56005c33c8b1d0e421b1c57b404b82be014c22b804a80a7035c24887ab0cf20a74022815700a61c3c396875c80a719e439790ec80971b1c365804b0cfa09c43d58481052a124433c8663163a43b430287210e5e5264045968d19f20a6c1ab801f2a92476473d8053008617fc169927481171b2c33e82710f5619e458e872121da1cbc9f484810922005c57b801705360354062835711521e3c96c8b1e80a70ff48af401f892a007c196829b01ed007e00f80530536022c9f68d388117014c14d801f01a20d1c649834f1a6e02f456681fb1a661a9caee8d2f01a20d1c1a781df05362544a00844d265e06ba029c29b003e34cc5b680530fc622dc04588f90305022e00f940f011634e2029c1dd018612040ee801f017a34cc696819100a623e4516801f16da060c458929f116a23b469b8be92b1e34bc36a86bf07e9077600f8b6d017a34cc2408d2d03220d3c47c8d37052a31040c188b110fa4ef41e881cd280234ba0c1cd371cea38f4ac7939d1a61014e05e8acd254a1204696401f892a060c00f8b8300a60e046c1405380a60d3c00f839d11f202f457084811ad20b2c00f80bd15c2014c1a7839d11f2120439e827a8307120405e801f26862b841ce8053069e23e40a3832d1ad2258403992c480a70e740ee86ef0476014c00f80bd275a060c10b81d91066211c94f8495090235a475d82d483bb014c00f83a903b9014e00f80bd0dc2060c02981dd892a36020c1c49515c1014e240839d0dc208ec3d0801f092a35a44b68960803f007c06881dc803f007c029867d0915014e0c195f1243e149c00f8679017a005c14c8053068e42cc3d5871d0aae1cb43dc9247090220b2029c7ab0cf2014c33985570e52051c962808d131e03940cd42998306487c293801f0cf24fa20eec1832be2487c293801f0cf24fa406185270f5619e458e85570e5a20a43dc4183873a0cb407bc23b018719f49be401f81ee21cc0a380f7017a1e9c0ee8571074657c4061884d11724b14039801f122e25842408298803f03dc0a392c5017a1e9c0b9921f0a52149c06185712802007c22695d70902359a07bc0f7017a1e9c0b98381073a08ec176921f2be213e4519939d16fd03de1ce910f017a1e9c0b9838101860cec5a087ed0b11030e13887b1017a1e9c0b981dd073a0e8c90f86331092149c41b80c32bae148c8878a7116fe12045be896100e65b2407b86e1069e5b7207bcb4116aa4ddc1ba80cd16be1d4459740c3a43e15c400b8a3303be030ca2d80f7194d05ce0c18ae681ef487c2948a330d320de468c401f817a119424f87a7073a08ec07b8295003d03de90f8527017a2b9c319852902e5007e07b8465093e0eac00f839d0476487c293867905ea0f449f493fe875703dc232849f03b20e740c18149075608ec1d18961243e18cc42380730a524a7c9628b81221e2cbc9ce968516a90eae0a481d912fa0f441d5832d07462584319884d00e6) (ReplayFast.packedGroup 6 0x7640fd428b8e5e2412083c41b10f102860508106836b1644145407b836a01ea194c67921d90c2e33c902686130a6c87342f9859a0062161c93d0cc904863a58b2c807300e409042a58b5e0a9215fc4fd09510a6633c853685171664204426d8b6649ac224939484cb0fe432f8468846b1a6464541ff8cfe12ba058cc1d05aa340c6cc80b118e107be138829882574b4c09541cfa3720f4494b41c787260c2418585bc837307fc4804191a82643940e7815e81cf154c073412784de09b40e340e79c9a29940c8405b85f2006201dc02309c10066a09803b0cf217dc02d803b0b7619e400c90e520e2493443385d922c5016e01d80190cf2439424e805b01ce1b74b01405b807619e424e85f68077504c8728005046a006402d90e5282600ec0a5920304ca00648728719282600ec0e781ef0cf2049c0078c931802247c0ec80732bea212442688110fca4a9465193e3042e09145de4127a1ca504c01d81cf08aa049c9538a1700d1049e00c90e50e32504c01d81cf03de4bd40dd403ba82609b400c8455091a439438c805b052209941378037240605640dc820f1012216c01d863f001500ee38c8843174a01a492c81bb0076461ca6e8f86803343944cc863f0b860064367868f00b64394132836901a203ba00cc0b70cf2458c00c867904ca049ca0987f28033439478292db0f660bbc3908018846b19e48b1412780b643942e186311375016e15f828b046a049c163859b21ca07ac02d42bfa82608d409390e5058e073c16181610b26166c15f428b846a049c163869b05860a2ca0985930b3643940e78161057f09942ca428b8cf207bc0f5916304ca505c0df92e30515016e97c816100b507be0f782be824f4394093941302be439498381ce846b504c11a42bfa1ca1eec9494235846a439415f83a10aaa270c3168639077606d41f183288aab08d487282bf0742577c1ddd0e508aa110c22c847f145a4e9a15fd67f13650a2e22c857e846b155433c90e50c7a08d44d883bb2a4606f40da81c5138226cc7b78a56846b18fc31e86310aaa073c33c90e50e32168443b87bd056e24b400c954f05160afc11a8455174a4cfa43bc1cf24f91686872863d0c6228922aac67921ca170c05b86930c7e099477692db1e0a27a41d98019056e548c517806922c50ade1149162839f19e4872800522c6073c13286790fe5073e15b8555016e18f431890e5116616840e788772102006215bd0e5000a18fc31e86310cf21ef44bb8a250b0a0adc0e74977a1ca0014132867922c61fcea5b84688aab09b4872830121ca09b486d826f0cf21264872845904de25dc002863f04da1c640ac8455237a526c87a42af855e59c20e3c1c70aa90f9e1f386ec8f6b1fcc0d4923c8bb311a432f80f30bb107763da81dc93271b7c381413fa51204fa344c9931789184e34486130b550b1616182c5003a3aaa538c64712e1025604a852911165a522ebc5ab0cae175a0cac39301be06523cac33f2a1e1db43ca4a6f8962259415384cc85c329bc17382e121a929be81c82df010d29960ec85348c1f0d14148822c8bdf2c7453240438c1e010c2f74a6d85a6416214cc01f14a506be01f8298817b02f40d740c3817a030a00bc017264d05ce05e81728bb302f42ec42b7802e0ada3c2c0170f0922be05e88ae8bab02f42ea4867802e219a382c0170e09229600b88a48db302f436c449b802e126a39bc0bd0e6d026605e80988b43005c2d047f5817a1fd2175c0bd05d50c9e00b83268ccb02f43324a6b802e3f3a534c0bd19a904ee05e813a8e17005c3854191817a064212fc0bd04bd299e05e953c8b1702f42c5424f802e093a168c0bd05a111b605e846c885302f42144409802e1022060c0170181131e05e84c694af02f452b4a4d817a2932532c01715ed106600b8418895b005c2564607802e181a0e5c0bd0395298e00b916c934f02f44d347d3817a1f4a525c0bd1d49023605e808c9487005c9774a3f817a4d824f7c01713dd17a605e85e893b7005c4ed493d817a24f251bc0bd159123ee00b88fa81db005c0764831802e20c2519c017215d0fae00b83ea93c7005c4f14a31817a3492133c0bd04cd28ae05e94a09453005ca354a25802e524a50ec0bd28f127c605e948089eb005c27a49eb817a43a24efc0171f151e0e00b8782896f005c25b456d802e15b24ebc0171f7d274600b8f7c939f005c83049cd817a3dda31cc0170c7126fe00b8ffe9377005c80a46e5802e1b9235ac0170d69255e00b895692b7005c4ad4913802e244a2a9c0bd0aa5006600b80189247005c491417b802e05ea14bc017052d0cce05e83329223005c48846ab817a1aaa4d7c0bd15d526a605e8a6c8f17005c3c5499f817a55f2381c0170e05195e00b8656932f02f49754989802e4ada3ecc0170fb11e3e00b878e81eb02f407a4925817a2492490c0bd124125fe05e8aa692bb02f455b494f817a2aa248fc0bd1555245e05e8aa4921302f455648e7817a2ac2016c017005922a605e8a80913302f45414893817a2992416c0bd150d20a605e8ac6903f02f45624819817a2b023ffc0bd15951ff605e8a848b57005c2d547f9817a299a3f6c0bd15311eae05e8a9a8f3302f45504787817a2a2a3a9c0bd15e11c6e05e8aee8e1f02f457646e3817a2b3a35fc0bd16091ae605e8acc8d1702f4573464d817a)) (q (ReplayFast.packedGroup 6 0x9c42b83031221022e33e8673087e14443d889750e324b6c39085c513d20bbc13d82610116023425583d92b420daa045c08b1ed9158e01a819a8a671af448645118a6610b426dc03314c112ae33e922c88c31d0c0c241739b1234e43d0817284e309c42308c070ac62fc2230c79f243e48f40708bea87333e3ca438f9a8247100403c812323690da614a88f686c700d433c86631f463d047cc8f650bfa2a3215fc1671fb102fe05f91d681430284502428d8bc24eaa138c82d243e167a06ec0dd0201092e01a84da809758ec17f4035885a00d422b845b09a100d601a827113a6012c01a8491089a115c0a58f6b0cf23bd422d8177007e0b9c10788090fde14446fa91c2809700d4022826309222ce414d845708b609c4226814b011a012c11d90f50b120a341ed82f106d23bfc3bf870283df03144e740358cfa00d20b7cd391b061e9c0b94035930612440af842d03de0d1c1a9807d05360cb4025845708b612040b780350b1258441b1924b24a6215427c962d243e34bc14a8bd9049500d60af81ef068e01f416686790cc62e942418bd92c3652b43128263119a167440594851ca200d47c7416f82be10b40f7835305360cb431a8481009602ac8878a1d101a038415f816f17e10d8e05588f90b1258442c5924b2be221542dd8d2c83df09c422d815f053604244a892d503de012c268844b259a0cb453080ef224208849c3836311b24f5c7e34363ac5a098c723836683df1244138815f053604244a8804b02be3a8c0f78457174a51b45309121146a0882185c0bb0b4105be055804b04e212acac6816e858f10b45ba40bf9f4a0ffc8f74065a6f2436c17c82cd00ca132c26684170092055c355846114be156c05f4065a6f2436c1638319059a019494194cb0e7207fc3114065a6f204bc16692830d3a436c163831505f2053403282a70b960c2c8b18253019209cc0228a0e8617436c1669379029a0be41639283063205540ab830b092210b44d7844d090207fc1b18653133d0b1e166819d058e0e64af342c7859a067416383990581188ea6c916288e70e041d4444383122bf21cac1892dca00345b342e1887e110c77a8441088a0b8424c8473078a21744058087072a4af47e542e185c242ea2ecc4bf07b6079e24c83bd0cf23bd42398087233e3fec0c581e70f7d17061ed84bf093219e433184732322521c8d24473807a424a1edc4bf0932057c02285c107b6198c33c80d10096124422280e505360ef4953910f0eb6188c8c843db888a17640af80450b820f6c6f4846908e607243bc92ed22c50f6e22d85d9097e12641de81911dea03140af8017022e0fe424c808707b61f440c682e08bb3057c24780e51bd2017ca8c85d9286d12fe0af841b097e125431d87c6897f057c25f87cb00be106c05b867d16ba11a47b78896897f041c0af449982be043c31690cd0c7218f40c891890cfa12fc24c463d8c72057c24a84990c77116c52244bf888a116c8c084bf230918e608791868c63285c0c8462d82be052c087841b230d177e20b814a8bb31de44d3410f821e057a2dec67d0ced169e1a582910d19108635484208b2b2d745d245558cfa2e92254c89522c5119eb4987b71b491086351926e87af085c44a42c392d24a020c1c4a9030615342ca418387f20f242aa84a90a9a326c2168b3f0b4232744a782c30a8232642ac8ca10e463a6425085270c8e074c07087a329ae0f44461842102d200644d2896f192e0f5c25184d508ce3c647088ecd0c3e060a2aac45b095300642aa85950b4e10b459f8555193617642958c99058600642ca85bd194212a40ac83c90b4232744a7841f086a0aac27c8c97263e14da2ecc5550b2a168464e8c9b0f460b0c00c894f01c2170e461841f0bbe259a2dec5550b2a326c2168b3f058600644a785a1193a14bc461841f0b4f169c4b345959936253c2168b3f0b4232741618595194216be29792248aab16bc24782c30b4232744a7842d167e074c3cb8c93140e2eea254c9130ead0b0e64a855508fa168464e8c93006632842168b3f08fe326c16184a9281e30a445881c9113a11b420f939b1931155664a8555129e10b459f81d3192616f40ac85a1193a11fc64d8abb0ed610b459f80f30cbe168464e8c930f3a11fc64d82c308da11ec64c841f127d16f60ac85a1193a253c6148649085a2cfc0e98abb08fe326a1c3c3872a661db452445af8a9e32822d0c4950b5e32844a78c9b127a10b459f84911926503c45b87e3090232542d092a48b5f153c2d78c9b129e00cc0ac8481192a038432c8bba8b77038491e45af8922324a2d3c0ab1936253c06b8b3f0b4e3274025848119424f6464a45a7888a02ac33185a70b5e324c23482c3039116be055847d192a253c4b98c9a8b4f326c3d1894f185219249ad89268b4301e45dd45958ab2324c64d894f0066056427e8c9d2cd21a7c0c8875e8aab11f464a45379452540a257c74d25010b0e1618c9b129e00cc0ac83d114462eea161c3d11936253c49e8bbb00f2470416181588953326c4a787a3127a598c5dd42c39936253c64e83f907a21e8c49e8bbb00f24f4c2d3969b094212c4161449d8eda129a246c469087e0722019c49b1b92439433c80328893055c0484409a57615ea1f1c9e90aae322412d891084f719e43284211842209ea1ddc2130c750e86a09891483f7) (q (ReplayFast.packedGroup 6 0xec90f88e10af500ee6768d691aee00ec62a402f80561504268402b8902006c03e82f1005613042a085270d9a24ac01a867905361254013801f085a09cc1248295065a00bc03d858902e6096c17688310496020a03dc0e7006e01ec27e808b0c6901ee5f88c491ab635746a88ce51a7e56d401dc7230dae038a01bd21f01621e6c1d1884d0fca0e045908b8d0abe14d2017c01b00fa01c416691bc805700d433c8481005d007e1a3801b890201ec00f80370cfa006c01380350cf209cc14d829500560cb401d80930dd21bac18c83ef1ed2028437285c51ed60b9c0bb40a190b23c42049c14703fe0cac34d861506c2229a045c08b1a860eb462680790ec1022e991884d108e1f9494f808b18c2183438d408b8abe237428a403b804e12540ac85a10f424f5c5e288e700f2317a015c29b092a009c03d8037014a039c14a801f275a548c368803b02b2168451e87a100560c2c24395f111cd00ae5d48bc1177e00ac5e2403b80f600dc01d829b275a1dfc052808b14c100ee03d8495004e00dc14d93ad0dd24c5ca9180a5006a006c33c82730ce619fc33e8f6d011a1d3c12d898721b628a4882403780f61204050812302de0c840ff8093053600dc01a872f00763112049c0931ff2057a0b7c0930246028434f84810536125403d801f004e056492c8a3d0b421e8421693b901ce1b446e6830b177e2f141ee8bc114c200ac1458ba88127009c091815901421204b46807b003e125401a832d063a07fc049829b0aaa168459c842d27ae31148904093804e048c0ac80a10d3e1204b46807b003e125401a8453012650049f5829b030628f407395d4824719cc33f80a10e421204b46807b003e19f400d8027092a00d40918137063a07fc0b78ba50b8a114c3679401017e4faca01829b0e5a1cbc3dc8b6482df01ec00d84812d1a02840918137063a07fc0138495006a2ce421680631ff20a6c6229403283a4412091c4812d1a01ec00f867d00360c54190831f03fe048c0af80350cf22ce40468ff928164a3a091c4530c564a9a050c07b003602849bc831521b5028600d86790cfa028422985cb08821204b46807b053605bc0f381f50246058c1418a6283eb1684013815900f6007c24a832d27ae10b452d41e78cf225120b7c4812d1a028414d86730cfe01ec1908123011a00dc38e874e8247114c03d8555003d00de03d83150cfa006c013842d006e0c2c53040a180f6006c33c875f01420c5486d8092814319e43af801b26f2024a017c02f08c5024e14d8495004e056403d801f0b42158c530834127ae4482017c0350cf20a5491b8272803719f4966814b00f600d433c801f0142006c017809323b23d147988189014a0a6c13080ef1cf60d646eb40a5806a556a049c07b07a2028400f8027092a0a6c21680a48037518403d801f259a052c01a86790cc6006c8ec8f45088e09843128e7b1196024c3ed96e51e61006e14a82150b2616442c780a100f6007c24092cd004e125401a867907a23f946ff83f3003600741648a1f087a118c2ad829b014b298411089f114464482050c679128a1204966803528c2004c622808b8ab20ca203dc67d004e294c14d81bb006e009c529814b02bd009e14d842d004d00de01a85c10882079a013c5110cfa00d433c8663004e07f4050815f014a3bd401b807b2c5a42e44a0961b0882022c09183988117022c35e853080f719cc045867d004e02840af890b0e3e0cb435e81fd0902125410b968d174a007c0b78295045e01ecb4581f50497487cb0841f583ea34ca052c67d0ce6022c35e80a1004e1204485807d1d4e092c00884c121ea2e94b4d83f0811719f433c84970cfa1c64045807d004e028424089ed0a05022e33e87b10e26009c050848113da2e9438c81fd0a2219cc33c8a6b092e022c220862f0b110286013867d0f62023405087132cea1b6c1c240a18cfa19cc05084410296009c28887b1006a19e433180a525b617044f482ef13c228ec1818a0a814b19cc3d887210d7a02840a5867d0902242c383834f02aa150427894c50d82029433789da814b00d433c942304e502860a581fd004e144433e867309021ec401a867908c609ec14c92db014a0a54050429993d2242c4f0836e84f7009c01a867908c619f414c897d011a052c3d8836283fb009c33e87b1006a19e4293846303fa052c046829912fa09ec1b1c4cf14d509ee0fe8027006a19e433e814b0a221ec4339866304f64b6c4f482ef13c21d6c5208303907e377c2fd892284f719cc0138527090209ea14ccb390ce619f42408947218653144f6890b279229620fec6790cfa149c29980270ce612040fe89ed02be09ee485824b806a19e4231824b0a2e1322125c0350cf2118c14c8a5904e6004c75341fd8cfa009c5d2801f006a19e42938463092a215414a8da9086a07f4362892326ee179cb6a932d191d07f633e80270f6219e438c8a6b00fa43d2045c3692c59009e013808b02d619cc2298495087e144401a8679006607f448587070496448487a80ef13e2130c139825906c201e41e78f430f0609ec27b8b4517320dfc5b8427ba8060d8a125c6c503fb022c1a987b10cfa48e4019867301de0f341f14027811605ac3398453087e1ec401a867916720d4c0468ff91f8a0124153834f02ae29742f3805f1326189c019824b01de194c4f981fd0c5e) (ReplayFast.packedGroup 6 0x1dfc75882e12a560a441ab44718d16003c0ed83871342052467886d70ae2064422682a7099235f42c884711711132653784b10d3e132429388c08b530524345800f258a2e242c88d7d12ca0f445ec85a90e7e35b22d4c149258a03e444a85888b271a2c0078d8911a622f442787a318064ae4300859318b51646345800f0a56169c62d8591061f0c3c67845a78a560f0a2c8c1690a56003c3d1868b03b6169c2c8878c8b4f003c3d18e3d116e168646b87a88b23003c74c84a1248e16422c9c2911a71164620f81810ae216440e4836a8b2301a414882530b110c3e1488c03061e34e2238c55b08e1160e32193948adf00cc865856f0a4e0f249638a608adf15bc865848f0b0605943d180e70af6442c95d8705114a505c5da4583806630722b7d0cb091e039c0b287970e7a160c5908b170ade164488587470e0a22942049417161d16460b2873d12b2442c00d89ac8b0705942c18381105a16bc2c5c47d17d5160e247838117e115be1c0847d163515b6385910a8ac72eec1c08b108aab12844b7454597be2c641bb8bbc8037006c311426580360992254c01b0951112600d8448891b006c24640c38036030a007c01b001d02f600d80bc81d7006c07540918036024229cc01b115d14ce00d86708a63006c2d441658036059228dc01b0fe90bae00d82ea8a23006c3e14503803629a209dc01b02750f7e00d83de89e3006c29c442f803610ba267c01b0b050b4600d82d088db006c23644c3803615121a6c01b069912d600d8a4c8957006c25a449580361bd20e5c01b0395082600d82088923006c4d3448b80361982243c01b1495120600d8e2c88d3006c695446180361c52223c01b0bb510f600d8a308853006c3b944138036560a1fec01b13910fce00d8f1a84ef006c13b43b580360ed21f8c01b2c450fbe00d961c879f006c78f43cd803656121d7c01b2b0d0e6600d959e870b006c50c436f8036458a1b5c01b08d10da600d87bc86c7006c5a5432b80363202194c01b10510c8e00d8c8c8643006c693431f8036312a18ec01b18650c4e00d8cb48617006c6a0430780363652181c01b17390bb600d8cfe858b006c30242b7803617c2159c01b0b710a6e00d848a8533006c5bb4295803632fa146c01b19cd09ee00d8d5e84b7006c665424b8036356211ec01b1a2508ee00d8d528467006c63942158036104a0ffc01b07f907f600d8cd283eb006c63641e780362cd20dac01b171d05fe00d8db482ef006c6dd4173803634120b7c01b1371054e00d89bc8247006c6a540e380362e8a058c01b1ac1029600d8dbc8147006c6cd40a1803634a2049c01b1b81020e00d8cc480f71b1cae187af0d1e17ba036ce670f5e0d2c3c8403b80360eba01cc01b223500de18a82c4805f03542ac802e806b1b2c17f402f803600dc2a781910ebe1adc36385eb163a00d4131803300720d5c01d82b7088a00ba01dc01b2762269a01cc0370a9e06443af80b70d6e1b1c9f48b1d006a0a443d786870a360e9493e842d0c0e291c2f280390046256a01cc42d018a01b4016403782be00d6131854f032209ac01a892b0ab20f249f48037006602144978f832b6e4ee40dd83da806f006c2a781910ab24fa44a280b70d6e1b1c01a83c9125603141318033010a1e3c00b81571f061324adb812d025200dc8b18289004100de9f487af0b4e175430383e90bdd00d600d854f032200cc92b80e5089a17dc02f801b128a156436386b7163a17bc3d789a6805f1f6430c85aa804f2da40ac401f8b6249741e3401b892219f401b829b092a006c05280e7125600ec2298481006a007c0138073005e08ec99e8267007215bc2bd9435222213f41ec85b5173500ee01a801b004e1254240829b12560294073803700e600bc11d933d0ade00e42be857b222213f429384c909622e6a01cc267116e1f8c9528255101900d601a801f02be00be0a5802e806b020c216829b00f6051c00f8039105e052c01a801b004e08ec2298093064600ec41f8f6b194a591a049c07b01260a541464093806a01ec33f801b19f60a5403185411fa901ee03d8027006a0a6c11d8453174900e60a986eb09e6007c1834035803600dc00f814b006a19e433182950cda0acc0498ff90076282c51d836f046600e44658a54812700dc14a801b003e19b4159814b006a19e4231893904e501ee00f823c80770a6c8854037803e057a017c01f0b8211042ec402b88c2586a00fc035003601f433c827304920a5414d842d005619fc229843f0ce6020c1e683cf005e18bc9c3825900761e3c00f82ff06c20ae44f7845c803f00ac1e68027003e0a6c2298481092a10b4073832d006a1a7c2618a33012600dc03d90170625024e5ca8eaf173653f4214402f8ce6006c03e867f003e26340158295006a19e41398453010610fc017869f0986028428f873101250286216864f01464b540da808d02fd024e0158295006a006c03e867904e6114c041867d087e1204013829b085a0cb424a851f284607fc36880a101262ce404540a181ce3abc2c38b9a812758b4885402f803e006c17f948d08b900ae14d8035003601f4017802b0cf219f433f86732896024c13982ff04b60d842b687e8812719cc33f8027003e006c01582ff2bce1212045ca3f1409020e495801a807712541968bfd004e23e424080e7003e05cc42a82ed052a))))) (q (q (q (ReplayFast.packedGroup 6 0x60c90f88bb066e056401980dd07022ee434c8b1081bb05640198bca80eb01d406e41538dae0ce4380411f810606c44848c2f0b4e32ea056c2910305020e0d8821302b205c40c182b302ca0a4418e80df0cb202b40fe892f06960cac0419685062611f40074083836205c40c182b3042605641488165015a07f4497834b0a660cac196842d06c61e7c0ed81911046209c41b88b9286615ec71e82950a4e054404140ad8362084c0ac8165056605c40c18291063a037c32c800f085a0d8c3cf81db02de054c297940f06f648f445888b7117a0c8c05780ad253e22743f1810100ea08c4a44808302d24e6caf28195023e1f2423e881d12c60c4a118c31d0492237423e8312842705c4134818282e306c43d3839d0566084c0fe838106c6077c288874902e24cbc4ff938f01560364293923c8427084c0ac81b1046222f4427860102c908c60ac87a70566076c284857b08d213f42938149001e4c2c118809b06c508c671e80830e6a0f2429b4213873a00cc0fe83810a221a641b1420981c21e8c2e141c589fa54c20dec4ff06c64dec5a141b1837a060c0d88bc5017600cc11a9120837b09a412d88e7178a06f40d88159052230c432480df2ac6236c46887e5253e51720dec8e703a610b45a441b1978a06c410481c48363239c12d818303b206f443081b0837b071412d88e7037a2f14109820984b6239c148835506960824618421383060dbc3d281d912c2293c6598217112a10b45b241bd995206f4473420998fe20840ac41c7ad020e7a0e2c15f004a126425f8df521ad06f603c8bc4836311f4659418980ba057a0a5c4b1081606f428f4025804a052a0b1c47507ed04960e286c8822304944a1854125ee04946b181111ab6250c5bc852f075a09ec9c493871a86107c46141258222356c39b83ad04f6151c0928b79279e152c6a1841f01c24dec44387e701fe4a940558073231d0496495812502fa321a0a8d3e92791049613d81111ab61e8c39b83ad0a4a3c3c666841f1a86038432382ab26f621f4441896911a231345e484b11a2a35341c781670362137c3d48150823b4d0c5bc411184f611fc6a18647075a4d0c5bc81d30a9e358c3cb80e1091e34dc0cc8634821b192406f8393038e0432081c6490be901761fc8499008250c442e880b257a021a020c025010e126402083f9282643642d883c510ba1fc43ee83db04623f2a012c3f92826017401282131bf21264a3180b7059a0474429882b010e02dc9e5826b135620f40c484c11fc63fa40928ff4804b09ac02e85c71bf2504c0b186ef0426095480780250412496404280d107b215743369317144e55349dc89bb21c208a408881eb0ac21ddc4eb8439002e222426093e90972569c377856d06823f1c8f7864b1d71011e35d85aa804b01746fc810303d244bc023900f139e0f64342826b04c202a42ef8441004a3bfa081c1630dde01cc1c28267091e4cf4269847d0dde040a12ad46300b9084e67e805c82c7017467e805d008e518435d805d1bf20f64023900f04d6084c13081e9139e02a4949829102c602dc2e38255121e28ba12ac4390b55084e02e804728c209ac2e38df9282603441ec82130cda4c1498b954d0a924ee4870832725ee11049f4421380ba37e41ec8085008e518413585c70bbe504c109935f136e1a3481e85990bba438412a86cb091e0da4256873b24d236a40164255936a0172109c05d1bf2011c80794610b8e0dbc0e586bb0191047631c93cb2676021a013c6ef0066009a081c25517a50176130826b0bbe011ca0983f9010a05b4081811d00ba084a013c0ef04d2009a02ec9450bbe01f4023838904d603bc02e82dd214e414c46f906485bb0b7490d917b072e3fba109c0470bbe09aca098085020604744a2816d05f6084c89781e901dd084e13585df0426005a2dccc7509d225ac6df42eb85d62f2a109c4d107b2403c22080a8823b09acaf384cd05821d94ad58e1f291a047410983d9201e1e1482d41038bbe02140239489049e19ec9b6836d0efe1dd43c087330206084c3f4931f0b55040e02385df010a579c2dc801704d64e0452e858f275a040c967844109a116e603e8e350ee2121a16ec2dd243516d692a847f0dc5164e12b89288b2311fc281456b83ba360c1708d390ad6164cb3f859119e1164e1708d390ad636241a08c028ad70b8469c868b001e33d46b681dd08fe360a187c27506dd0b860ee95191b050776345856b00e6003c170896b18b6077418742e18ad60b842b881910a4e164c2da88550b7216a428c83d925b654722dcc56b00e60774678868b015603f43f1884b0b7207a469c8591264516e62b58593008a21940ae45b58b26149c528459383ba33c4170835506a6164c34c933e8ad70774678856b0a4e057c5f3859385c20d4c65785270ae2215429185931ae916a626484628b270b84345800f065a0d5469c932319ea21246b68837271236ac68f456b85c2057c19683550ad5164619a8c0283bb0b841a781dd02bd1326218836a83bb0b8445980e50ae20644170814b03ba22cc238c9cb06dd07761a786e103ba28e2170cd8905c2164c4d09247096235f42c8842d17110b866c48cf105c20ce460142e199e236242b881910d16003c0ed8c0310422d741c38c5b134205242d480730296499caaa8d6d0cbe03cc37393e308e24ffc23d848d0eee) (ReplayFast.packedGroup 6 0x15347d2418d891e2d747d08f59031a4d0c0f5944916da13ec5b841c38d7207ec69b95551a59062e167829d0a5a124a08cce9d06dd011eac9804680c35a4c22d8364808f123c0f58b5d02323f241538ff900be01841b785930a9a4c1c023848f1ff20dbc7e4805f0b260124153845503d64d0c04680250a9e15fc2658779145e283c12980ef2a52553c17f40478a9e13142e281c30afe23ec51780468233123c08c818a827311340fe411996ba009486f9087007e43948e481eb011a0dbc13a823501062324a2c8801101248a43f78139001a0464a6f915f210a450a11acb5d210e009417390de8317123c5ae802521be07ac9a180cf093220fc072900702ba421c0a382e516a608d40c591c908b2470a11ac36f050609d4118d2af228506f624781bd047614ecb498b5d04f611fc18582b7019e003c03c839b024613ec1e98fa1298a474a0dec48f2b262d7413d854f01624d0c14c852d03d6141415b80cf001e01e42a684671f4a11fc27d8b39024607f4b3682a729de1134872859927b503761c180830d8a1fa2067c0cf17e2123c0de40cf819e149c06e8bf70a5e14a458b939117dd0376067852701ba4f9458b42238fd2020a0ddc0d70375084e1dd85ab0452330a067c165105a033c9a288b711ae06f423e91b917d503762b88191037a033c377882d02ca14ac5f783c9005e11f47aa8beb083e0aac06e8e02837b084c04180cf02ca20b45f481bd17ee153c5f884fd03b610ac1719668842706f44958bf6839f439431841bd837a073c5f6816517d2033c23f946917d5073e0b281bd105a033c23f8beb039e07f62a69446837b2fc40b280cf0dde2fa427e882d03b61cf421788b711ae59a43a18666819f18d40de81fd019e00cc039842d2d9229820fec1fd032e2c5a0fec58b0c6a06f40b2882d0b5e126c5fb41bd97e2123c31a8bf103d61642067c82d0c6a00cc5fb8165019e5a6c250876f09622fba067cbe9105a18d40198bf702ca1e8c2b88bed09ee228473282af116a22c45f581a901be224444e8bad019e0f449cf88b3179d033e0e4846d083e033c5f741bb8ab6259a0d8c8712975065636280828217042c0b04183a7c60daa09bc2f7026e020a0b7c2fd2406020a0b0c2ff010505661348b5c82a3197c0798424827f436c1808082823f1cbc63440959256020e04180952a32060a056c24f25a9025604a848f010502560568095073a020c9a1881a815b0254041854f1795025604a81d9010602b405d8335023e1e9423f811f010659fc04a8c7b140e31f208fc0832cfe0caa056c0832b2602540ec80830a9e05644199343109a1f94056855f08fe32e41c08b42815b0e74041847f0969025604a95930105025605680951906020a056c8a902b20acc48b80ad06b61fb2056c291012b02540c184ff0106153c1c0895c812b4d0c041c0ad023e02540d880832be202ec4544083810602540d8842d09fe02b41c0895d023e05640c885e909fa247c06e82cb0a560dcc90f897f065a1c145e440dd8a860542041c0950106047c0ac80ad036210b427f81d70fda192406e40ad823e056404a842d09fe06c404187a3030605844ae85f3059638f445b88d7015a04fa0b0c11f02b206c404a842d09fe020ca0788b711ae0a4409fd5630fd9047e04a842d09fe00cc4ae82690702060a06ec9491151025604a836f010604fc13481590c9206c40ed8abb01ba24bc1a590e3085a05bc0b0811e82df2c444108b3a82c3156406e411f81ba17cc0f487af012a10b4497834b148e0cb40d881db04d205640c895c30ebe2c74395869f0d8e02dcaee89e3023d0376134815901ba02542ae82ea827f025406e8c3704d205643d781b103b6020c0c8892f065a10ac0e68c2b185e12cc98f81038ab225149f486c70c0d037604a81b1010603745d4826902b210b4594852f244a30b4081855d1849040e04a81b1066211f461540dd885a040c04186490362076c3d18b112cc603749c541038362040c04140dd810606c445c87e5110a4d14a0789270a4e261405580dc812b0a4404a40dd832203744b38b4081bb107c21881bc812b020c0c180dd0a4e06c40ed87a302de02540c083810a5600cc0b08cc9027e07745038cb92712088a09fc0dd036214ac04183811992149c23e8cb919ea11f41968335138e32140a39305116604fc1148435086e05740d984b6812b05bc01980dd012a10b4acd4095830605bc04180dd0a4e06c43d1894302c22d3c2918b45012a0cd459d9305027e107c21888ad1685025604180dd0362076c4a9889b109a212c5a087e5110a235c23e8b43037a4a9461a893100ee02520b7c1b103b603740c1808302b205bc9f685270f4606443af869f104a2c442958bc329b20f720b7c42d02b2020c0c180dd0362076c3d181610176165c412817927ae1d042b5847d197105862b18bca81bb020c0d89345117a213c0b082910306254c19680dd0176034453040dd8362020c1488183268a22f442780dd02c2254c196816f02e2505c0d98cc682e34b6c05b8ac282df060c206822282c306c40419345117a213c0c8802f02de0a440c18953006602ec9f583dd04a62f24139802502c105be0d88083268a22f4427832d12a602b209aca29026a2b7206ec29101ba06c40b78c850306487c01981ba82df03742168b3b070202b206ec1b101064d1445e884f0522)) (q (ReplayFast.packedGroup 6 0x4b5419681cd281e22c444e88b511da021c29783fb244a11f469d40878a5e0a4c04395e509424b643348fec810f0a7403bd22508fa34f201ec15300e6064c14c8077010600f41c180b0807b054c039815f005e01dc00f815300e6064c14c804704f60e6412582b703220d5c2ac896708fa063420f861106160f4421d84f90246021c01e418d84f6033c03b8083067e011c12582b703b6130c0e69401024501de0a9807303260a6413d815f065a0d1c03e828d00ee24ac0584077808e0e6412582b70322033c297837b281e08f445a883711da01dc055827302fb094c1b740778dae01dc3da923d0356228c1884153803e011c12582b704f6054c09184f911a622dc3f1817d05321a5c0b6417d84f6011c12582b702a6048c27c88d3116a23b436a801f02fa0cb479b869f031a020c37e80b1079247920c6c2b709f2234c45a88ed065a3cdc34f8891068e0a3427284a11fd905f60678189070a0cfc041815f004a078c11e837b2bf202c20a9c01f008e09ec1cc824b019e05240a9818924c20e1419f82990dd658dc9ce808319f60c2c15f803c82a7007c023827b0732092c15b81db032e0a6423e83c9010e0c2c952803d0fc60d5c45b8c0f281e02c2054c29712f5021e0b38169047a287c11d403d856e03849ce9401248e08ec1e884a11c7a14ac50d88b0803f011c06780a9010e020c00f8399067e00f41258a0d14220b1c699842d0aa601e45038d3f02a6085c1228813102223c446a811d823a199a0a9c04709522d9201ec01f0152021c04180cf007a076c19f81cd2b7a288c21586d107a24ffc091403d96ba02a40438083003e00f429381db019e0cfc0e680471a5e054c26493c909621fea0a9c0471a624d3c295802f27d62db208ec33f0cd61e543b686430c8a108437d403d83b6033c19f8047073215ec45a88b710d6204447687e311ae047401e8153001e27dc4fc8b310f2a1db43218645084223020a9c07909fa101a08ec1db008e0e642bd88b711ae0644067866723ee003c1b7885105a100f60ed8075067e07340a980fd048a0404952803d01be0474ade8a2306621b4c1f2880f0449054e03c8077023b003c598879509c5007e69b80a9010e020c0238d5b019e076c13d87a3140e01e4b318c4d1a86197c079801f03be035c9f6932f0fed007e6a181111aaa09ec3d18b79253638f467b877b0c0622d4057876b0c8621ac49f841f08f60f441c1801f0805021e0548047019e10b407380871ab609ec0888d3716f21e8cb318a071aaa4a6c03c8c4d1a8638f449d8cf70ef6180c32f80f3116a036c057876b10d624fc20f8e8108f648ac1e88853078e100a043c047085a039c0548b5d019e04740078d3316da05f4ac781490966054c66f8bd110423104043807d06d6011c0c886e701e606345ec95290bad06360798047032212a42c985ab0b12383476a8034810f05240af8087004a499c1ed867482a70d1c0a9417d801e0e1c1c580f11881054e007958f273a54ec9238d311a121284718411d808e0e6421680e701520644067811d04962dd4b318a07189234fc0a983d102fa0d1c43d8d11031a13ec1e09523018e057a0c6c24b00f21014434886f10da21ac420888f102a1f9c47888d5020203f4a8786670f5206ac3b6870109ce352492c95230542085c1ae8805048505f60238bd9095224acad34153808e0474067842d01ce02a41cc824b140e34fcb318c4901e6197c5ba8079059a2d740c881c9083e132424682d11aa210cc0be8ce52c2e054c27d8b61231a0f04012815724f2196ca94878a82a71b5c03c81530c1623cc47a88f10fca211440a88d701fa4e6c12385832a1d05f60c8954d10f6084c1b48eaf0e763e944ef80252a55047605480cf008e0e642168a2306620f4408e828d053205f418f818b81be19620bec36b10f611b40e4823d0476107ca17411d808e2d740678a2307a213f403c88d3116a21ac20383bd06d6039c1668191055e2aecb3480d90c821a7c23d84c908821d7c7e38fa5004a4d5205fcaf3026d02a65ae83ad015210b405f40c7804a039423840bf856e011c1fa86b909fa064406780e72a6622d445888b711da227446b81531cae127c3d5887b13d6031c9e6869f0ebe150c29380bf0539031e3b68aba817f0d1caa680470322033c06388192766107c1af8769225a089c11485ab077617247e493b681530eb435c804707ea0adc0678083067e10b4073842a808f4d0c0de848f0a9e02a4293969326061e4c02386b90ad62db469b852d1a6211fc1cd8d2d1a5e191c45691b90daa107c4689387041a3422023c0a90a4e5a4c9a18047037a153c067807903160eb41cd83fb28d216d2054d593008e033c0548079075a123c5ae81eb00e6153423380bf08fe13ec200968d07f6470cb16816b253902a69a18047091e153c067959316ba43d40f58073059a057c03e93b125aa1534108962b26aa256c061843f08ae02a2023d593008e047424780471a6e06f41d6854f1ac61e5c06781d3140e11fc6a14047891e06f4023847f0385011e0c68047077a123c59c817d142e04e4872839b0a9a07f432a846282fb0ef42479343011a2ce401281bd0f3a2d742a780cf0a9a3bfc23f94c5241a37d450a82cd067e214c07792a724520d640be93872496022c502841f084609d412980d925ca22ac8a584fb1a7506362478b5d031a) (q (ReplayFast.packedGroup 6 0x218c42f887510a600f41da8047085a039c0188fc70af222dc46b808702a60dbc1df91bb079212320a9c19108a6116c22083bf236246fc74594e72005052e1f085cf0a7904ce0608047085a039c01e83b5019e00c47e3857901b622c443e81912502050409991d123aa114c22d861d088246ac80691cf0362539a099c0cf007a011c21680e701b605041da80311f8e15e4458887d2502030495c889d026634b45b68c412bca12849c28895270504ce1b7803d008e10b407380db076a00c47e38579116221f494080c1113a11f45b795e5094204cc2168b6f003e033c208840f21723b640e581bf07065944a0b93730105030606d803d076a011c21680e700623f1c2bc88b110fa033c06092810282351423e81dc818300f4060842d16f60ed402380e700623f1c2bc88b701b6235c91283d1076a35140e4841f0f5224fa0a0c0791c5d0476018842d0476036c01e8fc7244a34f206dc42d092600f41da804701ce00c47e385791162227414e82cf2bca128400f89f10d8a1172066c07901f902d601e83b50aea22dc3f188b510d6033c05a82b7016201e439192a502020c2c06c81a901be1e3418f841f0cbe11ec1e88404816b00f41da8575116e235c458889d019e395c3338cef0c8e03344928921059e02d43d586e3010e1f549158db91d16142c9d984a1094620641fd84ed1129033667786430c8e15d445b88d70f5222d44358079055e101c0d480db0f1a4f5491d94ba810f187c3334031807a033c0438031019a250c03c81db076a003c2be92b9188207745b6837b29b23422066c047007a0adc167842d01ce124c67786470dc64f7c1bd88188063021c03980cd0062064c249411380fa020a018c087007a0334018807303260a640dc80e103790336018803d019a02c416781b901c2054a066c36f007a00c406693d9022503360c08140806300c41b740c1876a02c41678c4f257259c2018c03d076a047404381410062141423e80cd053203045b740cd819a02c41bd94d90479033608e814108fa00f406689791a89033623e803d028214bc91280cc828300f415b8493145611f437186470ef504760438073032503060ed8647281252a44458608810f00f41da811d15f2021c060847d0615030601e811d2ce222dc3f180fd01560304043845f076a2be40de4087807a0ed408e81db018215f445a88b710d61f8c07e80ab02822db404384068283047401e83b503b615f445b87e301fa02ac22f411d8182250c24940c1807a0ed4023855301820adc1678a21116e235c08e86b927a6395c1e8846d0f55047601e80c1059e288445b88d7056e11f453886e2818300f41da8af9008e154c2be88b70fc6040406f80c11a8a313c218847d039215ac1e893d28183011c2a9803d076a15f445b87e30202037c57c80c1023a11f4621411d876a2be4089c18108fa0332088c50101050336a6c9650818300f4297801f076a011c2a9857d116e1f8c08080df15f202a41b585530afa22dc3f181010356036445a889108620ec41e893d3001e33bc3b684e71a5e15040a540a98c822cc4185865f063d021e02383bd032215042d4403d808e007c0198d5d007a06048948047019e00f42a983f5010e34cc125801f006635743cb8a071a7e598c624865f01e6026e36283532d92225c38c4087808e007c04d801f0152021c04140a9815200f4023847d1a7e092c323855307ea486446d87e512da4a92054c047049611f469f803d07ea007c067832d069e02a436f969b12fa12841e8928110fe227caf293c91aa102a6672839107ea092c3cb8d3f01c2191c2a98d4907da05040898d1101524ad441c40a98722092c3cb8d3f0c8e03349fc8c490542087c3a890b08137126c6ae40878a02106cb64403d808e0b1a00fc03d003e011c0438d5b0136358c0888d550a520eb4912847d1a85026e0438111007a011c6ad83ad003e06449f6929b0ab211f41048d42810f021c0238399007a033c00f81910792303c2ac8083067e02a423e809b01ce04740e680c107924c7c39a853681830fec0608d3a823b011c0738191003e11f401e80cf073202a41e4811d0c8e030431084930a560a7208ecd3d16de27f45008e3d116a22dc47688d7023903064568973083e02ac7aa40a98ab2007c01e804703220fd4017896708fa107c4568d3e810f00f400f8047010e01cc054847d038502a601e801f010e01cc05482cf09a6054a054c0cf007a011c060801f010e022404280a91d5e0e64073857b116e235c458889d116a23b41e480250f2a46e420d91bd09f2104423e8d3d1a762dbc2aa95e48183007c043808501120094039803d019e011c0bd83f9079211f42a08989038607ec22f9201018107ee073821109a6351469d8b6f0a5e07ea108ca2b07f607ee27c81cd067e43c20e1c3f5085a34fc0739554810f011c1cc803d003e064404383f5085a039c0e1852708fa0f2469f80e1237222b446d841f0fca0bca0e1c047010e10b400f83c922420b340af807d03861504268807126a9070e02380871aba35443918399007a007c0af834719ca0e4436b821f0c8e11f469f4087807a007c02380870326039c249815f25aa0cb40e68b7105263abc91281bd88fa2dba043c047007a007c04382cf0aa606040af92d5065a07346a782931d5e0636912815388fa3512043c0470aa60e6401e801f02be) (ReplayFast.packedGroup 6 0xa445da4093865a0012048c0bf027d021e0b28bd505221b5c5d786f929e6558a03bc32d00eb0fe4002401f885a021c03a801f00ee024c018809106fa020a049c0b3173d01de043803100ea01dc31a81910966024404180bb04420df4ac4802f01c60a2c5e48a5f094e06cc0df86412cda49240e54091806218d449592f729b221ec5cd8091243e2d4c19a83811a0d02465cf83811b7d021e1488075803e0dbc216863500ea021c0bb8233042a038c03c81d301be04043ef87e3253e22dc2bd84950ece24bc483834b043205ca043c0750c6a021c4cb8c6f0d7e2e7c1c9864900f2074c2fc8101033234043ef87630f2e36fc04d889d0d7e074c0b4850d034e128426c92471b4d021e3d184f7010e11ac59b81db2cc5021e0c883f90ef6192437b851518ce01e425981490dce021c2dc800506a202d2043c7af020501d631a807502ee038c295852f02fe17cc049407580ea1e8c2b9808708d6598c59b40878f46149c295852f010e598c048408789d201ee19995c280eb149c0c8899718de1afc5cf864903a606643cb8dbf0d0e348c1bb8094803f18d41fc8b5d003e0dbc03a842d010e01ec31a807501521dec0eb85770ed6190432486f71162145444e807902820abc1e880d908f60ec420f88e918d502a631a807507f2265c63786bf0c9201e40e9819902024bf43b187970fc21f7c6df886b253e227420388fd0b620dac23296e3118a48ac74988e9013717cc6d8407b80ea021c0c88527030e063c04d899718de1afc97e80ff00f21d1c3f087df1b7e21ac94f875f080a0a041e8821700f5026e295852f19de1924048cc750be631aa043c46b166e0e2c5cf4075832205dc119821501be01e40ed81010fc622dc21785770f5e149c3ae872d02fe14ac9f680e2803f18d400f8177052200c4af880bb066a21cc0b980e310f60dcc190401f87f201dc13a8075003e0a440c1863500620cd405d805310e60644043933d294a40a2043c2170c6a0fe45ae9533116a22dc40887e311ae031c3338087084e529451b408780f2033412192af1ee901d61fc80770c6a01d41418b5d04c2591a03bc29100621cdc0ec86be80eb0a441418287050a18d401881190f4a0e8caf884a702f2348c424884d0d7e190c1ba837110221f9403c8247272a033200fc63500ea0a4400f40758f4a0e8caf8886110921afc6cb881100f24e5c9f140478eaa461a01ec32d219500c606d8075006200f400f8047032201dc04d80910d821b1435986570106021c6ab80b112fa290c219862f06f2343a043c01f013602443628083019e00f40188075010e036c03b80a909ee10b47e380dd09425a6c070838316e102a600f809b01221b140418077007a01d40ee8383085a2db204dc04700ee0daa048c07701b6021c03a803d003e033c0548453012203ac26581b703be026c2508fc7010603746ab838316e502a6232807701b600f404381db00ea0ed400f80cf09a21334293855b094215ec06e8d571a6208ec5b98079257224ec05480d9018103760ed83b50af622dc46b87e31162227406e81dd2bca2db206ec079020206a407440b19a6213dc6a3407781b600f40438075008e03740588077047502c6023807501b602c406ec1971d5d02c601e808700ea03740c680b081bb00f404381db00ea0ed42bd88b70fc6036c00f8047032211f406e830b254a01cc0c996c9016a0a6206ec72303b615ec458889d07924894079841f03762dbc74c84a12d360372079d39b27662dbc34c8d0a81d34d5c28687a90161036e4a1801f0a4600f40438075076a00c4023819101b60a645b884f716da11f45b780e9083e22b2074c29908fa2dbc2a08967015625ca06dc01f0a46021c03a8031007a011c06d847d27be03849c184f706f63432070cd4f09ee15aa06dc5410a46076c1da819101b602c46a78d4509ee03840ee80e9083e259c9c380ab1a2e12bc1c7816709ba082a074c0b1076a22b206dc5410a46076ca0788b1116e21f43f180db06f6048c185823d09ee4a949c3956f001e01cc20f8435079250144ab8ce281b7503c29785410a464ae49128d3b188613dc69683c9258e020c1bc8d0b0e721d449c394432ade4f449bb812f086a005c4598957275d021e03a8031007a007c02382b7010e0a7406d86b9128611f40738a2b0dc6191c31040db89ee036c25883fa810f021c2168492810f01d41678723056e00c401e801f1d32128406d80870d71036e27b80da810f00f403a82cf008e154ca1d88b110fa1c8c1da82b71d32128445c8031003e11f43718647010e036eb4d83fa810f135426b846f035a03a203ac033003d00c60238031003e1af40c891e5092e10fc0f9813a8063011c00f803d006210b40738075010e34f41da8fc70af208ec95c8c470cbe03cc6ab8b730183026c05a408780ea119408e4075807a0ed4216801f01b601d40588299010e0c2c57c80732d9202d61c18082810f01d4058803d076a011c21680e700623f1c2bc88b1113a0a64af284a12736107c06d837b047a22dc3f1847d019e003c03c810101be0c7c0e49385112901d606d803d085a00c47e392250266030406d803d076a011c21680e700623f1c2bc88b711ae1f8c458889d116a21ac0678075019a199c03c840725ae02d44298c63273501d61e8803d076a011c21680e700623f1c2bc88b70fc6033c06d80750296)))) (q (q (ReplayFast.packedGroup 6 0x74597838318b500761e484d11fda1f5c6e28541004a51249d892df10ad004e1b780a306a20d2c0f48013017e56849438023003a03d423e836f06a207a40694013817a1a7c1b79519016a028c01c8001074e0d2c1a881e9004a09ac75394490022004c0608c590c66003c62a8c512cd1030601292df083a11f44a68721188a1bb205fc36f016a028c1a88991010502f605a836f01460d4404181e902d60f2405cc0d3132102d605b804f06de028c1a88083069602d40128dc4816b028c01c83fd016e013c1b781e9276203e44fd40a381460dbc0af80b3804a07a4949912f000a005c902809081470dbc0a381e902b9026e00b815e812b09a41b74079a6221bc2027c415016e01e4027813e80f30254027851900f2020c04d81f32189026e229807916ba1c442df921703e60d0c265814d1fa6145ca65407996ba1c243888079009e115c019834901d6026a04acb5d0a325b2404a409ba1ca0bfc139836f04a62394a468918812b02542b5807901060dfc018409596ba246c2a7803903e6123203cc5bf016e01e2027c0b7009e117415685bf071201e408583f1025e121a03cc30916ba18dc43340779fba13c42238d5a80970a44463402987e209842de828e8003007c02585d100ee012c000801f2686153c1fc8b5d0052088203bc01f07f2012c09c802500024d0c2a7821b06de00c4af08253039e09ca025c04b00620dbc000801f03d64d0c2a783f900ee4394af0822104a605d403e827300f2031c0228a0f0ef2544203cc04b00ee007c2a793430002088403e90e506de00c4af0825304e60fe403484570b2901de025803106de000400f81eb26860fe4983815f201e05147e4854f2bc253642a689948097546400f4029942e02a42e84001803e546400f934306de00c4014807700f20004449967d08fe2c6a000c07907f22d7400f802900620d041b780770f420e349a1854f00960dd41bf8083012a27ac129887b29b2122428e86d70e46026c0d0819f01461bec00088eb0c8e20d41d483d72859028e39186d70d3e1a943a286a105fe0a84a6d883b107220dc422881303ca4d5c28782470c8a23fc0f6905281371b5c01883410f420e3452795f5042e211c44a80a70c8e11ca04ac3410f420764412874302f1012e01883410f420dbc0f593430a9e0bd40ec967d24fe293c4128817123a05e45c884fb042e1a7c05580d90c364f8c05e8b990ca60e6c025868480f3007c1b7802900ee00c43d093430a9e07541c0837d00f20d045278279042e2124426884b10221f9446b8247237202544f588950ea502563d08667104a09b4066407980620e042a784ef2cfa11fc604407780621e849a1854f02ca14e41a083a3149e213410b87e500ee157c03c81b50702028a03cc031112a0fca03bd3430a9e01da014c031003e4d0c2a7802902ca01e403bc1ff07020a6a014c031003e4d0c2a783f916ba25b4196802900ee0ffc23f809508e646e4323886111b6068ca8f409585ea440c3a9407780e64d0c03b81fd0a9e0fe423f8a1d13e25a3403e90b880ef00c4196934311021ab41d5946908fe0ea2014c073006201e467a927f09f611fc2e88c04803f007c03a803100ee0d049eb801f00ea10b4073836f00ee00a434f8031068220cc4268845109223b40c8809501360b1429a8861073e1c3c2a8889509da1284258853f2bca251416a409b84a600c40738341106621343f288491022064403c80cd19a2091a04ac031012a14d41b9881e812b1a7c01880e7068220cc42687e5109220dc4088399032201e4066891d048e293c0d5821716ca5aecaf488070e7a0784467912d19b20b6ca6d402980620d04419884d0fca0e64aea8587026213f4368876d012a252401883f9058a118403c855f096600a45278307042e22544c7409592920bb203bc07500620dbc21680e7003e059403b8087067a020c04a876d0de633bc04d40958062039c0b28087067a020c04a809b9d5221eca68409589fa4f32043c49d0b0d01de03a8031085a007c04380950106014c03b4095810e059403a803106de10b400f8095221653640f8809b07021d0c0e28b20813700c460e904327ad0256043807506de10b443d910a810f1a7c0c8894480ef059404180b30d1101d604d848100ee07a4216801f03220fe45ae8075074e0d2c1a88083012a02e434f80b5010e2fec07c80d3004a264205cc08305ae453c7338790816b059427e842b2cd227344494095a20e13f404a40b388561a9c4e68b2681370fe45ae809b01630014054c02503d20d44041899101a602962c081048137026c0418077085a007c0c880a509fa1e7c054838306ee075c21580b1116a39d2058c81111da1bfc34f82e9048e01e40ff8e67065102a614880a903ce062c14d40a98856068c0ed87f90c9202e465b81c70912085c99c83aa814b007c04d808300ee10b4054815f069602945ab83030522208459940a580ee0fe400f842d0136020c5ae80a900f2057c1a583a703d20e0c05882ed014a0a44523956103e902c600f842d00ee026c04180a903a60e0c3ce966301620a4463840b181060ddc148811f187902a60c882c50a6a0a443ce838306ee1e6416a881f1cce0ee434f858d0dae4124b6f409b87f20d44002409582ca026c36c838b2cd250d404a874126c9026e0b283b70a7a071445a876d0c9223b45048743012b) (q (ReplayFast.packedGroup 6 0x184000944f012209cc04a80d3012502561b7842d04a60f72048c03d2066020a030c05f040200f400c803906aa018435e842d0ca5018602f8107007a020c10080cf1ed1017e01e808305be008c030403d8046017c1a882cd007a024420b8237100248a4208835300f609d4042808907f200c431a816502aa4394196807308fa123c15481a5012a02ac131845b088a205c13884a50fa64fa436c40958122017c0aa8201004601ec1a88089010a0aa4263807584a601d2048c05f06a20d4c2168031004618d40b2832d00e6000458c864d0ba61ab442687e5254a2fe440b847f031e587a02fc091091e017a048c02300be01fc2b7863500e606244398165040211f40488267267a134c5e9409183c601d6495910a80bf080401e805f01224afc011850700e902460f583010f6659fc36183d9225e05c4782809105de279203ac0b509310186283849880bf008c0b2836b00be01849a3826900ea10b404d4061811a008c166820106de22540658001016a069424c405f81820644063403d8402106c4ea8b5d020e00f4030836a807b37a402f844d084a1de43c0834d0601008e01e8107019a008c24c8bab0106033430b802380460254018833b0106140405a40cb9166024204ac02306de03340188095007a0fe40c494130676041c88f82750402032c41f40cda1ca00f41008273019a0d4c00082cd007a080404a85a321ca036c17f80b71dea447c9709087200e110c40440db80460dbc12980cd068e02541789130819b008c1b78157007a080406680db0112021406e83571c8e0c6406f82850f8a274206fc201007a131c06d40dd86de0d3c2638285064a281206dc083004608040328023019a02341b7803d040243942d284e0819f02341a795a10d21033604180cd016e483a066c02304020192011c20103d203341668023019e0c2405c80cf0696033404a82011b89033e066861705be0332011c0cd00460b7c0c44023840202540f480cd06960d541d380cf07f2080c10282cd133a00f41738581016e483c3e690451f8242748538f17038206743499483250e0f14011909906b2214c3e0885f20a6268c1428361211a022c23c83e6819f021404482cd0b0a39dca2b92f924f20a242c7859b140a000c367817b0ace2652066c0c10105032e14191c90462401a060c35100fd02c6000911e812b025420b804f016102fe22a87af019613147ed4095854e115401e820106de09cc1298095089200040544079806227ac1e7967d00f102a620b848d0a9e4d0c2c4409586de115401e820104e60a1c1298031054e0ef424c833b0106105c246808d05ee02d4b3f87b30ef9024e1738a6c807b024c01e818913ea005c08b8095016e098c87283f90152020c88f83510062115c1008ef5210e47248a18b67070206ba054c0a9059a035c049803d00e606240ab8095016e0f24017848f0176331c90780bd88b61a5205dc0e7006202ac214884d0fca03f44f840a98126025405b80a907921f32054c291007a024c0c489f5002e055c054812908fa299a054c3bd097502562c08093007a06244fa801701060bfc0978fec8127024c04a81590151025600280939bd2017c072836f09221de432f836b08b64c0a01ec32d012a00f46f480e500be0b7c041809306de12442c9865d016a1ad449b40b586de00040784093812600f61968201016a02f4018803d068202ec19a8263026e031400b8175056a45e466d40bd83d20cb402281ee816b0254134832d00620cec05a409588362d74022820700c20dac0a8809481671c5c04140af82ca026e5ff856b1632026ca0740ada82e442a053c29100250166148805881370a4495d801280ff1574059407b86de0166216848f0026059403d809b0f46157402c8893164e2c4c0ed82690c6a01fc58a8409071607c450f900080ff1b5c32487a307261c9410f4059891e01ec2ae809b002609a40eb81650f46192421683930c6a016427786d911321b5c06088b1253e083405387fd0e460a7ca44824911ba11f43c34059885a02b40b2864907f2037c05e852f281e0deca9f928512d622c430e80af00b201fc94f87cf2a4e09fa05ec1650f4619241c98bdb0dae02f445888b70b42029a05ec165268a159449a8c1108fa25bc60483d1058502b60eb81650c9202b4483929f11a225c2056c1650f4619241c984ef0db2226436b80c111624a7c10680a704fa1ff4391824929120a7a04dc0130aba30742168b2103d22f540568351252602f4609809b06f62f8204dd2052daa0ae404d40bd82ca1e5c2cf81d301be19243918169021a478c02e929d181502b6216910680f710b4247934700f62c840418377023e2f8203dd347125e0d2c196848f04d2120431a801302ca19242168393017a224c44c81d700f602fc0d585f3053e1b5c0b292b3116a22c441b80a706221c9c15087fd015a4bc203dc5270a5601ea05fc2690c6a226436b84810f5e05940c88955116202fc2f9829e81834acc0b240bf82ca19241c9929f014e09fc38f872704921d6409587fc817b07a421687af125e0d2c523832d002605942478191017a149c1e140bd82ca25a40ed82690c6a1ebcae1875f0e561ca434f86c7016e28a42f795dd07d60f441f493bd180902d69168082814740ec00ed04504723d62009c0b506de028c1a88083007200041d3834b03d210b44ce8013128a) (ReplayFast.packedGroup 6 0x2603e845704e5001e00490e5000e0804006800b016e016a006c2f90011002e041800921ca115400380230402049c01e804902dd00260238009001a01c400382fe801300241fc800d059a447c007800b012a008c1a38cdc801b001c1008083001a01c49bc400f801600241fc8007289e00640158009001e098c00583f9289e01ec1488019068e035c0118cdd0402001c017952b1426442a00cc0070126020a007c02302be003c1a9800b001e080413980c300120fe4166911f000e00ac04a8018805701c417f4019801e008c100800b06a209cc1b78253068e00241fc82cd223e0cb4247819304023bd4018802301ce10a44248847106e3e3c401838d0c6a5254040805500ae0764a1681a7179a059c589400f865a00241008083001e002c139803300320a44129803100d2008c20e837106fe11f41e88d210ffe30fc05040198072003e0418069040209cc0058083001e080c102800907f2008c2c0869f05a61074247847d07a25b0c04a961b12820f14429922b00320a44129803112a256241e680e7003b1e7441240198492001c0099237027a3a2c8b5400f80120fe4a278083000e024c005c3c90013001c100813700120d4c00e82630012002c1668b5d0002447c0078291068a115c04a80f72a0e58a40df84252b920daa007c2cd0002447c131800b01ae0dbc0188001001e2d74196834708ae02545ec815106d6153c2b5838108a233d45be400b865a0d4c1a3835100020dbc00c94b102a1002600e800906aa00cc13180070016020c026800700460804030836f01060134011802b174900260418b5d00110076023820104e600fc01b801d06a60b3488f80c316ba02541a8836f04a601aa00ec04f040209cc01b80c3059a00fc011805f0522094c03589412c3616cc93588090fb6013c1668395003901ae216965280d301c42c04037807e00dc019856b040209cc01c829104a6514201bc037010600fc100827300462d7477a80690522094c0c98ec880d30dbc0418b5d0b02001c011842d06960b4c0348f7f000e200c88b406986de07dc954822e809b013c004403f80020d4c000820104e600fc1488253050e095c026406180e20c347b0840105b10136041803304021604329845f13b900fe01c8000806f013c006402b80d2001c01193050ba22f640c14019801e00c43268cf517f100360418009a41e001e01b80070106024400483a50046003401b804d000e0d2c96a93b112b6266c04e8520801300dc0038083012200dc003800d00120dbc34985c50192098c00c802325460c54a78895f089604ea00cc02312950036003800d001216b40118007001a00241d2812502b500360038083006e013c100800900320dbc13989cb04a613140cd80b107b9002600385810105001e04d8037005609bc02682cd009e008c1b7803104ea098c02382f10b6e0d1c96a93b1089610f4057800d254602ac0f585d11336256c446806b011e166c2e68a0304ba0d6490293030a2600fc0a790a70e860184958820f1e963d4c0048683000d01860a785b71002201c91488cf00c2581c828403f8b6e00fc1078801101248a43f780611b1e046c8a440af8056098c0238347006e008c225843d009e013405792a30a3607ac062895a815f00ac137804705e2008c9d892d50326098c2488781229e0db488540ab809e146a006c0230402061400e961b0b3a00fc47185ff1002202491487ef29be09340068e6c805700ac04dc351008d00ae1668037009e008c100836f008e4394178847104e616dc8ff828504a6083c40388cf068e064c04d854f03d61ac4340910b030a00ac357409b86de080402390e504e6094c1a3802305e2064c1a991ff059a00dc02785b7041e20243f7828708e224ac17882cd006e013c2678485022e363c00e910a80c3094496891e6806f018401b809b0105018601b80b700c2008c100804721ca0d441a392d5276244c4a6c8253282e09cc3bf878109224a8c31484f30fd100de0558083008e01840118291006202bc95180371c8e1a64019837d06fe10745d28b88815f02ac057808301630b9c00ec023003902be03082910156011c0118193015e136c1ab40af8156011c1a780010106513c3e640ab80c2011c872820105e2172c01180a3868e4ec496a82912bce1334160948d019253643098119097a178c115941c812b025411c9122812b008c7c7406180c2020c04a809b816e160204ac04706de0874030808321ca008c1008ef5012a0b9c04d80a3289d026e011904110063d4204ac0610106011c1b78581074a008c10083f9000243741d9850308ee4a1a030c04700bf0d441b74049859a1b1405840478046057a01ec0470047012420b803d0106017c01182010092018404a916701250256349809500f60a440b286350f3a01ec042808902aa055c196808300e600c41ab8e470132262c18c801713a2131c15e80d9015603ec1b887fc812b0d5435e819714c10186011804907f200f4041944f2065016602c856e8093018422b8061009200f400c80830046080404a844902ae2ce404680010d5609cc2168b190a8a0df41c18253006202fc2b5409580c200f4041809185be043a030c03d0106008c039806101560b7c02f80910002193404a80d72b9200bc057409582ca205c018409181ca098c01c93e30a61018602f8157040200f400c80830046))) (q (ReplayFast.packedGroup 6 0xc008801b00720034130807107421c4400c8ae9004d006e001807100221c4400693790072006600185ed009e0b04af3803f006a26fc01e4017869e3712008c00d00064ec496a801109560fbc0e5401180e24de401d83fd00e2013c01595e7002100369d892d5000601c40b08019061e013c011801b003a00ac111877f00de4ffa001c00d000601fc0af4003a826000a006c00d282600240af805d002e0442006d4130019002e166800a8047008c04140138052004a021c0b5010501061668980807f0b34ad5403984ea00e201dc2cd007500f616683e2806f09d41ea40358192004a019c275013d00c616681f8805f09d4245402d859a1e22013c2cd01dd00861668c00803f2754041401da82e004a00cc3470105001e00390d680230b34164400d80220094006401180320044041800901a257e40088083006200740f18b59070245f4821401d806227148854019800e0024020815e802f00c419d80588023014c018400d82be00260038009059a000c0088025001a0004224835500723dac216844d0066194a006c42d0022000c59c80250012005c006802d052200bc634811f024100360018011002e055c0128009059a0b8405c8011004a003200bc0170066005c0088003011a009400482cd00ca031c00c801d09c1006616682a30041004600c801106aa000200cc42d0022009c00c816b074a03e40ad81430be6156477f401980220d54008800900060064170832d01f2007a013c42d004d00b6166914f00da4de2013c01106aa00640018009065a03e49d880270ab20cb4004800306aa009c1d383a5059a2c74059402785c2007e166811507061a9c2288b8316fe076caee4019aa3200460c9801906de004400482cd25aa4ec4013802d003e2e94132834f17b2072a016c36f04c209ac0018009059a00b401990f4805b0b341ab814721ea4b9c8f28f55026a10cc1b5402783d650e4084401d86de00bc2d24019800e004424193b125aa000c0048017003200ac7644019805e11c200bc00326a60022008c00700120b340b592d52762004400082b100720d3c76c802717b20462008c00300124d4c764817d25cd000e0088003003227d400b8291079211f4045812d097500660018025003a09cc3e2801100120d2c00c8dc506aa0b34016825f29223d54788402d849e11f4045401d8522004200cc417000500460cb800302ae002404487d7006201cc166832d0022098c01783c9091e00641a780bd0cf62daa00cc2cd01750046001815502ae0dbc0128099002e0024139828513362642001c003126605b4001400b91de2762001c00b06aa000c0058011001205ac20e83a7074a0b349d8834b01f2056c3eb92df065e0b5c4a6872109d6159a001c00b074e0e9400482cd27620d2c07c8003250e2642001c15b02861f5c96a93b100120b349bc800313ce148496f82590796256a005c00b00120b3400c93b125aa00ac01340198062002c00482cd065a0d5c08493b125aa039c214884d117200ac1b8837d251a0ebcac48b65135215945b140118032002400883a7074a05ac9d8835501f21f5c96f801d27d222fa00ec2cd129a134200cc011074a002c00482cd27621eb44c8819d250e132a008c36f0016002416693b125aa164c00c801d069e1c340159483132205ac0e594610b8e10743c0801109ea058a015c36f04a60db43c08118803b1a7c96a836f00120b34084802b0062039c1668bc9075e562400e83dc805700c407382cd00ee562c209882514c1006600480a502d61342005c00b02d61074a838291001605ac20e8bd9069e002c18282610012085c0038031059a0cb408492d501ce0d9c2148849102209041ee400b80160064015834f17b21faa015c009059a391c4c8401988e2002e1d292d50696012a004c08300120d44005835300020dbc018816500e60cb400c80c7085a19340ec8953109a1f949528bf9112a594a00cc08300120d44005815502ae0dbc039807d0112021404c802d0032098c0ba802b27c6035c017807880570dbc1448419005e442a00cc08300120d44005815502ae0dbc03e809901120214016827302da094c142899b006a442a006c00721f61d0c87e400b83260024041835325aa0dbc00089030016002404192d527620d1c017826306de0f2420e8bd9051e1e04056400b81060dbc004807d00ea09ca004c08306a2020c005800d06a6000403e836f00123bd400c8263000e437c18d89ab2075008e89882fe8033020c03e807304e6011406b802f27c6020c03e801905e201e448281750ad100669f1808305fe172c15d807880130dbc1a98001054e002412980a8801b001c1a9834700e601f4196821700c6515c144823f0c1e272c40980c70062011442581550832123c07384288017020c1a8800d0106002c1b782530d8a0cb40c986cb0d3e00c4af083cf13d60764043400d8016020c03e80c306a20dbc129818505fe098cb0d800700fa47fc1a3948d063640ec15290ee8017001c041807d04e60034178800b1dea120c021801905220d1401190df2c36167486483c50bfe214c92f9229295a025c22790ea80475724346822d2c52541c1b5806708490066041807d001a09cc06a80d7018a0bc434f832d06a64b544ad836703a224ac01892f7010e0f3a006c00d001f0d44041400d8106002c1b7807d0b96028c17f400b8106) (q (ReplayFast.packedGroup 3 0x6006800300160004134830f011a00240b883d9003a0102000c00100062d740058009000a0084003400d8012057a005c009027e06540048003000a000c004813f016e010c0034009a1ca002405b80030612007c005802500c9002e872800900060c24187800b2762004a005d0e50012000c5ae80b7003e013c00b40038016106c001400b82be000c20d800d04d2000c006800b022630ec00a83a707be01c402780f92069002e007800d000601c49bc83fd04ee0e941d380a7005a0c5c18c800b04c64de402784cd081e00c2005c003009e504c1398051001600dc01980ed06c200bc2ab400f801e0036001841b085a) (ReplayFast.packedGroup 0 0x80250019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35732 : (runProg 6 (evenMask 217) (s35732,get4 s35732 0) p35732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z6995,(R u1 Z3 1)⟩,⟨Z864,Z4523,Z864,Z864⟩,⟨Z1833,(R Z5275 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2713 49),Z6055,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3683,(R Z7131 u74 74),(R Z167 u12 12)⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5518,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2912,Z6262,Z2912,Z2912⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3878,Z7294,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1340 u74 74) u94 94),Z4897,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5648,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3096 u52 52),Z6623,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z671,(R Z4244 u84 84),Z7644,Z671⟩,⟨(R u30 Z1516 30),Z5152,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2509 49),Z5784,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6816,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7034 u52 52),(R u65 Z27 65)⟩,⟨Z937,Z4568,Z937,Z937⟩,⟨Z1885,(R Z5311 u84 84),Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6094,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z7166 u74 74) u108 108),(R u65 Z233 65)⟩,⟨Z1235,Z4809,Z1235,Z1235⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨Z2966,(R Z6338 u52 52),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z423 1),Z4005,(R Z7357 u108 108),(R u1 Z423 1)⟩,⟨Z1382,(R Z5069 u84 84),Z1382,Z1382⟩,⟨Z2344,Z5686,Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R Z6687 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4374,Z7683,(R u15 Z727 15)⟩,⟨(R u30 Z1619 30),Z5189,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z6875 u52 52) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7058 u74 74),(R u1 Z44 1)⟩,⟨(R (R Z992 u24 24) u52 52),Z4678,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5454,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2806,(R Z6155 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3773,Z7215,(R u86 Z281 86)⟩,⟨Z1277,Z4838,Z1277,Z1277⟩,⟨(R u106 Z2168 106),Z5575,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),Z6491,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4136,Z7449,(R u15 Z531 15)⟩,⟨Z1412,Z5105,Z1412,Z1412⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5729,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3194,(R Z6726 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),Z4414,(R Z7762 u108 108),(R u79 Z749 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5229 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2571 113),Z5872,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R (R Z6898 u52 52) u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7102 u74 74) u108 108),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4728,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u102 Z1968 102),Z5486,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,Z6203,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3845,Z7255,(R u15 Z309 15)⟩,⟨(R u30 Z1300 30),Z4864,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2203,Z5600,Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z6567,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4184,Z7595,(R (R u76 Z616 76) u108 108)⟩,⟨Z1491,Z5130,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5751,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u94 94),Z6751,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),Z4472,(R (R Z7809 u52 52) u108 108),(R u79 Z786 79)⟩,⟨Z1788,(R Z5254 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2635 113),(R Z6011 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R Z6929 u52 52),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z6999,(R u1 Z7 1)⟩,⟨(R Z886 u22 22),Z4534,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z1845 104),(R Z5291 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),Z6070,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3697,(R Z7135 u74 74),(R u76 Z182 76)⟩,⟨(R u88 Z1161 88),(R Z4774 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),Z5522,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2930 49),(R Z6275 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3884,(R Z7304 u52 52),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1350,Z4901,Z1350,Z1350⟩,⟨Z2315,Z5653,Z2315,Z2315⟩,⟨Z3106,(R Z6662 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u30 Z688 30),Z4316,Z7650,(R u30 Z688 30)⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5156,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2513 49),Z5788,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3258 127),Z6828,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R Z7038 u74 74),(R u65 Z31 65)⟩,⟨Z961,Z4577,Z961,Z961⟩,⟨(R Z1893 u38 38),Z5420,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6102 u74 74),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3745,(R (R Z7171 u52 52) u74 74),Z244⟩,⟨Z1254,Z4815,Z1254,Z1254⟩,⟨(R Z2104 u42 42),Z5547,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2980,(R Z6430 u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z447 65),Z4012,(R Z7372 u108 108),(R u65 Z447 65)⟩,⟨Z1392,Z5088,Z1392,Z1392⟩,⟨Z2351,Z5706,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6695,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4380,Z7687,(R u15 Z732 15)⟩,⟨(R Z1655 u94 94),(R Z5208 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2539 113),Z5859,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),(R Z6882 u52 52),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7067 u74 74),(R u65 Z65 65)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨(R u102 Z1956 102),Z5460,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),(R Z6161 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3814,(R Z7224 u52 52),(R u86 Z285 86)⟩,⟨Z1286,Z4847,Z1286,Z1286⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5580,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3009,Z6546,Z3009,Z3009⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4148,(R Z7476 u52 52),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1424,Z5111,Z1424,Z1424⟩,⟨(R u102 Z2383 102),Z5739,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R Z6731 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z753 79),Z4420,(R Z7766 u52 52),(R u79 Z753 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5233 u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2577 113),(R Z5958 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z6904,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R Z7106 u74 74),(R u65 Z127 65)⟩,⟨(R u86 Z1109 86),Z4754,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1990,Z5498,Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z6219,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R Z7267 u108 108),(R u79 Z334 79)⟩,⟨(R u30 Z1306 30),Z4877,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2229,Z5606,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6590 u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4198 u84 84),(R Z7607 u108 108),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5136,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5764,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z6763,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4492,Z7817,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1797,(R Z5258 u84 84),Z1797,Z1797⟩,⟨Z2681,(R Z6020 u52 52),Z2681,Z2681⟩,⟨Z3412,Z6959,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7013 u52 52),(R u65 Z19 65)⟩,⟨(R u86 Z907 86),Z4539,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 Z1851 104),(R Z5302 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),(R Z6081 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3719,(R Z7144 u74 74),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4780 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5531,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6284 u52 52),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3978,Z7324,(R u88 Z396 88)⟩,⟨Z1364,(R Z5059 u84 84),Z1364,Z1364⟩,⟨Z2321,Z5659,Z2321,Z2321⟩,⟨Z3115,(R Z6674 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z693,Z4328,(R Z7664 u52 52),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5171,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5827,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z6846,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R Z7044 u74 74),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4588,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),Z5427,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6130 u74 74),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3758,Z7178,(R Z268 u22 22)⟩,⟨Z1260,Z4822,Z1260,Z1260⟩,⟨(R u106 Z2110 106),Z5560,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),Z6446,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z455 u74 74),Z4032,Z7393,(R Z455 u74 74)⟩,⟨Z1396,Z5096,Z1396,Z1396⟩,⟨(R (R Z2369 u38 38) u42 42),Z5712,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6704 u52 52),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4402,(R Z7743 u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5219 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z5864,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R Z6886 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3620,(R Z7076 u74 74),(R Z87 u74 74)⟩,⟨(R Z1048 u22 22),Z4704,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z1960 102),Z5467,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),Z6174,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3826,Z7232,(R u86 Z290 86)⟩,⟨Z1290,Z4853,Z1290,Z1290⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5584,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4166,(R Z7487 u52 52),(R u79 Z556 79)⟩,⟨(R u76 Z1432 76),Z5115,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u106 Z2387 106),Z5743,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3215,(R Z6738 u74 74),Z3215,Z3215⟩⟩,⟨⟨Z758,Z4432,(R Z7787 u108 108),Z758⟩,⟨Z1765,(R Z5237 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z5967,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z7112 u74 74),Z139⟩,⟨(R u86 Z1121 86),Z4758,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z2004 104),Z5505,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2892 88),Z6230,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3862,(R Z7283 u108 108),(R u79 Z344 79)⟩,⟨Z1318,Z4882,Z1318,Z1318⟩,⟨(R Z2238 u108 108),Z5616,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3074,Z6599,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z647 79),(R Z4216 u84 84),(R Z7625 u108 108),(R u79 Z647 79)⟩,⟨(R u30 Z1501 30),Z5142,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2454,Z5775,Z2454,Z2454⟩,⟨(R u63 Z3245 63),Z6783,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4502,(R (R Z7846 u52 52) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5264 u84 84),Z1813,Z1813⟩,⟨(R Z2695 u84 84),(R Z6030 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3420,Z6969,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z7028 u52 52) u108 108),(R u65 Z23 65)⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨Z1860,(R Z5307 u84 84),Z1860,Z1860⟩,⟨Z2750,Z6087,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3730,(R (R Z7160 u52 52) u74 74),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4799,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5537,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),Z6310,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,Z7330,(R u1 Z414 1)⟩,⟨Z1371,(R Z5063 u84 84),Z1371,Z1371⟩,⟨Z2340,Z5667,Z2340,Z2340⟩,⟨(R Z3121 u108 108),(R Z6681 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z721 u94 94),Z4356,(R (R Z7679 u52 52) u108 108),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5182,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z5834,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z6858 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R Z7049 u74 74),(R u1 Z40 1)⟩,⟨Z973,Z4644,Z973,Z973⟩,⟨(R u102 Z1907 102),Z5431,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2796 102),(R Z6139 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3762,Z7186,(R (R Z273 u22 22) u38 38)⟩,⟨Z1267,Z4827,Z1267,Z1267⟩,⟨(R u106 Z2116 106),Z5565,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R Z6474 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4048,Z7422,(R (R Z483 u12 12) u42 42)⟩,⟨Z1403,Z5101,Z1403,Z1403⟩,⟨(R u106 Z2375 106),Z5716,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),Z6711,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4409,(R Z7754 u108 108),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5223 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z5868,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),(R Z6892 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R Z7097 u74 74),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z4718,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5471,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2847 127),Z6195,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3830,Z7236,Z300⟩,⟨Z1296,Z4857,Z1296,Z1296⟩,⟨Z2193,Z5594,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6560 u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4176,Z7589,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5747,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3225 u94 94),(R (R Z6745 u52 52) u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),Z4460,(R Z7794 u52 52),(R u15 Z766 15)⟩,⟨Z1783,(R Z5245 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z5991,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,Z6917,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z160,Z3668,(R Z7116 u74 74),Z160⟩,⟨Z1142,Z4764,Z1142,Z1142⟩,⟨Z2022,Z5510,Z2022,Z2022⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6246,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z364,Z3868,(R Z7287 u52 52),Z364⟩,⟨(R Z1336 u94 94),Z4893,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2248,Z5640,Z2248,Z2248⟩,⟨(R Z3092 u52 52),Z6615,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4236 u84 84),Z7629,(R u79 Z658 79)⟩,⟨(R u30 Z1507 30),Z5146,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,Z5780,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z6792,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4515,(R Z7850 u52 52),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1818,(R Z5269 u84 84),Z1818,Z1818⟩,⟨(R Z2699 u84 84),Z6038,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3462,Z6978,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z6996 u108 108),(R u1 Z4 1)⟩,⟨Z878,Z4524,Z878,Z878⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5276 u84 84),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u49 Z2718 49),Z6062,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3684,(R (R Z7132 u74 74) u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),(R Z4771 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5519,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),Z6263,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,Z7297,(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z4898,Z1341,Z1341⟩,⟨(R (R Z2265 u12 12) u42 42),Z5649,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3097 u52 52),Z6627,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z680,(R Z4248 u84 84),(R Z7647 u108 108),Z680⟩,⟨(R u30 Z1519 30),Z5153,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2510 49),Z5785,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6817,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7035 u52 52),(R u65 Z28 65)⟩,⟨Z941,Z4572,Z941,Z941⟩,⟨Z1886,(R Z5312 u84 84),Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),Z6095,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R (R Z7167 u52 52) u74 74),(R u65 Z237 65)⟩,⟨Z1236,Z4811,Z1236,Z1236⟩,⟨Z2095,Z5543,Z2095,Z2095⟩,⟨Z2969,(R Z6340 u52 52),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z424 1),Z4006,(R Z7359 u52 52),(R u1 Z424 1)⟩,⟨Z1388,(R Z5070 u84 84),Z1388,Z1388⟩,⟨Z2345,Z5703,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6690 u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4376,Z7684,(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),Z5190,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z5856,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R Z6876 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R Z7064 u74 74),(R u1 Z45 1)⟩,⟨(R (R Z993 u24 24) u52 52),Z4680,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5456,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6158 u52 52) u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3774,Z7217,(R u102 Z282 102)⟩,⟨Z1282,Z4844,Z1282,Z1282⟩,⟨(R u106 Z2170 106),Z5577,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3006,Z6535,Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4138,(R Z7450 u52 52),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1418 u12 12),Z5107,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u106 Z2380 106),Z5730,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u30 Z3195 30),Z6727,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z750 79),Z4416,(R Z7763 u52 52),(R u79 Z750 79)⟩,⟨(R Z1735 u38 38),(R Z5230 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2572 113),Z5915,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R Z6899 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R Z7103 u74 74),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4732,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1975 102),Z5495,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2859,Z6210,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7256,(R u15 Z320 15)⟩,⟨(R u30 Z1301 30),Z4865,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2204,Z5602,Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z6571,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4186,Z7596,(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1492,Z5132,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5752,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6754,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4474,(R Z7810 u108 108),(R u79 Z787 79)⟩,⟨Z1789,(R Z5255 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6015,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6934,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7000,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z4536,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1847,(R Z5299 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6071,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3701,(R Z7136 u74 74),(R u76 Z185 76)⟩,⟨(R u88 Z1162 88),(R Z4776 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2064 104),Z5528,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3885,Z7305,(R u88 Z391 88)⟩,⟨Z1351,Z4902,Z1351,Z1351⟩,⟨Z2316,Z5655,Z2316,Z2316⟩,⟨Z3108,(R Z6664 u52 52),Z3108,Z3108⟩⟩,⟨⟨Z689,Z4318,(R Z7655 u108 108),Z689⟩,⟨Z1553,Z5166,Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z5823,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6843 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7040 u74 74),(R u65 Z32 65)⟩,⟨Z962,Z4579,Z962,Z962⟩,⟨(R Z1894 u38 38),Z5421,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z6103 u74 74),Z2781,Z2781⟩⟩,⟨⟨Z247,Z3746,(R Z7172 u74 74),Z247⟩,⟨Z1256,Z4816,Z1256,Z1256⟩,⟨(R Z2105 u42 42),Z5548,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),Z6434,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4020,Z7375,(R u65 Z449 65)⟩,⟨Z1393,Z5090,Z1393,Z1393⟩,⟨Z2352,Z5707,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6699,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4384,(R Z7736 u108 108),(R u15 Z735 15)⟩,⟨Z1659,(R Z5210 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z5860,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z6883,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R Z7070 u74 74),(R u65 Z67 65)⟩,⟨(R Z1044 u22 22),Z4692,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u102 Z1957 102),Z5461,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2820 63),(R Z6163 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3816,Z7226,(R u86 Z287 86)⟩,⟨Z1287,Z4848,Z1287,Z1287⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5581,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3010 106),Z6547,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4152,(R (R Z7480 u52 52) u108 108),(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),Z5112,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2384,Z5740,Z2384,Z2384⟩,⟨Z3208,(R Z6733 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),Z4422,(R Z7767 u52 52),(R u79 Z754 79)⟩,⟨(R u106 Z1753 106),(R Z5234 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2593,(R Z5959 u74 74),Z2593,Z2593⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R Z7108 u74 74),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4755,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z1999 u40 40),Z5501,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6222 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7269 u52 52),(R u79 Z340 79)⟩,⟨(R u30 Z1307 30),Z4878,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z6591 u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4206 u84 84),(R Z7609 u52 52),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),Z5137,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5766,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6774 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4494,(R Z7835 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1799,(R Z5260 u84 84),Z1799,Z1799⟩,⟨Z2684,Z6023,Z2684,Z2684⟩,⟨Z3415,Z6961,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7015,(R u65 Z20 65)⟩,⟨(R u86 Z908 86),Z4540,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1854,(R Z5303 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2743 113),(R Z6082 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R (R Z7147 u74 74) u108 108),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4781 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5532,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2947 113),Z6286,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3980,(R Z7327 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,(R Z5060 u84 84),Z1366,Z1366⟩,⟨Z2327,Z5660,Z2327,Z2327⟩,⟨(R Z3118 u108 108),(R Z6675 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4332,Z7665,(R (R Z718 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5178,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z5828,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z6847,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R Z7045 u74 74),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4632,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1900 102),Z5428,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),(R Z6131 u74 74),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3759,Z7180,(R (R Z270 u22 22) u38 38)⟩,⟨Z1262,Z4823,Z1262,Z1262⟩,⟨(R u106 Z2112 106),Z5562,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z6454,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z480 u12 12),Z4036,(R Z7395 u52 52),(R Z480 u12 12)⟩,⟨Z1398,Z5098,Z1398,Z1398⟩,⟨(R (R Z2370 u38 38) u42 42),Z5713,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6706 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4404,Z7744,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5220 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z5865,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R Z6888 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7079 u52 52) u74 74),Z88⟩,⟨(R u86 Z1051 86),Z4706,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5468,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2837 127),Z6175,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3827,(R Z7233 u108 108),(R u102 Z291 102)⟩,⟨(R u30 Z1293 30),Z4854,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6555,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,Z7488,(R u79 Z557 79)⟩,⟨(R u76 Z1436 76),Z5116,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u102 Z2388 102),Z5744,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3217,(R Z6742 u74 74),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z760 15),Z4440,(R (R Z7788 u52 52) u108 108),(R u15 Z760 15)⟩,⟨Z1770,(R Z5239 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z5982,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R Z6912 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R (R Z7113 u74 74) u108 108),Z141⟩,⟨(R (R u86 Z1127 86) u94 94),Z4760,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 Z2007 104),Z5506,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6231,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R (R Z7284 u52 52) u108 108),(R u79 Z346 79)⟩,⟨Z1323,Z4889,Z1323,Z1323⟩,⟨(R Z2240 u108 108),Z5630,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3081,Z6607,Z3081,Z3081⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u84 84),(R Z7626 u108 108),(R u79 Z648 79)⟩,⟨(R u30 Z1503 30),Z5143,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2467,Z5776,Z2467,Z2467⟩,⟨(R u63 Z3247 63),Z6785,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4506,(R (R Z7847 u52 52) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R Z5265 u84 84),Z1814,Z1814⟩,⟨(R Z2696 u84 84),(R Z6031 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3452,Z6970,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R Z7030 u108 108),(R u65 Z24 65)⟩,⟨Z934,Z4550,Z934,Z934⟩,⟨(R u104 Z1863 104),(R Z5308 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,(R Z6090 u52 52),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3732,(R (R Z7163 u74 74) u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4802,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u104 Z2073 104),Z5538,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z6311,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,Z7331,(R u1 Z415 1)⟩,⟨Z1375,(R Z5065 u84 84),Z1375,Z1375⟩,⟨Z2341,Z5669,Z2341,Z2341⟩,⟨(R Z3122 u108 108),(R Z6682 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4364,(R Z7680 u108 108),(R (R Z722 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5836,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R Z6860 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R (R Z7050 u52 52) u74 74),(R u1 Z41 1)⟩,⟨Z978,Z4646,Z978,Z978⟩,⟨Z1911,Z5443,Z1911,Z1911⟩,⟨(R u86 Z2797 86),(R Z6147 u74 74),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z275,Z3763,Z7190,Z275⟩,⟨Z1268,Z4833,Z1268,Z1268⟩,⟨Z2121,Z5572,Z2121,Z2121⟩,⟨(R u106 Z3001 106),(R Z6476 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4122 u84 84),Z7426,(R Z484 u42 42)⟩,⟨Z1405,Z5102,Z1405,Z1405⟩,⟨(R u102 Z2376 102),Z5726,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3175,(R Z6713 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4410,(R Z7759 u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z5869,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R Z6893 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z7098 u74 74),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z4720,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5472,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2849 127),Z6198,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,Z7237,(R u15 Z302 15)⟩,⟨Z1297,Z4858,Z1297,Z1297⟩,⟨Z2197,Z5596,Z2197,Z2197⟩,⟨(R u127 Z3045 127),Z6562,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4178,(R Z7592 u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u30 Z1452 30),Z5126,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5748,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3226 u94 94),(R Z6746 u74 74),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z767 15),Z4464,(R Z7795 u52 52),(R u15 Z767 15)⟩,⟨Z1785,(R Z5246 u84 84),Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z5995,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3670,(R Z7117 u74 74),(R Z162 u12 12)⟩,⟨(R Z1150 u24 24),Z4765,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,Z5511,Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6254,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,(R Z7290 u52 52),(R Z374 u24 24)⟩,⟨(R (R Z1337 u74 74) u94 94),Z4894,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2250,Z5641,Z2250,Z2250⟩,⟨(R Z3093 u52 52),(R Z6618 u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4238 u84 84),(R Z7630 u52 52),(R u79 Z659 79)⟩,⟨(R u30 Z1510 30),Z5147,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2478 u40 40),Z5781,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6808,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4516,Z7851,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1820,(R Z5271 u84 84),Z1820,Z1820⟩,⟨Z2700,Z6042,Z2700,Z2700⟩,⟨Z3464,(R Z6979 u52 52),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z6997,(R u1 Z5 1)⟩,⟨Z879,Z4530,Z879,Z879⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5286 u84 84),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u49 Z2719 49),Z6063,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3686,(R Z7133 u74 74),(R u76 Z176 76)⟩,⟨(R u88 Z1158 88),(R Z4772 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2061 104),Z5520,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),Z6270,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3881,Z7299,(R u88 Z385 88)⟩,⟨Z1343,Z4899,Z1343,Z1343⟩,⟨Z2295,Z5650,Z2295,Z2295⟩,⟨Z3099,(R Z6654 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u30 Z685 30),(R Z4250 u84 84),Z7648,(R u30 Z685 30)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5154,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2511 49),Z5786,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z6824 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7036,(R u65 Z29 65)⟩,⟨Z943,Z4574,Z943,Z943⟩,⟨Z1887,Z5418,Z1887,Z1887⟩,⟨(R (R Z2777 u22 22) u38 38),Z6098,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,(R Z7169 u74 74),(R u65 Z238 65)⟩,⟨Z1242,Z4813,Z1242,Z1242⟩,⟨Z2096,Z5545,Z2096,Z2096⟩,⟨Z2976,Z6410,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),Z4007,Z7360,(R u1 Z426 1)⟩,⟨Z1389,(R Z5071 u84 84),Z1389,Z1389⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6691 u52 52),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4377,(R Z7685 u52 52),(R u15 Z729 15)⟩,⟨(R u88 Z1649 88),Z5191,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),Z5857,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z6878 u52 52),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R (R Z7065 u52 52) u74 74),(R u65 Z62 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z4682,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5458,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6159 u52 52) u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3810,Z7218,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1283,Z4845,Z1283,Z1283⟩,⟨(R u106 Z2179 106),Z5578,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),Z6538,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4142,Z7452,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1421,Z5109,Z1421,Z1421⟩,⟨(R u106 Z2381 106),Z5731,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u30 Z3196 30),(R Z6728 u52 52),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z751 79),Z4418,Z7764,(R u79 Z751 79)⟩,⟨(R Z1736 u42 42),(R Z5231 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2575 113),(R Z5942 u52 52),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3322,(R Z6900 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R (R Z7104 u52 52) u74 74),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4751 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6214 u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,(R Z7262 u52 52),(R u79 Z328 79)⟩,⟨Z1302,Z4866,Z1302,Z1302⟩,⟨Z2212,Z5604,Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z6583 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4188,(R Z7602 u52 52),Z618⟩,⟨Z1493,Z5134,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6759 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4476,(R Z7811 u108 108),(R u79 Z788 79)⟩,⟨Z1791,(R Z5256 u84 84),Z1791,Z1791⟩,⟨Z2645,(R Z6018 u52 52),Z2645,Z2645⟩,⟨Z3397,(R Z6943 u52 52),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7004 u108 108),(R u1 Z12 1)⟩,⟨Z888,Z4537,Z888,Z888⟩,⟨Z1848,(R Z5300 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2733 113),Z6078,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3703,(R (R Z7142 u52 52) u74 74),(R Z190 u84 84)⟩,⟨Z1167,(R Z4778 u84 84),Z1167,Z1167⟩,⟨(R u104 Z2065 104),Z5529,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2940 113),Z6279,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3886,Z7306,(R u104 Z392 104)⟩,⟨Z1356,Z4903,Z1356,Z1356⟩,⟨Z2318,Z5657,Z2318,Z2318⟩,⟨Z3110,Z6667,Z3110,Z3110⟩⟩,⟨⟨(R u30 Z690 30),Z4322,(R Z7657 u52 52),(R u30 Z690 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z6844,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R Z7041 u74 74),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z4580,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),Z5423,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6106 u74 74),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z249,Z3749,Z7173,Z249⟩,⟨Z1257,Z4820,Z1257,Z1257⟩,⟨(R Z2107 u42 42),Z5549,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6438 u52 52),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,(R (R Z7389 u52 52) u108 108),(R u65 Z450 65)⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨Z2358,Z5709,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6702 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4392,(R Z7738 u52 52),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z5862,Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z6884 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z7072 u74 74),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),Z4696,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z1958 102),Z5462,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2821 63),(R Z6166 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3817,Z7228,(R u102 Z288 102)⟩,⟨Z1288,Z4849,Z1288,Z1288⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5582,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6549 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4158,Z7485,(R u79 Z551 79)⟩,⟨Z1427,Z5113,Z1427,Z1427⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5741,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3209,(R Z6735 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z755 79),Z4426,Z7768,(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5235 u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2594,Z5962,Z2594,Z2594⟩,⟨Z3327,Z6907,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R Z7109 u74 74),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4756,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2001 u40 40),Z5503,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6224 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R Z7278 u108 108),(R u79 Z341 79)⟩,⟨Z1308,Z4879,Z1308,Z1308⟩,⟨(R Z2236 u108 108),Z5613,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,(R Z6592 u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4210 u84 84),Z7611,(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),Z5138,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5767,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6776 u52 52),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4498,Z7842,(R u79 Z793 79)⟩,⟨Z1808,(R Z5262 u84 84),Z1808,Z1808⟩,⟨Z2687,Z6026,Z2687,Z2687⟩,⟨Z3417,(R Z6966 u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R Z7022 u108 108),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),Z4542,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1856 104),(R Z5304 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),(R Z6083 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3726,(R (R Z7149 u52 52) u74 74),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4782 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5534,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2952 113),Z6290,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z3982 u84 84),Z7328,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,(R Z5061 u84 84),Z1369,Z1369⟩,⟨Z2328,Z5661,Z2328,Z2328⟩,⟨Z3119,(R (R Z6679 u52 52) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z719 u74 74),Z4340,Z7676,(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5179,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z5832,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6851 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7047 u74 74),(R u1 Z38 1)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨(R u102 Z1905 102),Z5429,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u86 Z2794 86),(R Z6134 u74 74),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3760,Z7184,(R (R Z271 u22 22) u38 38)⟩,⟨Z1264,Z4824,Z1264,Z1264⟩,⟨(R u106 Z2113 106),Z5563,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2995,Z6455,Z2995,Z2995⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4040,(R Z7396 u52 52),(R (R Z481 u12 12) u42 42)⟩,⟨Z1399,Z5099,Z1399,Z1399⟩,⟨(R Z2372 u38 38),Z5714,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3164 127),(R Z6707 u52 52),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,(R Z7745 u52 52),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5221 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z5866,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R Z6889 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7081 u74 74),(R u1 Z89 1)⟩,⟨(R u86 Z1052 86),Z4712,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5469,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2840 127),Z6182,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3828,Z7234,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u30 Z1294 30),Z4855,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2191,Z5586,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6558 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4170,(R Z7573 u108 108),(R u76 Z599 76)⟩,⟨(R u76 Z1439 76),Z5117,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2389 102),Z5745,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,(R (R Z6743 u74 74) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),Z4448,(R Z7789 u108 108),(R u15 Z761 15)⟩,⟨Z1774,(R Z5243 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2622 113),Z5983,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z6913,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3665,(R Z7114 u74 74),Z147⟩,⟨Z1129,Z4762,Z1129,Z1129⟩,⟨(R u104 Z2009 104),Z5508,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6234,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z349,Z3864,(R Z7285 u108 108),Z349⟩,⟨Z1329,Z4890,Z1329,Z1329⟩,⟨Z2241,Z5638,Z2241,Z2241⟩,⟨Z3083,(R Z6610 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z656 79),(R Z4232 u84 84),(R Z7627 u52 52),(R u79 Z656 79)⟩,⟨(R u30 Z1504 30),Z5144,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2475 u40 40),Z5778,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6790 u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4510,(R Z7848 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5266 u84 84),Z1815,Z1815⟩,⟨(R Z2697 u84 84),Z6034,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7031 u52 52),(R u65 Z25 65)⟩,⟨Z935,Z4552,Z935,Z935⟩,⟨(R Z1868 u108 108),(R Z5309 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,(R Z6091 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R (R Z7164 u52 52) u74 74) u108 108),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4803,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u104 Z2074 104),Z5539,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),(R Z6330 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4000,(R Z7338 u108 108),(R u1 Z420 1)⟩,⟨Z1376,(R Z5067 u84 84),Z1376,Z1376⟩,⟨Z2342,Z5670,Z2342,Z2342⟩,⟨(R Z3123 u108 108),(R Z6683 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4366,(R Z7681 u108 108),(R (R Z723 u74 74) u94 94)⟩,⟨Z1606,Z5187,Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z5853,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z6869 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R Z7052 u74 74),(R u1 Z42 1)⟩,⟨Z984,Z4648,Z984,Z984⟩,⟨Z1923,Z5450,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z6150 u74 74) u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3764,(R Z7197 u108 108),(R u86 Z276 86)⟩,⟨Z1273,Z4834,Z1273,Z1273⟩,⟨Z2135,Z5573,Z2135,Z2135⟩,⟨(R u106 Z3003 106),(R Z6482 u52 52),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4130,(R Z7429 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1407,Z5103,Z1407,Z1407⟩,⟨Z2377,Z5727,Z2377,Z2377⟩,⟨Z3177,Z6714,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4411,(R (R Z7760 u52 52) u108 108),(R u79 Z747 79)⟩,⟨Z1712,(R Z5225 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z5870,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,(R Z6895 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7099 u74 74),(R u1 Z104 1)⟩,⟨Z1063,Z4724,Z1063,Z1063⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5482,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2850 127),Z6199,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R Z7252 u108 108),(R u15 Z305 15)⟩,⟨Z1298,Z4862,Z1298,Z1298⟩,⟨Z2198,Z5597,Z2198,Z2198⟩,⟨(R u127 Z3049 127),Z6563,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4180,Z7593,(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1473,Z5127,Z1473,Z1473⟩,⟨(R u106 Z2393 106),Z5749,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3227 u94 94),(R Z6747 u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z768 15),Z4466,Z7796,(R u15 Z768 15)⟩,⟨Z1786,(R Z5247 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z5999,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z6924,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3680,(R Z7128 u74 74),(R Z163 u12 12)⟩,⟨(R Z1151 u24 24),Z4766,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5513,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6255,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3874,(R Z7291 u52 52),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1338 u74 74),Z4895,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2259,Z5642,Z2259,Z2259⟩,⟨Z3094,(R Z6619 u52 52),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),(R Z4240 u84 84),(R Z7631 u52 52),(R u79 Z660 79)⟩,⟨(R u30 Z1512 30),Z5149,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2479 u40 40),Z5782,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6813 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4521,(R Z7852 u52 52),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,(R Z5272 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6050,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6980,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R Z6998 u52 52),(R u1 Z6 1)⟩,⟨(R Z885 u22 22),Z4532,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5288 u84 84),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u113 Z2727 113),Z6067,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3688,(R (R Z7134 u52 52) u74 74),(R u76 Z178 76)⟩,⟨(R u88 Z1159 88),(R Z4773 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2062 104),Z5521,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2927 49),(R Z6274 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3883,Z7303,(R u104 Z386 104)⟩,⟨Z1349,Z4900,Z1349,Z1349⟩,⟨Z2300,Z5652,Z2300,Z2300⟩,⟨Z3101,Z6659,Z3101,Z3101⟩⟩,⟨⟨(R u30 Z687 30),Z4314,(R Z7649 u52 52),(R u30 Z687 30)⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5155,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u49 Z2512 49),Z5787,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),(R Z6826 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R Z7037 u74 74),(R u65 Z30 65)⟩,⟨Z960,Z4576,Z960,Z960⟩,⟨(R Z1892 u38 38),Z5419,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6099,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R (R Z7170 u52 52) u74 74),(R u65 Z239 65)⟩,⟨Z1248,Z4814,Z1248,Z1248⟩,⟨Z2102,Z5546,Z2102,Z2102⟩,⟨Z2978,Z6426,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4008,(R Z7367 u52 52),(R u65 Z446 65)⟩,⟨Z1390,(R Z5072 u84 84),Z1390,Z1390⟩,⟨Z2348,Z5705,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z6692 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4378,(R Z7686 u52 52),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),Z5192,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2538 113),Z5858,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z6881 u52 52),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7066 u74 74),(R u65 Z64 65)⟩,⟨(R (R Z996 u24 24) u52 52),Z4684,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u102 Z1955 102),Z5459,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),(R (R Z6160 u52 52) u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3813,(R Z7222 u108 108),Z284⟩,⟨Z1285,Z4846,Z1285,Z1285⟩,⟨(R (R u106 Z2183 106) u108 108),Z5579,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3008 106),Z6539,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4146,(R Z7458 u52 52),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1423 76),Z5110,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u102 Z2382 102),Z5738,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u30 Z3197 30),Z6730,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z752 79),Z4419,Z7765,(R u79 Z752 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5232 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2576 113),Z5955,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z6901,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7105 u74 74),(R u65 Z126 65)⟩,⟨(R u86 Z1108 86),Z4753,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1989,Z5497,Z1989,Z1989⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6218,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,Z7264,(R u79 Z331 79)⟩,⟨(R u30 Z1305 30),Z4867,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2214,Z5605,Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6587,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4196 u84 84),Z7604,(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5135,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5763,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6761 u52 52),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4482,(R Z7815 u52 52),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1796,(R Z5257 u84 84),Z1796,Z1796⟩,⟨Z2678,(R Z6019 u52 52),Z2678,Z2678⟩,⟨Z3399,Z6945,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7006 u52 52),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),Z4538,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1850 104),(R Z5301 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z6079,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3716,(R Z7143 u74 74),Z194⟩,⟨Z1181,(R Z4779 u84 84),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5530,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6282 u52 52),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3934,Z7322,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1363,(R Z5058 u84 84),Z1363,Z1363⟩,⟨Z2319,Z5658,Z2319,Z2319⟩,⟨Z3112,Z6670,Z3112,Z3112⟩⟩,⟨⟨(R u30 Z691 30),Z4326,(R Z7662 u108 108),(R u30 Z691 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5169,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5825,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6845 u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R Z7043 u74 74),Z35⟩,⟨(R Z965 u84 84),Z4584,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,Z5425,Z1897,Z1897⟩,⟨(R u86 Z2788 86),(R Z6118 u74 74),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z258,Z3756,Z7175,Z258⟩,⟨Z1259,Z4821,Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5550,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6440 u52 52),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4030,(R Z7392 u52 52),(R u65 Z452 65)⟩,⟨Z1395,Z5092,Z1395,Z1395⟩,⟨Z2364,Z5711,Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z6703 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4400,Z7739,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5218 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z5863,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z6885 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7074 u74 74),(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),Z4700,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1959 102),Z5463,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),Z6170,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3823,Z7230,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u30 Z1289 30),Z4851,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5583,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3013,(R Z6551 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7486 u52 52),(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),Z5114,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2386 106),Z5742,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3214,(R Z6736 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),Z4428,(R Z7771 u108 108),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5236 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2606 49),Z5963,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3351,Z6908,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R Z7110 u74 74),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4757,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2002 u40 40),Z5504,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,Z6226,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R Z7280 u52 52),(R u79 Z343 79)⟩,⟨Z1316,Z4881,Z1316,Z1316⟩,⟨(R Z2237 u108 108),Z5615,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R Z4212 u84 84),(R (R Z7624 u52 52) u108 108),(R u79 Z646 79)⟩,⟨Z1499,Z5140,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5774,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6780,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4500,(R (R Z7843 u52 52) u108 108),(R u79 Z794 79)⟩,⟨Z1812,(R Z5263 u84 84),Z1812,Z1812⟩,⟨Z2694,Z6027,Z2694,Z2694⟩,⟨Z3418,(R Z6968 u52 52),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7027 u108 108),(R u65 Z22 65)⟩,⟨Z917,Z4544,Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z5306 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6086,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3729,(R Z7151 u74 74),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R Z4783 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5536,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2953 113),Z6291,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z3984 u84 84),(R Z7329 u52 52),Z406⟩,⟨Z1370,(R Z5062 u84 84),Z1370,Z1370⟩,⟨Z2338,Z5662,Z2338,Z2338⟩,⟨(R Z3120 u108 108),(R (R Z6680 u52 52) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4348,(R Z7678 u108 108),(R (R Z720 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5181,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z5833,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6853 u52 52),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7048 u74 74) u108 108),(R u1 Z39 1)⟩,⟨Z972,Z4640,Z972,Z972⟩,⟨(R u102 Z1906 102),Z5430,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6135 u74 74),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3761,(R Z7185 u52 52),(R (R Z272 u22 22) u38 38)⟩,⟨Z1265,Z4825,Z1265,Z1265⟩,⟨(R u106 Z2115 106),Z5564,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),Z6459,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4044,Z7397,(R (R Z482 u12 12) u42 42)⟩,⟨Z1401,Z5100,Z1401,Z1401⟩,⟨(R (R Z2374 u38 38) u42 42),Z5715,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6708 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4408,Z7746,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5222 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z5867,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z6891 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R Z7095 u74 74),(R u1 Z90 1)⟩,⟨(R u86 Z1053 86),Z4716,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5470,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2846 127),Z6194,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3829,(R Z7235 u52 52),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u30 Z1295 30),Z4856,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2192,Z5587,Z2192,Z2192⟩,⟨(R u63 Z3025 63),(R Z6559 u52 52),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4174,Z7577,(R u76 Z608 76)⟩,⟨(R Z1442 u84 84),Z5123,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2390,Z5746,Z2390,Z2390⟩,⟨Z3224,(R Z6744 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R Z7791 u52 52),(R u15 Z762 15)⟩,⟨Z1782,(R Z5244 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z5990,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z6914 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3666,(R (R Z7115 u52 52) u74 74),Z153⟩,⟨Z1141,Z4763,Z1141,Z1141⟩,⟨(R u104 Z2010 104),Z5509,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6242,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z353,Z3866,(R Z7286 u108 108),Z353⟩,⟨(R (R Z1335 u74 74) u94 94),Z4891,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2247,Z5639,Z2247,Z2247⟩,⟨Z3087,(R Z6611 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),(R Z4234 u84 84),Z7628,(R u79 Z657 79)⟩,⟨(R u30 Z1506 30),Z5145,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2476 u40 40),Z5779,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),Z6791,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4513,(R Z7849 u52 52),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5267 u84 84),Z1817,Z1817⟩,⟨(R Z2698 u84 84),Z6035,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3460,(R Z6977 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,Z7033,(R u65 Z26 65)⟩,⟨Z936,Z4560,Z936,Z936⟩,⟨Z1871,(R Z5310 u84 84),Z1871,Z1871⟩,⟨Z2764,(R Z6092 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z7165 u74 74) u108 108),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4808,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 Z2081 104),Z5540,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2965,Z6335,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z4002,(R Z7340 u52 52),(R u1 Z421 1)⟩,⟨Z1381,(R Z5068 u84 84),Z1381,Z1381⟩,⟨Z2343,Z5671,Z2343,Z2343⟩,⟨Z3124,(R Z6686 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),Z4370,(R Z7682 u52 52),(R u15 Z726 15)⟩,⟨(R u30 Z1618 30),Z5188,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u113 Z2533 113),Z5854,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R Z6871 u52 52),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R Z7056 u74 74),(R u1 Z43 1)⟩,⟨(R Z991 u24 24),Z4676,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5453,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6151 u74 74) u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3765,(R Z7199 u52 52),(R u102 Z277 102)⟩,⟨Z1274,Z4836,Z1274,Z1274⟩,⟨(R u106 Z2167 106),Z5574,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3004,Z6490,Z3004,Z3004⟩⟩,⟨⟨Z512,Z4134,(R Z7448 u108 108),Z512⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨Z2378,Z5728,Z2378,Z2378⟩,⟨(R u30 Z3190 30),Z6721,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u79 Z748 79),Z4412,(R Z7761 u108 108),(R u79 Z748 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5227 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2570 113),Z5871,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R (R Z6896 u74 74) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z7101 u74 74),(R u65 Z115 65)⟩,⟨Z1075,Z4726,Z1075,Z1075⟩,⟨(R u102 Z1967 102),Z5484,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),Z6202,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R Z7254 u52 52),(R u15 Z308 15)⟩,⟨(R u30 Z1299 30),Z4863,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2199,Z5598,Z2199,Z2199⟩,⟨(R u127 Z3050 127),Z6566,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4182,(R Z7594 u52 52),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1490,Z5128,Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z5750,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u94 94),Z6749,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4470,(R Z7803 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1787,(R Z5248 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z6006,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z6928,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3682,(R Z7129 u74 74),(R Z165 u12 12)⟩,⟨(R Z1153 u24 24),Z4767,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5517,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6259,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3875,Z7292,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1339 u74 74) u94 94),Z4896,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2263 u42 42),Z5647,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3095 u52 52),(R Z6620 u52 52),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z669,(R Z4242 u84 84),Z7632,Z669⟩,⟨(R u30 Z1513 30),Z5151,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2503 u108 108),Z5783,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6815 u52 52),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,(R Z5273 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2707 49),Z6054,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z6992,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35732 ok35732)
