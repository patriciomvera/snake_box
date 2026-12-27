import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s15356 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 122608163455024) (lf 155655) (lf 155655)) (lf 68723570810909) (lf 16846315739) (lf 1117010363385823248)) (node (node (lf 118757994471574) (lf 3221389320) (lf 118757994471574) (lf 118757994471574)) (lf 16309215443) (lf 3211529) (lf 1116978477548339228)) (node (node (lf 105563922071704) (lf 93461709930516) (lf 105563922071704) (lf 105563922071704)) (lf 778327) (lf 3293515) (lf 100063074959414)) (node (node (lf 31339638579221) (lf 118753161936944) (lf 31339638579221) (lf 31339638579221)) (lf 16980484331) (lf 105557411520528) (lf 105014500835340))) (node (node (node (lf 5033517067) (lf 891817741928415288) (lf 5033517067) (lf 5033517067)) (lf 1564855) (lf 17249050813) (lf 702645112269930520)) (node (node (lf 51129237020685) (lf 1062952873400696840) (lf 51129237020685) (lf 51129237020685)) (lf 135804116164807) (lf 3375389) (lf 981870487116922908)) (node (node (lf 12483674283) (lf 129749620686868) (lf 12483674283) (lf 12483674283)) (lf 843843) (lf 3277145) (lf 9150566950839874437184)) (node (node (lf 35737953558581) (lf 846777891995222072) (lf 35737953558581) (lf 35737953558581)) (lf 2056435) (lf 963853888912556048) (lf 118753631862796))) (node (node (node (lf 1543675923) (lf 122609103093828) (lf 1543675923) (lf 1543675923)) (lf 680003) (lf 2105567) (lf 1116976278525083672)) (node (node (lf 221207) (lf 846770192460890124) (lf 221207) (lf 221207)) (lf 16711885015) (lf 3408175) (lf 963865985285799982)) (node (node (lf 91277957943850287122169870) (lf 93465468076074) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6912794663) (lf 3260777) (lf 136347495825504)) (node (lf 16711688377) (lf 7986798647) (lf 864786790262095888) (lf 122610042732564))) (node (node (node (lf 14429905047) (lf 122609103339594) (lf 14429905047) (lf 14429905047)) (lf 12175328519691862294538) (lf 8657969249) (lf 981868288093667352)) (node (node (lf 1826959) (lf 846777889042399244) (lf 1826959) (lf 1826959)) (lf 1810525) (lf 3440961) (lf 105560632983604)) (node (node (lf 7583834161) (lf 1062947375842476080) (lf 7583834161) (lf 7583834161)) (lf 16040960235) (lf 3506553) (lf 122607492284424)) (node (lf 9224227823600260169882) (lf 13872528070710259417144) (lf 100063074762768) (lf 1004421475300212774)))) (node (node (node (node (lf 2617319431) (lf 122609103093808) (lf 2617319431) (lf 2617319431)) (lf 139100906021021) (lf 16846119099) (lf 7516979216)) (node (node (lf 1269787) (lf 828755793682972680) (lf 1269787) (lf 1269787)) (lf 1777875) (lf 3326221) (lf 837755299040804892)) (node (node (lf 1368103) (lf 101158828245012) (lf 1368103) (lf 1368103)) (lf 53332555800609) (lf 3457359) (lf 100063075106870)) (node (node (lf 1387141674337476658) (lf 1062958370958917680) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 7584210991) (lf 702645107102547992) (lf 14965669900))) (node (node (node (lf 3154255887) (lf 1004421476508172344) (lf 3154255887) (lf 3154255887)) (lf 96718788228421268288241696) (lf 16980353213) (lf 7084333434206809341976)) (node (node (lf 85837127663781805736280084) (lf 101158828015628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076798001593970114710) (lf 3522845) (lf 1116978477548699676)) (node (node (lf 4094042155) (lf 846767993437683750) (lf 4094042155) (lf 4094042155)) (lf 1925351) (lf 3318163) (lf 117654187327566)) (node (node (lf 66524816023607) (lf 8707836081472738623544) (lf 66524816023607) (lf 66524816023607)) (lf 16846315699) (lf 1116976278524854288) (lf 14966128652))) (node (node (node (lf 5570256915) (lf 12818645060) (lf 5570256915) (lf 5570256915)) (lf 178127595151426) (lf 2023663) (lf 9150404799263056248856)) (node (node (lf 1319067) (lf 97859890708492) (lf 1319067) (lf 1319067)) (lf 16711884953) (lf 3424565) (lf 1116988373153480750)) (node (node (lf 131403384971407) (lf 828755794488393770) (lf 131403384971407) (lf 131403384971407)) (lf 16577781927) (lf 3285391) (lf 122606687084582)) (node (lf 33539064487979) (lf 16712130791) (lf 1116988373152940048) (lf 129757338238996))) (node (node (node (lf 18143619751945) (lf 122610042863704) (lf 18143619751945) (lf 18143619751945)) (lf 1941707) (lf 17249050817) (lf 83570400690200)) (node (node (lf 2214830097) (lf 101162049536012) (lf 2214830097) (lf 2214830097)) (lf 68725987057693) (lf 3547567) (lf 136347495546932)) (node (node (lf 1466419) (lf 990893079265738800) (lf 1466419) (lf 1466419)) (lf 16040943819) (lf 3375485) (lf 14965833736)) (node (lf 68723839311931) (lf 13872528070709319761976) (lf 102262098051088) (lf 1062972118746890278)))) (node (node (node (node (lf 145136608681990) (lf 14966128688) (lf 145136608681990) (lf 145136608681990)) (lf 138551150198940) (lf 114852675792889672121417788) (lf 138546787516432)) (node (node (lf 6107389979) (lf 103358119936008) (lf 6107389979) (lf 6107389979)) (lf 1761367) (lf 3490065) (lf 864776896805077020)) (node (node (lf 15503581351) (lf 115454224236564) (lf 15503581351) (lf 15503581351)) (lf 12987084341976450662432) (lf 3227987) (lf 9150566947541339553850)) (node (node (lf 93696104730989123407757334) (lf 1062970465587003440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 62129856913457) (lf 1117012562409111619) (lf 122608163454988))) (node (node (node (lf 1425551) (lf 122608163520572) (lf 1425551) (lf 1425551)) (lf 869299194305118368) (lf 1007735) (lf 819738698689445912)) (node (node (lf 120957017759898) (lf 6979485708) (lf 120957017759898) (lf 120957017759898)) (lf 66526426882073) (lf 3490079) (lf 95663954493486)) (node (node (lf 7315365931) (lf 1062940778772693030) (lf 7315365931) (lf 7315365931)) (lf 7315726437) (lf 3473761) (lf 136347495694414)) (node (node (lf 66524279119897) (lf 8117540273311982485564) (lf 66524279119897) (lf 66524279119897)) (lf 2072819) (lf 864776894657298448) (lf 14965669908))) (node (node (node (lf 1243022086067363858) (lf 1004413780866187334) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 12027736546106338197510) (lf 9445859000902036996286) (lf 9150449835259330035736)) (node (node (lf 1826977) (lf 108856349163532) (lf 1826977) (lf 1826977)) (lf 67626206978123) (lf 3522871) (lf 100063074762804)) (node (node (lf 1071961176664227982) (lf 846770192997908522) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1621357445551800420) (lf 3482023) (lf 6375440392)) (node (lf 103916399648939) (lf 16577880247) (lf 6442876944) (lf 1004400584578973734))) (node (node (node (lf 48932092846089) (lf 129755190755432) (lf 48932092846089) (lf 48932092846089)) (lf 12322920488879339946054) (lf 3195139) (lf 6862972507520915324956)) (node (node (lf 4362346521) (lf 972880879511109644) (lf 4362346521) (lf 4362346521)) (lf 14832853149) (lf 3260741) (lf 119853210615860)) (node (node (lf 92487031301390908245950482) (lf 891816085010481200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15772246187) (lf 3506557) (lf 122610042732552)) (node (lf 4094124061) (lf 17249018041) (lf 981890277923356688) (lf 891817740988891178)))) (node (node (node (node (lf 2885787659) (lf 1004423675128807474) (lf 2885787659) (lf 2885787659)) (lf 516151) (lf 16980598973) (lf 702645109988229144)) (node (node (lf 1286173) (lf 6979715080) (lf 1286173) (lf 1286173)) (lf 65426780905495) (lf 3277077) (lf 85768350056476)) (node (node (lf 1507494) (lf 129749620228116) (lf 1507494) (lf 1507494)) (lf 827459) (lf 3490135) (lf 105559559356480)) (node (node (lf 9076653869361651925142) (lf 8707809056576439468082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13577380161132323242032) (lf 819738698689216528) (lf 108864469516300))) (node (node (node (lf 18143082815497) (lf 1004421476776607804) (lf 18143082815497) (lf 18143082815497)) (lf 1153027620231119008) (lf 115457138689183988937637950) (lf 963853888912785432)) (node (node (lf 120958896832669) (lf 846767993437601804) (lf 120958896832669) (lf 120958896832669)) (lf 1549304248956297240) (lf 3309863) (lf 837765195719196718)) (node (node (lf 7315267597) (lf 846770192460939306) (lf 7315267597) (lf 7315267597)) (lf 7986815079) (lf 3162467) (lf 1117010363385905238)) (node (lf 136902151184567) (lf 8121147507) (lf 1116978477548142608) (lf 14965833748))) (node (node (node (lf 5838675991) (lf 108864469794886) (lf 5838675991) (lf 5838675991)) (lf 1777863) (lf 8658067553) (lf 963853889584152600)) (node (node (lf 1826971) (lf 120952453464076) (lf 1826971) (lf 1826971)) (lf 8191345281055680184474) (lf 3473723) (lf 105558351282228)) (node (node (lf 35737416622097) (lf 846774590507466800) (lf 35737416622097) (lf 35737416622097)) (lf 1925227) (lf 3309943) (lf 105014769303560)) (node (lf 102816351084699) (lf 9150697582724241866934) (lf 864791188308672528) (lf 122606687125542))) (node (node (node (lf 84628054252200188107194376) (lf 3221323784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 63228026216531) (lf 3318163) (lf 864776894657495068)) (node (node (lf 6510092321) (lf 129749620391948) (lf 6510092321) (lf 6510092321)) (lf 16980353181) (lf 3293511) (lf 136347495825460)) (node (node (lf 133053390700723) (lf 1062952873400696880) (lf 133053390700723) (lf 133053390700723)) (lf 7584194661) (lf 3408255) (lf 129755190755336)) (node (lf 4362575901) (lf 8389615675) (lf 6443089936) (lf 122606955855914))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12818350128) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8389107741) (lf 16846315707) (lf 119853210615824)) (node (node (lf 972878685320454294) (lf 129749619998728) (lf 972878685320454294) (lf 972878685320454294)) (lf 16309248211) (lf 3260681) (lf 1134992876326256668)) (node (node (lf 319523) (lf 828755793682972692) (lf 319523) (lf 319523)) (lf 778319) (lf 3359055) (lf 963870382258569270)) (node (node (lf 33538661834773) (lf 120952453627952) (lf 33538661834773) (lf 33538661834773)) (lf 16913375466) (lf 105557613084688) (lf 122606686879756))) (node (node (node (lf 1140957195) (lf 1004411580903374904) (lf 1140957195) (lf 1140957195)) (lf 1564847) (lf 141304224653501) (lf 9150287705672744402968)) (node (node (lf 51131384569877) (lf 91262015406092) (lf 51131384569877) (lf 51131384569877)) (lf 9076798002144061571270) (lf 3391773) (lf 981870488190664732)) (node (node (lf 128655344124075) (lf 765703199339659302) (lf 128655344124075) (lf 128655344124075)) (lf 843811) (lf 3342681) (lf 105560633245760)) (node (node (lf 31339772813337) (lf 8707709980683172020280) (lf 31339772813337) (lf 31339772813337)) (lf 1990867) (lf 981868287690473488) (lf 122610311200780))) (node (node (node (lf 3422724115) (lf 122609640030276) (lf 3422724115) (lf 3422724115)) (lf 21743837250) (lf 2056439) (lf 1134990677303001112)) (node (node (lf 221199) (lf 93463052107788) (lf 221199) (lf 221199)) (lf 14564384921) (lf 3309873) (lf 9150566940944269787182)) (node (node (lf 91277957943850287122137102) (lf 1062942977795948586) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16040911047) (lf 3309929) (lf 138546787516512)) (node (lf 16711622809) (lf 7986667575) (lf 963865983540641808) (lf 122610311200788))) (node (node (node (lf 1253401) (lf 1004421478253002834) (lf 1253401) (lf 1253401)) (lf 15772377291) (lf 8657969217) (lf 981868289167409176)) (node (node (lf 8191210140627507527822) (lf 101159633616908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 68725987057755) (lf 3473729) (lf 1116998268757737524)) (node (node (lf 7583703057) (lf 846777889042399280) (lf 7583703057) (lf 7583703057)) (lf 16846266603) (lf 3539321) (lf 122607894986760)) (node (lf 1548349) (lf 13872528070710259286072) (lf 1116992771199516688) (lf 1004423674323501094)))) (node (node (node (node (lf 4764803079) (lf 122609640030256) (lf 4764803079) (lf 4764803079)) (lf 139101174472861) (lf 2072701) (lf 136347495694352)) (node (node (lf 3959660571) (lf 846770192460890120) (lf 3959660571) (lf 3959660571)) (lf 1810643) (lf 3375377) (lf 837755300114546716)) (node (node (lf 10847144907794593103878) (lf 103358119936020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12987084341976450695256) (lf 3490127) (lf 1116992771199860790)) (node (node (lf 1387141674337476628) (lf 990910671452045360) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040943791) (lf 6443089955) (lf 105015708942348))) (node (node (node (lf 5301739535) (lf 1004423675531460664) (lf 5301739535) (lf 5301739535)) (lf 96718788228421268288176160) (lf 139104127525053) (lf 7895990173451506008088)) (node (node (lf 85837127663781805736280076) (lf 103358119706636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1777753) (lf 3359007) (lf 1116978477548830748)) (node (node (lf 3288686605) (lf 91264028901414) (lf 3288686605) (lf 3288686605)) (lf 1990887) (lf 3375457) (lf 119853210615886)) (node (node (lf 66524279136281) (lf 1062950674377801784) (lf 66524279136281) (lf 66524279136281)) (lf 16309182643) (lf 1134990677302771728) (lf 105014500835348))) (node (node (node (lf 5570453523) (lf 14966128708) (lf 5570453523) (lf 5570453523)) (lf 1630279) (lf 2023647) (lf 7896071238244798824472)) (node (node (lf 1319063) (lf 101158828245004) (lf 1319063) (lf 1319063)) (lf 1794139) (lf 3359031) (lf 1135002771931398190)) (node (node (lf 855780147877691534) (lf 7305739408983605051434) (lf 855780147877691534) (lf 855780147877691534)) (lf 15503777959) (lf 3375473) (lf 122608834625599)) (node (lf 94905178124558541550665770) (lf 16712130775) (lf 1135002771930857488) (lf 1004396186532397094))) (node (node (node (lf 31337759285257) (lf 1062972122102333528) (lf 31337759285257) (lf 31337759285257)) (lf 15906611403) (lf 17249018049) (lf 1116976278525444120)) (node (node (lf 4362346525) (lf 1062950674377408524) (lf 4362346525) (lf 4362346525)) (lf 1567320846489067548) (lf 3178821) (lf 981902372551442484)) (node (node (lf 32439284441139) (lf 101162049536048) (lf 32439284441139) (lf 32439284441139)) (lf 16040943787) (lf 3391869) (lf 122608834625544)) (node (lf 4094124085) (lf 16712130777) (lf 1116994970222805008) (lf 93464864096298)))) (node (node (node (node (lf 145137145552902) (lf 129749620351024) (lf 145137145552902) (lf 145137145552902)) (lf 138551351550108) (lf 14020102025498287898684) (lf 1135043453861691408)) (node (node (lf 12550643867) (lf 4563795976) (lf 12550643867) (lf 12550643867)) (lf 48934106587207) (lf 3522833) (lf 864776897878818844)) (node (node (lf 15503646887) (lf 118753161773076) (lf 15503646887) (lf 15503646887)) (lf 843877) (lf 3277139) (lf 102262098362426)) (node (node (lf 101717107957911) (lf 129749620686896) (lf 101717107957911) (lf 101717107957911)) (lf 62129722695729) (lf 702645106632753168) (lf 12818350092))) (node (node (node (lf 9346855575561) (lf 1004411581171810364) (lf 9346855575561) (lf 9346855575561)) (lf 1153027620231151800) (lf 1007727) (lf 837753097467363352)) (node (node (lf 990895282853224602) (lf 129749619998732) (lf 990895282853224602) (lf 990895282853224602)) (lf 66526963769369) (lf 3522847) (lf 95665028235310)) (node (node (lf 7315218445) (lf 8707709970787567370278) (lf 7315218445) (lf 7315218445)) (lf 7047258181) (lf 3490145) (lf 136347495825486)) (node (node (lf 66524816023577) (lf 1062952873401057340) (lf 66524816023577) (lf 66524816023577)) (lf 2072825) (lf 981870486713761808) (lf 122607492284436))) (node (node (node (lf 1243022086335799314) (lf 1004418178912763974) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 12027736550504384708614) (lf 2105473) (lf 83569326800920)) (node (node (lf 1269911) (lf 111055640854540) (lf 1269911) (lf 1269911)) (lf 67626206978075) (lf 3359035) (lf 1116992771199516724)) (node (node (lf 4362477615) (lf 846770195413827626) (lf 4362477615) (lf 4362477615)) (lf 1621361843598311524) (lf 3506545) (lf 14965374984)) (node (lf 103916399648923) (lf 16577781975) (lf 7516618768) (lf 1004403883113906214))) (node (node (node (lf 84626873552489231146975240) (lf 129757338239080) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12322920488879339945998) (lf 3219847) (lf 783712102304301084)) (node (node (lf 6509830169) (lf 103361072824332) (lf 6509830169) (lf 6509830169)) (lf 139103053766813) (lf 3293509) (lf 1117012562409111604)) (node (node (lf 92487031319405306755432466) (lf 972880879511109680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 9224444023324234301610) (lf 3539325) (lf 122610311200776)) (node (lf 4362575925) (lf 16711884985) (lf 105559559241744) (lf 1004411579963850794)))) (node (node (node (node (lf 5033271307) (lf 105015306682418) (lf 5033271307) (lf 5033271307)) (lf 516143) (lf 139105067180221) (lf 7895909108658213191704)) (node (node (lf 51129237069845) (lf 129749620228104) (lf 51129237069845) (lf 51129237069845)) (lf 103367511432038939215151126) (lf 3326229) (lf 1116978477548552220)) (node (node (lf 3959808043) (lf 846777889042399252) (lf 3959808043) (lf 3959808043)) (lf 827427) (lf 3539287) (lf 105560633098304)) (node (node (lf 9076653869361651826838) (lf 846777889579302968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990771) (lf 837753097467133968) (lf 108858027065356))) (node (node (node (lf 26939175837705) (lf 105015977771068) (lf 26939175837705) (lf 26939175837705)) (lf 565315) (lf 2105595) (lf 981868287690702872)) (node (node (lf 270359) (lf 1062940778772611084) (lf 270359) (lf 270359)) (lf 1777879) (lf 3326247) (lf 7896071250339426730030)) (node (node (lf 7315365901) (lf 93463052156970) (lf 7315365901) (lf 7315365901)) (lf 7047274567) (lf 3309923) (lf 1117010363386036310)) (node (lf 12416639129) (lf 8121147495) (lf 1134992876326060048) (lf 122608834625556))) (node (node (node (lf 5838921751) (lf 122608834904134) (lf 5838921751) (lf 5838921751)) (lf 1769670) (lf 8658034801) (lf 963853890657894424)) (node (node (lf 1237135) (lf 6979715084) (lf 1237135) (lf 1237135)) (lf 9224371956933029675162) (lf 3506491) (lf 963875879145439284)) (node (node (lf 62126769446959) (lf 97861098684464) (lf 62126769446959) (lf 62126769446959)) (lf 7315742795) (lf 3375481) (lf 122606955347976)) (node (lf 9224227824150620029098) (lf 2039929) (lf 100060793061392) (lf 1004411579695415334))) (node (node (node (lf 119309428007063) (lf 101158827950088) (lf 119309428007063) (lf 119309428007063)) (lf 12470512451469747699730) (lf 3326211) (lf 85767141883932)) (node (node (lf 10805813401) (lf 129749620686860) (lf 10805813401) (lf 10805813401)) (lf 1826911) (lf 3342663) (lf 1135043453861691444)) (node (node (lf 16241836211) (lf 108856349327408) (lf 16241836211) (lf 16241836211)) (lf 8389533805) (lf 3441023) (lf 129757338238984)) (node (lf 8389140541) (lf 8255135803) (lf 136347495546896) (lf 122607492284464))))) (node (node (node (node (node (lf 1006706695) (lf 14965833776) (lf 1006706695) (lf 1006706695)) (lf 106115557187741) (lf 16846250203) (lf 119854284357648)) (node (node (lf 118759605084310) (lf 91262686642184) (lf 118759605084310) (lf 118759605084310)) (lf 133605361377491) (lf 3293449) (lf 9150404801462079504412)) (node (node (lf 352291) (lf 846770192460890132) (lf 352291) (lf 352291)) (lf 1827035) (lf 3408207) (lf 963870383332311094)) (node (node (lf 33538930286613) (lf 6979878960) (lf 33538930286613) (lf 33538930286613)) (lf 1957999) (lf 6442737680) (lf 105014769303564))) (node (node (node (lf 1946296333) (lf 1004418177973239864) (lf 1946296333) (lf 1946296333)) (lf 1581121) (lf 16980484317) (lf 9297861658262689251352)) (node (node (lf 51131384569869) (lf 93461307097100) (lf 51131384569869) (lf 51131384569869)) (lf 9076798002144061571222) (lf 3440925) (lf 9150566931048665137180)) (node (node (lf 15704899755) (lf 6936741474914936373286) (lf 15704899755) (lf 15704899755)) (lf 942187) (lf 3359067) (lf 1116998268757999680)) (node (node (lf 66524279136309) (lf 1062950674377506872) (lf 66524279136309) (lf 66524279136309)) (lf 1990835) (lf 83569326358544) (lf 12818645004))) (node (node (node (lf 5570207763) (lf 122610042732612) (lf 5570207763) (lf 5570207763)) (lf 178127595151426) (lf 2056431) (lf 7084369463003828371480)) (node (node (lf 188431) (lf 93465468026892) (lf 188431) (lf 188431)) (lf 2040025) (lf 3162419) (lf 95665028595758)) (node (node (lf 96218744414351) (lf 7748434245155675324458) (lf 96218744414351) (lf 96218744414351)) (lf 16040911015) (lf 3342697) (lf 1135043453861691504)) (node (lf 1116998273120780440) (lf 113038991888536552793096246) (lf 95663954444304) (lf 14966128660))) (node (node (node (lf 13745439023113) (lf 1004423677276291154) (lf 13745439023113) (lf 13745439023113)) (lf 15705260235) (lf 8657838145) (lf 9150566928849641881624)) (node (node (lf 1318945) (lf 891813885987192844) (lf 1318945) (lf 1318945)) (lf 53332555816989) (lf 3506497) (lf 1135012667535654964)) (node (node (lf 62126769446929) (lf 101159633616944) (lf 62126769446929) (lf 62126769446929)) (lf 15906726091) (lf 3187075) (lf 105015977410568)) (node (lf 35738222026805) (lf 13872496543862660726840) (lf 1135007169977434128) (lf 122606687420454)))) (node (node (node (node (lf 4765048839) (lf 122610042732592) (lf 4765048839) (lf 4765048839)) (lf 105565801365660) (lf 14020102025499227553852) (lf 138546787385360)) (node (node (lf 6107144219) (lf 97859890708488) (lf 6107144219) (lf 6107144219)) (lf 1810649) (lf 3408145) (lf 9150422815860589019164)) (node (node (lf 10847144912192639614982) (lf 4563795988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 106390194929471084095537184) (lf 3539279) (lf 1116992771199991862)) (node (node (lf 1499191) (lf 118754235842608) (lf 1499191) (lf 1499191)) (lf 16040911023) (lf 6443089987) (lf 122607894986764))) (node (node (node (lf 5301723147) (lf 105015709335608) (lf 5301723147) (lf 5301723147)) (lf 96718788228421268019740704) (lf 9445872513899808129212) (lf 783709905562746904)) (node (node (lf 85837127663781805736230924) (lf 4563566604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66526963769431) (lf 3440927) (lf 1134992876326748188)) (node (node (lf 7315267627) (lf 891803990382477350) (lf 7315267627) (lf 7315267627)) (lf 1990891) (lf 3408225) (lf 1117012562409111630)) (node (node (lf 35737953542169) (lf 103361072889916) (lf 35737953542169) (lf 35737953542169)) (lf 16980582643) (lf 783712100156669968) (lf 122606686879764))) (node (node (node (lf 29139004497941) (lf 129755190755396) (lf 29139004497941) (lf 29139004497941)) (lf 56630687948871) (lf 1958111) (lf 864774697781821464)) (node (node (lf 1319055) (lf 103358119936012) (lf 1319055) (lf 1319055)) (lf 51133398278219) (lf 3424567) (lf 837769590141796404)) (node (node (lf 1071961176664260774) (lf 7969822195638356869162) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1108016365720617126) (lf 3441009) (lf 122610311200831)) (node (lf 94905178124558541550665754) (lf 16712130743) (lf 100059182432272) (lf 105014500917286))) (node (node (node (lf 48929945329673) (lf 122610311299164) (lf 48929945329673) (lf 48929945329673)) (lf 1941725) (lf 3162371) (lf 1134990677303361560)) (node (node (lf 6509830173) (lf 103358656905228) (lf 6509830173) (lf 6509830173)) (lf 1810651) (lf 3195205) (lf 117654187327540)) (node (node (lf 63225610018867) (lf 1062950674377408560) (lf 63225610018867) (lf 63225610018867)) (lf 16846250187) (lf 3416479) (lf 122609103093768)) (node (lf 33539064504349) (lf 16712130745) (lf 105558351282192) (lf 860290894329774122)))) (node (node (node (node (lf 145137145610249) (lf 122607492431922) (lf 145137145610249) (lf 145137145610249)) (lf 532543) (lf 16980599021) (lf 702645108243398680)) (node (node (lf 14698127515) (lf 118753161773064) (lf 14698127515) (lf 14698127515)) (lf 48934106587159) (lf 3178773) (lf 9150449837458353291292)) (node (node (lf 126456052433063) (lf 120952453464084) (lf 126456052433063) (lf 126456052433063)) (lf 876645) (lf 3359063) (lf 1116994970223116346)) (node (node (lf 135802102669491) (lf 8117396152626348228658) (lf 135802102669491) (lf 135802102669491)) (lf 70926084153393) (lf 783709901133381648) (lf 6375899148))) (node (node (node (lf 26939175854093) (lf 1004413780195098684) (lf 26939175854093) (lf 26939175854093)) (lf 9445602264933595545760) (lf 974959) (lf 864774695634239512)) (node (node (lf 990895282853224602) (lf 765703198936973324) (lf 990895282853224602) (lf 990895282853224602)) (lf 1549291054346977304) (lf 3162407) (lf 7084369475098456277038)) (node (node (lf 4094042125) (lf 801734195516145706) (lf 4094042125) (lf 4094042125)) (lf 7315693637) (lf 3514795) (lf 981902374027870294)) (node (lf 12953526455) (lf 16913465586) (lf 85768349646864) (lf 122607894986772))) (node (node (node (lf 1237015) (lf 1004421477447696454) (lf 1237015) (lf 1237015)) (lf 15503909063) (lf 8658067577) (lf 83570400542744)) (node (node (lf 1269903) (lf 115454224236556) (lf 1269903) (lf 1269903)) (lf 104576584825608357357961242) (lf 3391803) (lf 864793387331960884)) (node (node (lf 3288719377) (lf 1062942977796407338) (lf 3288719377) (lf 3288719377)) (lf 1621361844068098150) (lf 3539313) (lf 14965440520)) (node (lf 103916399583387) (lf 16577781943) (lf 136347495333904) (lf 860290894061338662))) (node (node (node (lf 84628054252200188107210772) (lf 1342275592) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12322920488879339913230) (lf 3285391) (lf 783712104586002460)) (node (node (lf 4362346513) (lf 1062952873400696844) (lf 4362346513) (lf 4362346513)) (lf 2072797) (lf 3342661) (lf 7516979252)) (node (node (lf 133603213631667) (lf 990895278289027120) (lf 133603213631667) (lf 133603213631667)) (lf 1941613) (lf 3359103) (lf 12818645000)) (node (lf 35738221977629) (lf 1153058410315055288) (lf 105560632983568) (lf 1004423674591936554)))) (node (node (node (node (lf 2885804043) (lf 122607492726834) (lf 2885804043) (lf 2885804043)) (lf 1581247) (lf 17249050861) (lf 8043483061248158040088)) (node (node (lf 18143888187405) (lf 846777889042399240) (lf 18143888187405) (lf 18143888187405)) (lf 103367511432038939215052822) (lf 3424537) (lf 8043744272225569259548)) (node (node (lf 90068884532267569981440010) (lf 1062950674377408532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 876647) (lf 3178841) (lf 963875879816708160)) (node (node (lf 9076653868811560468630) (lf 7305757431078695960632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7718199347) (lf 864774695634010128) (lf 122608834625548))) (node (node (node (lf 10035244966473436872716) (lf 122608163815484) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 581699) (lf 2105591) (lf 83569326587928)) (node (node (lf 270351) (lf 93461709930508) (lf 270351) (lf 270351)) (lf 16711885015) (lf 3162411) (lf 864786793483468846)) (node (node (lf 1433647) (lf 972870983906361386) (lf 1433647) (lf 1433647)) (lf 7047274535) (lf 3178857) (lf 1117012562409160794)) (node (lf 16711622839) (lf 8121147479) (lf 95661001654288) (lf 122609103093780))) (node (node (node (lf 12282175639) (lf 1004421477716131914) (lf 12282175639) (lf 12282175639)) (lf 1663051) (lf 8658034785) (lf 9150548914451132366872)) (node (node (lf 1564823) (lf 129749620228108) (lf 1564823) (lf 1564823)) (lf 9224371956933029609626) (lf 3350935) (lf 981890277923356724)) (node (node (lf 62125695688721) (lf 972875381952888880) (lf 62125695688721) (lf 62125695688721)) (lf 7315742763) (lf 3424633) (lf 12818186248)) (node (lf 9224227824150620029082) (lf 70926621024345) (lf 963870381587218448) (lf 1004413778718703654))) (node (node (node (lf 119309428072601) (lf 103358119641096) (lf 119309428072601) (lf 119309428072601)) (lf 12470512453668770955282) (lf 3350935) (lf 85768349843484)) (node (node (lf 12953329821) (lf 91262686642196) (lf 12953329821) (lf 12953329821)) (lf 794719) (lf 3162443) (lf 864791191529979958)) (node (node (lf 16241868979) (lf 111055641018416) (lf 16241868979) (lf 16241868979)) (lf 8389501029) (lf 3473791) (lf 6375505932)) (node (lf 4094074909) (lf 16980599003) (lf 117654187327504) (lf 105015708942384))))) (node (node (node (node (node (lf 1543577607) (lf 108864469516336) (lf 1543577607) (lf 1543577607)) (lf 139101174472891) (lf 16846250171) (lf 1117012562409111568)) (node (node (lf 118759605141657) (lf 93461709930504) (lf 118759605141657) (lf 118759605141657)) (lf 133055538446547) (lf 3326217) (lf 7084387479601361141788)) (node (node (lf 417827) (lf 97859890708500) (lf 417827) (lf 417827)) (lf 1827031) (lf 3440975) (lf 9150566945342316298294)) (node (node (lf 11363464596172608782356) (lf 129749620391984) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7584211023) (lf 6442999824) (lf 4228251660))) (node (node (node (lf 1206980094371930122) (lf 972882535221231672) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 35738222010417) (lf 16980484285) (lf 783709901536215064)) (node (node (lf 85835946946058649289785356) (lf 3221389324) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076798002144061472918) (lf 3490077) (lf 85769423945756)) (node (node (lf 15704998059) (lf 801731996492890150) (lf 15704998059) (lf 15704998059)) (lf 106994141370981130044981282) (lf 3178845) (lf 1116998268758130752)) (node (node (lf 35737953558553) (lf 8707755016679445807160) (lf 35737953558553) (lf 35737953558553)) (lf 16577880243) (lf 83570400100368) (lf 6980100108))) (node (node (node (lf 3422773267) (lf 122610311200836) (lf 3422773267) (lf 3422773267)) (lf 178127595151426) (lf 2056415) (lf 819738702581776408)) (node (node (lf 86441664369572614215221262) (lf 1062942977795899404) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1777817) (lf 3375413) (lf 1116988373153349678)) (node (node (lf 131403384971431) (lf 6936804527508742930474) (lf 131403384971431) (lf 131403384971431)) (lf 16577781959) (lf 3244397) (lf 14965792776)) (node (lf 1531963) (lf 16712130803) (lf 95665028186128) (lf 129749620613140))) (node (node (node (lf 48929945346069) (lf 122609640210514) (lf 48929945346069) (lf 48929945346069)) (lf 1810635) (lf 17249050873) (lf 9298140881439586730008)) (node (node (lf 2214830105) (lf 972878680487821324) (lf 2214830105) (lf 2214830105)) (lf 68725718605853) (lf 3522881) (lf 6443089972)) (node (node (lf 11216124835161333678096) (lf 972878680487821360) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15906726059) (lf 3219847) (lf 122608163454984)) (node (lf 4362575931) (lf 113643749955258445145505848) (lf 102261024309264) (lf 1062954526560845862)))) (node (node (node (node (lf 13745036271623) (lf 12818645040) (lf 13745036271623) (lf 13745036271623)) (lf 138551351550138) (lf 14020102025499227422780) (lf 136347495825424)) (node (node (lf 3959644179) (lf 101158828245000) (lf 3959644179) (lf 3959644179)) (lf 14765719762) (lf 3457297) (lf 9297996768450533867548)) (node (node (lf 12282355879) (lf 108856349163540) (lf 12282355879) (lf 12282355879)) (lf 12987084341976450695200) (lf 3162451) (lf 9298023806540972556346)) (node (node (lf 93696104730989123407855638) (lf 1062968266563715120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 131407344877742) (lf 1117012562409111587) (lf 105015977410572))) (node (node (node (lf 5301723143) (lf 122607895380024) (lf 5301723143) (lf 5301723143)) (lf 141300197728441) (lf 1056887) (lf 9150368770466037219352)) (node (node (lf 103364831715482) (lf 118753161543692) (lf 103364831715482) (lf 103364831715482)) (lf 53332287348761) (lf 3473695) (lf 864786790262145070)) (node (node (lf 4093992973) (lf 972868784883105830) (lf 4093992973) (lf 4093992973)) (lf 16242262246) (lf 3440993) (lf 7516979278)) (node (node (lf 66524816023605) (lf 1062952873400762428) (lf 66524816023605) (lf 66524816023605)) (lf 2040051) (lf 819740897712504848) (lf 122606955347988))) (node (node (node (lf 1243008891927830546) (lf 129757338239044) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12027736550504854511682) (lf 1958079) (lf 864774698855563288)) (node (node (lf 1564833) (lf 4563795980) (lf 1564833) (lf 1564833)) (lf 51133398278171) (lf 3506487) (lf 864791188308672564)) (node (node (lf 1071961176664260750) (lf 828755796904312874) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 66528037642341) (lf 3457393) (lf 12817891336)) (node (lf 94905178124558541550600218) (lf 16577880279) (lf 105557411659792) (lf 860285396503117862))) (node (node (node (lf 48932092846101) (lf 1062970465587028060) (lf 48932092846101) (lf 48932092846101)) (lf 15839494346) (lf 3187075) (lf 1116976278525575192)) (node (node (lf 2214797329) (lf 891816085010481164) (lf 2214797329) (lf 2214797329)) (lf 16980353243) (lf 3227973) (lf 1117010363385823284)) (node (node (lf 63225878454323) (lf 103358656905264) (lf 63225878454323) (lf 63225878454323)) (lf 16846250155) (lf 3473789) (lf 122609640030216)) (node (lf 68723570860085) (lf 17249018073) (lf 963875879145439248) (lf 105014769516586)))) (node (node (node (node (lf 1812045835) (lf 1004411580500721714) (lf 1812045835) (lf 1812045835)) (lf 516155) (lf 16980599005) (lf 7084252369413516525592)) (node (node (lf 14698373275) (lf 120952453464072) (lf 14698373275) (lf 14698373275)) (lf 48934106488855) (lf 3195157) (lf 9298023790048298139676)) (node (node (lf 1515687) (lf 6979715092) (lf 1515687) (lf 1515687)) (lf 942181) (lf 3424599) (lf 1116994970223247418)) (node (node (lf 135801968418983) (lf 945853783786160178) (lf 135801968418983) (lf 135801968418983)) (lf 13577380161132323242088) (lf 83566373568528) (lf 14965833740))) (node (node (node (lf 26939175854089) (lf 1004418178241675324) (lf 26939175854089) (lf 26939175854089)) (lf 1153027620231151776) (lf 974943) (lf 83568118628376)) (node (node (lf 120958896808090) (lf 91262686642188) (lf 120958896808090) (lf 120958896808090)) (lf 1549304248486510616) (lf 3211559) (lf 819750797209681966)) (node (node (lf 7315365937) (lf 828755793683021866) (lf 7315365937) (lf 7315365937)) (lf 1892455) (lf 3539297) (lf 117655261151318)) (node (lf 106115288719513) (lf 2023543) (lf 85769423388688) (lf 122608163454996))) (node (node (node (lf 3691192343) (lf 1004423676470984774) (lf 3691192343) (lf 3691192343)) (lf 15436792007) (lf 8658067569) (lf 8043744270026546003992)) (node (node (lf 1564827) (lf 118753161773068) (lf 1564827) (lf 1564827)) (lf 9224371956933029675210) (lf 3440955) (lf 1116994970222805044)) (node (node (lf 7583703087) (lf 828760191729549360) (lf 7583703087) (lf 7583703087)) (lf 1621361844068098148) (lf 3252619) (lf 122606686879752)) (node (lf 138001394393259) (lf 16577650871) (lf 837769590141796368) (lf 1004406082137194534))) (node (node (node (lf 84628054252200188107210760) (lf 93461307031560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1728595) (lf 3293443) (lf 837755296490618908)) (node (node (lf 6509830161) (lf 118753161936908) (lf 6509830161) (lf 6509830161)) (lf 1810589) (lf 3162439) (lf 136347495694388)) (node (node (lf 12483739827) (lf 103361072824368) (lf 12483739827) (lf 12483739827)) (lf 7584194667) (lf 3383707) (lf 14966128648)) (node (lf 68723839311925) (lf 8389615707) (lf 1116998268757737488) (lf 105014769811498)))) (node (node (node (node (lf 5033385995) (lf 122607895085112) (lf 5033385995) (lf 5033385995)) (lf 1564859) (lf 17249050845) (lf 702645111196188696)) (node (node (lf 33537050976269) (lf 1062950674377408520) (lf 33537050976269) (lf 33537050976269)) (lf 135804250415303) (lf 3490073) (lf 963856089681149980)) (node (node (lf 129205167055019) (lf 129749620391956) (lf 129205167055019) (lf 129205167055019)) (lf 942183) (lf 3211609) (lf 963875880890449984)) (node (node (lf 1515577) (lf 7969840217733447778360) (lf 1515577) (lf 1515577)) (lf 2023667) (lf 83568118398992) (lf 122609640030220))) (node (node (node (lf 10035244966473436872712) (lf 122608834625604) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 614467) (lf 2105583) (lf 83570400329752)) (node (node (lf 778273) (lf 828755793682972684) (lf 778273) (lf 778273)) (lf 14564384921) (lf 3359023) (lf 9150449847353957941294)) (node (node (lf 26941189349415) (lf 990885382684278826) (lf 26941189349415) (lf 26941189349415)) (lf 7986798663) (lf 3211625) (lf 1117012562409291866)) (node (lf 12953526425) (lf 8121147447) (lf 819750793317302288) (lf 122609640030228))) (node (node (node (lf 14429659287) (lf 1004423676739420234) (lf 14429659287) (lf 14429659287)) (lf 50033081278475) (lf 8658034753) (lf 9298122867041077215256)) (node (node (lf 1826967) (lf 945853783786012684) (lf 1826967) (lf 1826967)) (lf 9224371956382669815962) (lf 3375425) (lf 105559559241780)) (node (node (lf 4362477585) (lf 990889780730806320) (lf 4362477585) (lf 4362477585)) (lf 7181262891) (lf 3449251) (lf 14965669896)) (node (lf 9224227824150619963546) (lf 66527500640313) (lf 100062001020944) (lf 1004418176765280294))) (node (node (node (lf 101165808427158) (lf 129749619933192) (lf 101165808427158) (lf 101165808427158)) (lf 14698602707) (lf 3178761) (lf 85769423585308)) (node (node (lf 12953329817) (lf 1062940778772611092) (lf 12953329817) (lf 12953329817)) (lf 778331) (lf 3244363) (lf 9150449851752004452406)) (node (node (lf 33538930286643) (lf 115454224400432) (lf 33538930286643) (lf 33538930286643)) (lf 13429788193594314408036) (lf 3539327) (lf 14965440524)) (node (lf 8389107765) (lf 16980598971) (lf 117655261069328) (lf 105015977410608))))))
set_option maxRecDepth 524288 in
private def p15356 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x58c01289e300ce14c4061848f007928e60b289e4936b0e1c4da4a2f8c9228bc01e4573882212a62548572946f033406d8080944f15f418749d193a202aa246c5d50dd203dc01583870732154c29984dd061e09cc17082e304ba1bcc14bc09505b9019e0768a26808303b423082fd00560e1c01e848b091a123c281847b094614c413a80a70622019c0208297056e014424d8522928303ec058450b8df6115c1bd8399070e1ba20a0c3f90a160e2408d854b13b6134c4a08140946b118c3244a33882210cc1cc4a3184ba0dd41374a2f89221392516c4650c9128ae1398a2984ba09ba513c9e3140b276405549e588ca19244e7830e936b00ac13943fd8de60ff416e455589ce1552443c8870621250606181ce917b0c3c443c5330aa515fe281848a8afb10442bdc5490a5915e601586e88aef13cc258457592da24dc09988ca8adb00f41cc84930aa915ae07d82c70101159e43c889b0266221a2b2c8db132604cc4a0455f8a9e0e622abc3ab02f9154644d8335112514d61108a268a53088c5024513826a22f2285c45713c9050e10d8142845b033c2894215842a08b20a0c21b02810476082811c861f0bf4187424f847a093a129c23d04a5064610c8190821b040c086410b8206042a0e5c217039505ce083817289d308544da4229842a08a213dc24104f5094611e825084e70c0c13944ad89d212b2273c4e909cd134627484d0892713a424940c78a6a031a253c535094d137629a850a892314d4248400389ba000a244c4dd0911121e26e848688ef14a423b454f8aa2153a284c5510a1113262af84c88a2f157c28b45498ada15aa26ac56d09a912ce2bb84b288f715dc23d45258aee149228ac5770a29140e2bb850289a715dc26944cb8aee132a290c5490a4113fe2ab84fe8a3f159c28f43278aca0c9a236c56508d9143e2b2850e887315f421c45598afe10e229dc579087114e62bd8438896715d421c43c58ab20f12193c539064d12c629d8326818f12c406344af895e031a256c4b3018d12ae25680c688f712ac063400388f6000a23bc477000511c6238800288db11b400141cd842e07320e7c217039d0b5617f82d485370c0414d429d86020a72138c30304e109d6181827484c308fc130427d848209f2186c2fd06190c2e17e830a942f087c50b4501860a14024fac30713e9283e10f8a0e93c703dc4f149cd88ca27324e5c3ab050d272610b89ca8dff08f44e44401860a1002179c2f30dfd0536111814c85af0c1416b419b8442066a0cec2210339078610f81e083b7087c0ed42a9860e0aa2153c307054d0a9618382a4833308840cc4651843e1942151c307054508ce10e8232846b087411a4231843a08c216fc30505bd0b6e18282da85b30c1416c42dd860a0b7212ac2c304a9279e07e89e68a7b0c1c29e453f844214fa513c53d0a7e0a040be4a258a5e12762af849c9447014c4f6824894430cac1da45198a6a1462266c55f0999287e1638084943b03f411b4a1b8696095a50cc91512ea027c46c425580be0952254c4e90951285e1ff81da86230bf41884a158a5e15762af855c848f08ec02889ed048d095618383d304aa0a9a509c371065d077610f81dc94230324069807e86930d241a2845082e3041c0b84a0f87fe0772506c33b00160d4c2a1c01309fb150c242c529090912fe27e84be828700a40a141df843e077a505c093016928261b88126918f1154207415184460542460c21d01fa08c2098c131117a230409688f4917b26dc09488c6826322f4466813111b9281e1998352940b0534501c38d07160cba500c293056d27fe12b825a93fb182c01286a8915f22bc038806d115122be473806b115d27ee199824693f3045c0cc811493ef2424447806d12cd1b3e444890300da2532318c6450c6227dc36781b30da527de0d381ab0dc518c632286410c6206a431a49f580be0a924f9c21f07420e940f049f18192034c04044f38a5213ca4f7c427076927b627a849b89ba126a4f5c469085927a61c4821b02ba00a40a049e7841611a411b422b88b2085407c81fb045527961c4837b0731278e17e8461061d278611d8245866a09124efc30704ad13162b284c491ef23dc03688ac810f24340368980810b02140658086831f08640c749dd890213b24e6c2151399276e2bb84be93b314b4251c56d0945275e27e850293ab0da41c74239843a11ac0dc823893a7087411c49d1818600f2200c40105060b6a4e7c4e50a6714d429949cd81f208b24e5c3fb0122073205cc3ab02f502de05b80c9017127261a0800d04a512062b38480938f11bc2754249847609224e2c39306a1151e2ab85468a7f0f5c03081988a7b0f5c03082a48933152424c449f893e14d42b04513819a032c0a88449033514061fe82da89770d4c25ac5010969053e111814e88fb11f425d44f98a5213e227ec5770a9513de2b284fc88df11bc27b45018aca14f225ec565097911d623a851288e711cc29f44b78ace12da0a5c223029511e623c85009387116c1f149c18aca12d24dfc531091f15442474237843a08da37fc3fd012a0b6a328c20501fa08da324c2150455191632486510362069432246518c921bfc0d186508c9306bc0d081ad0c9126f606580d3016926ee220843b012e0b6a4dcc1bb00ba0212121c23b048526de09d8137026222f24dac0f90451) (q (ReplayFast.packedGroup 6 0xbdc205820f08660b8c2ea8720811305ac4e4403f89a21562001c2f70006182c30782990bd60fe401f837b037e16a4079808905c6103c303408988b2289a01fc2f7008208c41bd8089007e0cfc0204089846208142f583f906f6116417b81570b92152c2f1816b0112134c2b48411007f0b8c01f8606811317ac17b81cd011202c2001c2f703960f0c0a080030532050422b837b0e2a067c02081bf036a19ac385816b00ae0f1439e840f812a0ff617b80b0878b058c38a89c909ae1364266854f07fa063a001c2f705c6000c14cc2051415000e17b803f06f615f40df87110b1e164433281b50e0e000c3964141878608c410283c50e2a058c0a086c7081e0a643354479858e020a207c231040a152c38a804108f21c2a0e7c11b13d213040e743c584620814171848b081e0a641e24493812a250214cc29900fd103e0b1840e89170bdc01f8710881f08c410282f7008205042078479007e1c1a23cc1a302d605bc4ab440f85ee152c01f86c2878b0bdc01f866487870bdc21983c3078a058c4ba43c5840a058c0da871500821c2c0b5817712bd0f0e020823102c60dec19fc969132224540c0895f074a27ba0e5c1cb0cde0b1c14c81bf01050a6617b80d31281072e3a084590082072c155829913a619440cf8717067e06d4386433f81ee0aac188852f099a015c0b5818f07860aec39d429981ee116421d82990e7e0b8c1fb830d05ab14b42a4840e83971d0417b81cb05c600fc39f42bf8786063a14cc09501ee0bdc16e82db0e66097413b827f00561cec02c82af062214bc29585170a060a6c21a827283971d0417b829913a619440da80410e2e1c340b583f901ee11640b7895f061e14ac29684d30a92072c096841085331d04220843d01ee116417b8299045e26c4157873b057e0224069809501260a9439f857d04ee0b54292852b061d0afe17b80b4853308c410282990a6a1cec157898b02aa152c36442998e2e010438681a302d626540b7c3a502f1019e03386a900ce182c033855f0e4a03a42b982e105ce1cf40b781630812025c398849305b905be2b982e708ae03a4020871501160fe426d873100560e1c15f816f091627f401e416f8606085c269850308f612cc0e781cd04e609d4010835f02de0a6419f826108f20f1226dc4db0e161cc40158387057d15ce0b1857313fa23622b9c2ed0e7a02341fb8572892700ac1c3825d04e614344fe84930079136e0ae854b0d8d0afe181821702d6073426d84d509ba031c29d827500aa015c02d83b7049619ac39c82bf054d15f61fc83f70e21152e0da89d3087a10fc2a5457388ae03a41bd80250ae512a625480aa8983135426045738ae602aa2afc0670e8110ce1bd816308b2278c2be85310866157a346c33304910f0601280aa80cf0f0403386ab02c616e2033c45901da0ba4248852d0a92019c307868586f6104a033c0ed092214b4251804105d2019c3938025015a013433781bf143d123e087814d02961124247454b821e0544247c0db03350f0622c840b091e1a5435585b90dd20b8417186a5078208441bd8409012e1a6c16e802b070e09742a543c1846e08c40da843b00821a14377868d012e0f044dd46ef838e05ac0bb89588dd303dc22c830f0a5a14c42a4854f0ddd123e22c80ed05d21244296853109461524247854f0dd2183c377c37b14651ba601289d08dc70d4c36bc47309d919260fc86490156129c27246d3805600f2340c1090231175604a80b4895f123c257454b8732275c13943fd886a0e6203cc311144a01e21e7c24b04e908ae1c480290a5614c44ed848f0a9e27a4115803c808301042ea81630df10e9e1e78450811f0e9c228404187fa010404786fb091b0be405b422b82660e62047c6f70df211842ea854b07fa123437181fb0456023c4f2448d8df20dec37b846107fa010407e823708761232047c08f0c8313942b6c5330621152e07b86f6811f010417089bd0556023c17180c901f61bcc32082af0dde09fc16d8443054912461748459061d0ff634086f70baa0ff437181f90baa1be40b286f701d228e451a82e109ca138c26e854f09210ff6020854b019203fc320856d0df611a411981b50df21b4c02b821900820bd437483fd011a022c37986d70a0202e450743fd80560e1c17e80e9095e11ec284852b04e6278c12e82e507f915b637c820300cd152e17e80e9008208dc118843b08d206fc0da86f90df6190436982e90432015c4f1852b0a061ba41c3802b08f609cc044808d0116097437986d705be0f0605c81dc82470d9c091404180820f0410586e303c61be437b80f902c228d427284e30a9e13744f282e10921142e443839887831bec37c86f703c6175407b83c10dc6059451a84e30a9e142a248c5d50df21bdc23086e9070e00ac1398a3107310f0602081e3040a03f436b837b07f215f4047c2e105c61bcc01fc0950161000e02b821702c603dc23082fd070e00ac2b683990046154c2a5849109ba031c259803f04ea023c1e183c1001e000c27d825294770c4451280768afb11842be89e28af3052c0a8838b024d010637b85d50df21a0401280e903c6058c23080410dc615e4517404194761a040f18163004a081c36b8217011601043744a3f81b601fa033c2e900cd28ee37d86810dee28ec37c4a3d81fe06fc4e94a3b85d2078c2ea806781da) (ReplayFast.packedGroup 6 0xc141668474804f0c1c182802708eb187443340278f52218430d87f908ea21b4135802688eb186c3fc884b048613ac27a8489001e1f12013c13310e5003e3d48019020a212c11d820b01420114013846d001e1dda017c475005d197630d88608957145c255424d8aba12aa105c7a9109619744368307060a082c43389cb103a1f14021824c8417197413b820b058e0a3a32ec20b01be034414680808cb3011432bc27900a1192e1b282648c3b0e8c143461b860a18661b882648b130e940be424d81421622105c24d04160a34434420b90960934105828b0f8a219c149885b048613ac126861904ce218230cc30714361f940818045109608ec3d4801b08da00243bb4589809e09e624c802f89e2090a016c02d005e11b2126c0d101b20c14436824d01621492126c7c50c3621b410580d101b20c1421388730f5202c4050861f0c3a18642c483b30c460ab4434828910ce212c1378279066a093412c885a8c8b0c1c18289ca849b0904182824d10960924275832706b20992315c1d10419186e22384410c3610b441e886d060e034406c83050f8a02cc05181830c3a20744e5886707020b3413288608a4b1494315866105d2199a315c2e505ce19b230dc86d01a20364182863d0c760b940588614846b274c322420b88820c1c06883050c5620bc38e86570cb21e9443682e505c6186c32f83b30cba18e40d7864b041608d23d2c28d10960bd4315844108960fd414587c510ce011412184eb0a1e09ec3cec39b07691cd613687a910e604e4408471d8c56037c06884788d3f27b402744d58a3e13b21fdc3fb09aa0222315c62b060e204434f873702c206fc38e469f90221e7418383050e6a034406c87a9027221cc13680b110da0b9434f479d8c5620440b18161037e0c1c2f7462b902211340708307022e054431581570cb51e661b3842707051bb615886ec8d7b0d4435e80108f171e7450d87828f0b28541f145258c3a149430f47818376066a36bc6d706a11de637b86008eeb00340854759864a09f2024c2410092005e00b846c8e9f0cf4004810a8e7f0cec00582508e7b0cf41e2473986760d4a38ac4b708e11c461eb82a88de7117c114856307c514ee10f821d0a751ba6025839d04f91b0e03680128d7b057408546b588be0f8c10a856389ce158a319c24913ba004a23ec47d09e915b637484b884c3002439641c980360b34130417f80de0142091c15502be1af208ac11502462134401812d027215b43c2416f86760d42091c11502de048c3f7416f839204560b7817f0c661dd43ae8115049213b4239835107261de409187110eb118ce39c816f02fe092437986b5100e1c540b7817f049213d424386328d6b05bc37986b50ada1fc40b786f302561e6235ac73902de05fc12484ed08e613d4243800b06761b0c366801106a2018c0ae81650d6a18ca39cc16f02fe092427a84870de62164407800b002200ec3d2463382de1bcc08b86328e67004c241849900a11cb612489dd00211c8627a84ed090e11cc00981ab140d1c5619d8221043a13d4276848708e61b34503806307b618c2319c8210ffa1e2c00586328e2304ac3a7456d843e088c090417f8e22212419a8871022e05fc09187f682ff1c44424833510e21bcc10f821d105a15b440d817f0a7620ea388c33106662134385c1230fde0726401812b0f2505fe0bf81c88e0f016426d84bf893e01d20a1c15d00ce12fc0a146cd8016004a319c03b0021072610f8221043a072436a86cd0352069c12d8041059218ca37dc32d07691b4e03186d28df3002c03580128adb087c1108176822b088411183370229133e2b684ce8def0ac415985fc8c0318042d482af0c151bce11082230ddf0d2c08a46e380e2004a127c33b049d1ad61108223043a1ad40d586288247087c111812282df1f340b787e702721e020b7c21f043a1b8c10786e30f021eac10f80cf01ae08743ea80af013e07a410f822102dd1b8e3d5821f04421b8c3ea86ef02df060c0b787ce8ddf1e043d586e30faa027c06780d7015e087437786788dc7087c06780d7043a10ac37146ef843e033c06b87d503f202bc0f386768dd313cc12446e3816208320f4c6790cee07a434146d387b60712363c33b0016094a361c33b140d1aa61ce804b04f514ee213820e80cf0e2403344b3856214ea10bc21707f212ca26fc4cb09bd0ea623180f502ca28ba047c3a9011d1a961fc841088b30ec450142d585c60fdc22c80ed0922080416a41cd81ee00ac0e683108d3703fc11846658012004c2eac9dd0485164603a849d0a5e0c422c7c09708120b6a2bec45905c60c3a2b9c0f70da5157e0e0855e8a7701641de829a89ab135429d455f88d6274a2acc0ed011a0b94502830c89b306ac26c45358356015c1df819085530184154452585c6189226dc3bd07c5136602b845d01e60acc51d44d7843e024c07144d1812a098c16e44c188c20dec1fb82e308210afe02d82be895f1b8c12444a186ce0492245c0f9145911ee0d085e2839f0fec0e744338922103e4df803c811712bc01e407384fe0a9201bc08b042e03a401b80a7006a00ec255849d00e500de25284a1093a11ec01b8072878b002408643c386de049a19fc0a9018201ca0a0c3f70821019e0ae83988007019c001872705ee050414cc0930161073613981cb8a1214c20a0c5f70e4a))) (q (ReplayFast.packedGroup 6 0x178c02081a30b511ea62d68595009a16f22e0c5c100821b440d5863e8b8317040d881a50c8d170638681a30cdd048e091816102c6055c2e047a582c616923cfc6cb02aa18423c6c60f02be1c9a3c5c9dd00291e1616381c4896b0cf43a784b506a108a622f80f104511e0e1de82528e37136c2ff41cb82be1c8c38d872701ee00ac22e827503960c420eac0d503aa052a001c0030e891e0604b809504211dfe2d381550c591d662e981550d651d5e0e9817c8e971b8439fc15f0ba51bfe07986fe8247048c2fa81530b8d1bfe15983bf08ba1e1418843e78b9a165c2e88041077e136423082b301e60c4429784cd0aba14d434283e68c8305ac0c7457988ba03cc159831089f312e427c86fe89bf03e432042298a6a137c11441d583aa15e239ac04d0b211c76103817c8c83119432084e889fb13f40084707867a192228dc10f0a351b5e1df803e8d7b285418843978a62153c1cb468580121d3c37680108ccf1b5c124465f867a197223ec68d08fa1d3a32ec68d0c97002427584f509da270424384730d79192619984ae8ab30ac4383407981e601e2115c1630455151e19889c482870e240a1453788ae1a12153c3d7054d146e02e878089a30bc4268449181da1242274c46509d10bce18282f2859b0b343f24515841e024e109809303c114462bc8120831f0efc0c744ff861e072c13a44ef812a0b6a273c0d3019602c2154c36904c90a9e154806105120a9a259c0eb01ea03c42c94337855a0cda255c0ed08ca192224cc37b08ae0e62241c02b070e09d2055c0ed01550cde22e84da864314dc27389cc850f0c1c182861c84a715741f1402f805e0c8404f4053874a0ed2017c489005e0a24166809f108601143b48117103e01ac37c84830932013c3cb80a1051a211a017c02f033e0cdc04f8333003a1224022824909ea13b424d848708e61be41a98753051a0a1c050804f0362014a017c2cd005e045c3c6402f866e027c2558763003a0ccc017824909da11cc1a9835108b613d424384eb0a1e13dc23780450556002c39f82530e5a0e1c26d802b051a158414384dd039209ca255c11705990cde04f833305120aac00e879f049213ac27a84ed08de121c239833706a60d4422d876f00161b3412984b309b614542ad4337805e027c199824909ea121c37c876e865727bc2138325865a0e0a191c45d0ab10b3624483230fc20b3414687e2859b1f64199824909d6143c27b832b0fbe0b8419283050f060cdc0e4864b0fb90726166875903910cde3c187e904de186c09987ca86570c8c14487e0864b0c1c182804500861f7c4e587d08647027c15583218496096a143c82b0df21dca04fc09f06660b3a04fc75709120c1c167823b13f613d424d83371436027c3bb828905160d6c3f1806d0649027e19b82cf04761d5c4fd84f5093612241438321051a0d6c036804f013e0cac4ef432184ee0cdc12c828e813f1d5c24482cf047627ec27a849b060e0cdc50d832309da11cc02683250fc612ac190809f0e3912ae00e8429004e0ed2191c287048e014c036835b051a0c8c3f143378fb60b3c11d875713f613d424d848904b60a3442b832500d6045c39a4325850e013c191c0a10e390b3e18384fe850f011402182870eee0eac1674321860e13ba143c307060a0114143877682ff01140bf401d867a0cec00e8756863f0aac12d401d803a0aac19d833d066e0c1c23a89df0fb50b3e183877e803b0cec19e835b0a22151c19c8313063e0c84191830705f6197c146828904920c943bb84eb008a143c13d827d059a0b3c32e861b095601a4032829d0a3612b4002846d003a199a255c33d06760d6c1448777051a0c9418f865f008a1444189824909d6143c13e82cf04f613d4243849b0a8e0ce417d804f002a004c0748007000a12ac14e4749874a05ea2a3c3070e96286c3a444ef9066286c3eb437f89de151c1bf477f902e286c3e84777860e1f7c50d88528eaf0c1c3b58a1b0ead1cd6183882314361f4a38ec3070f151bb64e0847e89f7121c27d46eb860e1a8635086ed0c791a8615682b30c7112263bf802f805e186c244469d80e21992333c7f314361f2a122c577048919861b38126805f00bc13687c902721ec232fc307067a0cec3d68a1b0f751976183833d06761f7450d88508a230c1c19e833b09ff1f6450d883e88eb286c12d435b860e1f8450d8854864b0c1c19e833b062b1f8c50d8856805f1f0c3de802f0f920d6c27587c301a20364058802f0f9211d42138211064a1efc18a87b303a212263d7812b0f610c5616686e90a2213fc0e4831504921ee21adc35b08eb1edc09a87b086b7034406c80b10f7a0d6c3e1435f859a1ba21adc4270a1e13dc10883250f7e0b340e486e906be1ecc0e887ae864b109c223830701b20c144e581e104170d9c1c1402f860e0c14017861d0f7d00be1ad823f039213dc27582450f71009e1ed8a06801f1f1432f802710961ea4105830701a20364182847510da02c434e86a1055e21a41448867008a00bc12484eb09ea13dc287848904fa003c19287f903921972017c027060e197c18280d101b211d4058869d04161a8415788690512219c022884b062e00bc13e447584160a3423a88688cbf1f1401387a904160c1c18280a1009a21b414688690dd60abc3784027804e1cd4436447580da1dda013c027060e) (q (ReplayFast.packedGroup 6 0x15422e802d0006280c21f89d301fa01642db85d300c317840d5804d07f501661c284490f7a13ec0444055805a280c02a85a702be08b43274055845a043c3a581b100c100b60018a03088a10fc2248163005a1ebc4e9822d019616a42f1804101760aac1f48600805b058c0b080031406111421f8385005a01542ce859913a608cc06480fd0b26165c0f183bf08c20bf41cb85ab040e166c06285a305060bbc16d4055805a058c0b0800300aa13ec2ec4055805a1ef40168059140500b60b18161005a08b42ce402d82c60584501822d0bce06c42e7400394060bf421f819f085e00b402a878d0c1e1c3433780570082000c35581fd009a00dc19f87170e8a059e103823701920e945074003844a000a02ac42f00aa071203bc45d027a0e140af80f70c9e1f2414d82b30a5e175c0e5405588ba00b4217819f140604f411280550b4e17840b380f305660efc02b84c3090a05ac297830d05c2063c2ff833700ee1584008851900160a720c7c2bb05020a3a0b5c3bf04a5015622e802d085e067c50182fd070a112407b816b0c8e195410c83bf0056063c15582ad0cb60a8c140824b054a09d427f805501a6143428482e1095a10e420082d30cc5063e015845d070a11242ed852f0a561e0c281865b097e09d20b5c2b301ee11740cf838508920a6c297855d01120efc1f1408981ee0a6c29585030a5e1574380802b04ea092c19b82a30e0900b6217819f140604f4222843f070a11240b18461005a1ebc2d485fb0bc60f9c07980bb0556180414082a3054a092c06980cb046e022418782e10802181c2be82e50c26279c2dc408983c614ac29684d30a061524138825d05be181c04484c10bd6081c30940bb81e611842b483110b7214b44f38651143a152430985eb03c60dec26086a509de181a016c46102c60584217819f027a0e1405d859d0bb216042f6858301e60acc02b84d90536133c2c880090a5e14ac26687830a0600440c7845704ea11fc021802c817711840b1842f033e280c21f8385089201642cb85990b3e02ec15582ad0b420a0415182a50496015406980cb046e078c0b582d5017a03b418482750b2614144f385490a6e16aa16ac30f05c210042d1857d05ca16ac4f3859282d7111421f83850a5e14ac2668503031e09c40b5825d0b360b7c1d886510b4616ac16a8592817716641df82190b3e067c17e8445087e0e1405d85a10f06141c297853906220c2c05e80e501da0b8413982370b26097416889e705ba168a05dc599077e167c0cf813d070a0a441f085610a660c4405e80bb0755016602c82b301e611840b1829b0dfe14bc3c185dc80b3058c224828105760a9421f80cb046e078c09e83e700b21bfc1bd83b10bc910be11687b1140608b4087819f0bce1f3c030c74b08ba0acc03085f503e613a4270855d085e1c6a030c2b301e611741c2844902be072c125829b0a5e157403084db0e3d179e22e816102c6167407982b3053614bc2ae842f09b617ba2edc0f706210fee02b83bf07f513be17084ee8baf1e0c22b44fb88ba13ea2d7c0c9046d156e22a80ed040112761b08382881b0bdc05b42018402103203ac0e7061a14bc296849d09461f0c03a440d85d2103418643ab8ac2156c26e84cb04ea115c0c8406180c20eac38844ef850613ba1d5c3ab033915a602b80f303461cd21f4c281054906f608781bd02310b0e16183e88a970ebc197422d836a152c087822c85830b041fa44fb8d021dd225fc24b054510be15d84be87d30a044fa43e587d210bc1f242a385760a0415144bf850214f2218c45d06161036297852d0aba15241f18431118d054e2ca81530b390fee25f83e287c3067c0da83e3077e1662056c04d015901e60d8845d056601e214dc2b308ba0c42056c2010159016e02d829a872f07f42bd42178b7a068c37f403f877e086421f83850ca2279c389874302d60fe422a803f031d000e50e89e701fa078c001407983fa01e2053c43f070a19444f385e7014e1832054c3bf08b6078c04680c50bce081c30682e707c202a2053c3f9042e15a202cc0f308c210fc1c282b30dfe0164188865113ce14b42eb85e50a920fe4206407981e60c4429684a3009a164403c80c10076029a062c21907f5016623086ff056616bc2ed8311072e0134295859100f2140c062805909f609d22dec15702c616f227dc00b0d8e13ec00846418fb6055435b86410d711f6e2f085e90c83015c32047d9881a10c41f147d78c12055436247d58b6e055433a45c982ae058c2e447d382ae058c2df47d182c6055c2e2445789f2115a3e7c5a702be193a1cbc0f3072d1f3602b818e8f9717840af86fc89bf07cc26f47c98e4e193c39187c588ba1dd607984ce8ddb1184188453588c20c2a267c5350566133a254c1fd0d25129e0ea80e2893f13f40b7439788c20e5c18840778566117403b849f07c51296222843f041210b222bc3410ee9104e376874e82830234254814085bb1e0416e43e188ae1294253855d0ae2231c209843107c10cfe07482e9092202b4297852d00761274251833e8f87030405445698ad210322bdc2e9092215ec29b40ad85d212444ec80ac87c30e4c1f0473b8e8219bc157873a8f7b1eac0b185c08f6717640d285ce8f631e343d7c16102c617da364c6c902aa183a3d5c7ab0f5e165c0d285988f5f06ac0d885cc8f57) (ReplayFast.packedGroup 6 0x4c428980ac80bb03fc02e42c980121b8a0f4c2c901090506173814082cf028c055c1e90156059c343430b885209ba184c307074d022613f808883eb0dec0fa40dd819e037404042ef80560ea216fc3ff13d50b760dc83cd07e908ae230822b04e90b4602582d0820b1c5408540f590061c2c42681390f25029607880f50b49007e05288a70146233200cc773108e003c1998489049213ac16e823b05be007c42f861b0fea1e8c082801908d9007e16f8847001e0ccc244824909da11cc27589c105ba007411d874d05f600bc0818665021611b4396835100ca01a4014801b003e0574045421b8076086a16fc3070012002c18a42dd808a010c40c864510c90b6e111838d08a10b6613f82d8805b098c01642d586ca0cba169c30306020bf4394424f86060c0412742d1873a05c2161c3df06ad0a8e2348232853b0cf400484eb0e4227041e2429b84420f34228429783ae0f0a142c3a1073e1142074c0e904060f02141c3ff03c10a06414882701c509de1e483c7065d09d623085da84e70d1c228407f8c3a0a3a02ec05d00fd09c613886e102c6173a138c1610e7d094e1948382844b0d8c1c1402f805e003a10dc00b07260cc424f4217808a010c4cb40a58142029448540bd88b602f2100c1ab0f9907de20284d083eb118445e839883db07b40c841ef86860e3a0f6c555031d04fe09f868483cb051c03c41cb8f160922075c939026625e2056c12f136e250a054c0eb015a02a2086c45f021a08520c8c4630429063e2318398830f1184285416b81f2119418889cf091503ae05680f101d6187a0b4c45d055a1af419b410d8ac60f92006c00d0219059e0f681ef0d2d059607c831082b7056c0b285f7036216720b2c1ad035e16a20adc0410b9e06cc2cb415982b21ecc2fb415982b206bc0d485cc82b311ec020415382b2054c2e1415982b605740ac871e82b71aec0b286c082a717bc0ad85fe81cf018c3bc40d38aae0a3a062c2f709cd030639d80c5018219a2062c2b305621cda060c2ad0cb502f622e845f0e4502ee19a8260815b03e407680f30c2d02ae0f281f503ee1a3a054c64d01ce1a42053c9ff0686096a04bc44f089a051c0a484a680f30dac0924003887e000c51e81231406112428d807902be058430785e10ba601dc04b82ad058617fa04bc1a902c2137c03b4079887e000c51e81231406112428d809702c61ebc2f685d90be6173c05382ad00f1029e0d283bf04320c0c22e8163088a0e1405387830a0e14bc29c86ed0a6a02f407682e104e616c412e82d1052e17c2053c163089201e204bc43f000628f409184490a361c9c39187cb0e9617d405382ad012d029e0d2845d0bb614bc3c1809788921c7c1618a0280f30b0c2f74075851e01861d183b4805b0bb416b4003805a000c0aa81570b4d000e001802d0b2a058c316403f82a605540af8628805b000c091802d00061b2403c803f02aa00b400187d7056611744f385b701ce10fc2248759036201340fe807505c20b940308605036a274c11980c90196081c2808557033101e603c802d00061f5a03cc079007e00b4001845d05fa055410d843f070a1d642db8611036203f432889d30bd206d41fc86410dae178203cc079007d016e04b805a81130bb42c7407982aa00b400182b308ba03cc30887590362080201fc003007e00b4362403f807e279c0018079005a19d203cc003005a171c03c86b2807f00b4001803f03621d6201fc02d000610fc1c2803f01121b1433a86cb0d6e0bf422e82b30ca208641df86b907f205ac29c403f887e00fc044c6c50d960acc2ad8758807f19d407e81b513a500b6001802c806f04b4462402d8b921f4401b816302ae048c01689e70b5a0acc079843f0892085c37687d30a5e06d426489d30466032c0f181990b7a05a40268186806f06c42de402d82ae058c2e58123087e00b40cf805913a603f42d6402d82ae058c2e582b301e6116c376802d0b79000e01f8037000601de391815f0c1100fe0b18161006e000c2f94037807e00dc0018668807f00dc00187a4806f000c01b874102c600dc001860a806f000c03b80370e5e0c0c01f822d0e1100fe21f86f501fa274c0cf8057007d00de01b807700061bd201bc077000608b404481b1087e1a9c39786090e12280c02681fd0606015c01b81670e25022603b8003093a08b40d884490d4e1cbc3a186090e12280c073804d03fa0c0c22a802500ae0fec2ac803705561cdc3898281054a034c4f98147116622c443a88f711460df432f4077940608b40b1800300ee10fc50e81e313ce116c2fc85df0c1a0c0c1df837b014d01de11687bd0006116c0b1843f070a11242fc85df0ba216d418180e7009a0fec15586f705020a9406980cb046e02a4301805b85da100202cc2030af50156076830f0a5e14b426684a303220304055402d8a5a1524297855d03fe0dec3ec4003887e000c01680550f1a274c119822d01fa1aac30780250cde1c3402b81e301ee1e3417e87bd0082013405680370e8a081c38b4055805a000c5018445087e0e14224845d00aa01642d386470caa057c1df864f13a608cc06480cb01fa078c310802500ee176c0e683230a5e0974331851705be09dc142805b0cb501de15582ad07d2196a02cc055005a01643e581ab00ee17d43a581ab056611740b581f309c213a202cc2b301e6)))) (q (q (ReplayFast.packedGroup 6 0xd601a817a81a3033451f40938126076a016c27f0059027e1e582c0801f003c114409d801e0eaa047c00f06c5020e007836e8103003c16d4065801e0a12028c00f053500d6007808e805f003c1a44029801e1142013c00f01c500760078415083a0e041a4832e80370d04193401988e605ba009c39d02e5003e01380190516003c009828d00361d8c3aa87690ede09e43b8401b804e0064146828b001e004c07080df01a2036400d8825103e0a043da83c30cb1006e0138019051a0a2c00d87bf1086218c2ea82c90df21dda00dc02700320a3400780d101be020c009801b003a002434e87c100ca0114399401d801e034406f802700320a34041801b003a0904009802700321f04032835b008a091c005805106360c5c1898335092a21ac237850f08da09ac128827d04be217200ec0d101be009c00c828d0106006c009830700e200743d68a1b0f760a4c31c401d802609e200dc0130f720274035817f092e120428f82c9059e1bac500400f8026009c00c80df060e034408b800f09120b3400e801b066600a4146865d01021dc435084ae805305740cd401b804e006413687690f2e003c0098805005200ec2e940138036009c00c84290026003c00e802f09120a3414580df01a2014c04083db006a19243b440358206003c0cd821b0432011419988428027004c01a409d804e006414688448037009c00c828b0026006c01ac761001e00bc40a801d00260ccc346864b0ff5006e22380d9006a0274007801d005e006c3c487530f2e0ccc32e401b803604d43af401b805e003c00e84890c36027c09a8809003608fc08183a51016011423884b7078a06340bd409d906e1edc1208045013a1e4430d883500361d9c00981670312131c2658441060e0344007802f003a027c081810508ee04f425c83c5057e200411b8152813b111c06c803583be1622009c01303061222009c489006a1d9c007802f001205741ee8013090e13d43468830806b009c00c828d01a2037c2448081005e009c00c84290516003c00e8043020e066c10d87710ed21d1c3b7875306660e7412484eb09da143c239827b04fa0d4c1158351052a0ac4156839307220ea433685a5013a00d210dc0270032002410c831906660cc43cb8845109e1b0c135847f0792210210cc009003a0c1c10c8797108a00ec03686c30b4a168424382ad0a8a0d4a10cc01d0cb9066e007875f100a203400483330492277436141798b4a168415685a882cf00bc0cf844b01be04240cd844101a2057404183f504690576013828d003102ce36e86df05c61b9204bc04303020142013c0270d0200ba034c1ab0d99019607080df01a203641e34027804e042401740498142288a014c84f07262012013c489059a003c04b8103003a067c17080290ed21d4c199868d09d613b427984f70a1e11cc01382890091009e3b4801d004e01d2024c76904760b84147876f07e601140e483b50eda0e6c30d826909621d6c1ae877a80530b8406c80d10162040c00e82fb001202cc199868d0c92199439684eb09da0f6c1e6806900ca01b44e0847300ea08641df874f06a20a240ae802908b6202c3c483e300920932059c305100a1e5c050803b0b7616cc17185b4812f02cc1668103001e0b8418383050762109c0b381b5040e05e4137831504ca0a1c1ac809707c220143cb884f043620fa1f0c0090206007411d83330d1a1cb427584ed13820c9c239874f06a205743fd839d1015025e3b4876f0ec2025c3b541678166109c1d982cd001e0b840b3826f0c360b1c0e2818d079a1dec3ad812d0ebd0f3600e8009078a12e424284f300221a34402803b0f2d059e1d980d105c2037c183844b060a02040b340b385c2037c220830701a2112c1828237079a020405983b302cf07141f0819c8167037c06883cd0102110411b82e101b202cc2448447060e0c1429283dd02ce07741f0c9cb051d0f763b3806d10710f3622080d1046e0fcc3c282e1089a111c06f84410896067402983a5085a0e04197825906990f2600d846c878f0a043b8806b0f810f0e036806f0ec50a7614e868c813f0024005809e84f7011413d4395804a10ca1b8c4730e7a06341b8403d81ee00f21b8c3530da6004a074c4a301d10d5e1b8812486ab03ec50880ae86870e2c19f427d808a09f2006c4f9001909ce1ab831306a908ae1ca83dd06ad08a61a18272839f172436441b78d42010204bc23b073a08aa03cc09700f103e61638a3680bb06dc02e40a581f202920d3c1a70451024604881ce861f103c18743c18c7e0dec32143ab87d60fbc228437f86a2092418ec31d06fd0ea602283998d3e092200fc01f14310c86035806f11290596232816483530efc0d483e282cb0c840b2422b86661a3419d8576828303dc1154035811a0fdc17f8141082215c42b780c70a9e00d41cc43a789aa090a0f4c1c303d100361a0800c873f0be4137439781fa157a1c2c387030d0df623482070b5e283a11cc2f504dd06e60dc83cd0332032c11c436f81f6135a1b2c58903390d8e1b0836308a10ca6501832f06ce053a0d0c3290342069c0d186e0867f0eb41974337819a053a16ec46b05b9068631f81a10c9d0ca63688647035a1bf2191c12502420dbc0ee431584ae0ca41324311893a0542186c0db02a10b9e199833d0ccd09e613c817e81ff155c29f40ad83c6) (q (ReplayFast.packedGroup 6 0x3e601f812281c7065c0ca811881b7109c00840d5858a0b72068c0e70051032618483d3065d024e196812680ab03cc2ce403f80aa00fc049839701fa000c0a780d507f90066071812d129622244a48019129d024e02a803f0022024c2478119022203240a78445140604d41d2851481930324068824703420b1409e40c984e2000c3d8814f01f2035406680d10162091c146813c8127015401f81170022075409b814a810703ec09c8082807f01540498011025208b40bf8119022200fc2af80c9019a053c501813513e6084201fc1090006053c06d80cd08f200fa094c0550022083410983ff0252123c08c8111026a053c06a81e113e605ea09ac343000504a6008821300aa045c0a68003071a0d0a03bc407065d015603b8055072e004410289e70df6049a02ac12900aa0462071c9a7134a227c00c89aa80ab051c088810900ee04a411680930446004414b805508d6027404f89fe80ab287c01fc7bd02b2015409c89a5113e26ac199868d003213d44d3848704b200fc07140558022078c47188e910f623ac199868d0726006427688e508e6151c19c825902de239c33486210c8e08ac02a82e906fd04a603b80930446004411781c1000601941da820702510416111800f04ad020e0bc80831106041448f40fb82be05e2071c03b0029020e4588139124101de049801101c6058407d8011041e046407d80e300ee05140418085051a139a07dc07701c603ec008811703aa0ff2071c07701c60464008820d023e084c1118111028e062419740f9834a06bc09a40e3822e070c0018151037603e203bc0930022038c03b8161841228241cf40778446004410781d1023e075c03b811902ce07140b0813e82bf21d44568105116101de008820f023e0424088810f065e0ebc03b40e38022083410981d1023e075c071811902ce057c0e24167837a039c001830d0339038e008820d023e084c11181090222043c0a380e302cd0626210806482f3228c09c88fe81c7119c03bc2470f62038c03b813482df22bc43d4159915204e448e4093812600440b78179084605fc0ac833713a505fe08b81c1000605320bcc01102de08b424e8383044a053c19680d5019a05ec0f083fd042105be10582070cc104f609e816f0d9e01b4095887a82e7238c095894882df253409588e6827b22a4095890281270044111813d02b20464087816f029e03540668173016210ac1c1820f044a0cb40bd809282e708341098423006a0a0a0b7c799002104f600881170279039e1ea83d1065d0306060816301ce05e200cc00b0d1a1cb42768163003105861c6838b0a95057e23383ed01020cfa0a9c36d005104a6504830a80ef1f1403b8161025104fe1f683f1005104f6213801103aa0c441098137819a0ff209ac5d902c61bf2094c1630be503e607c81c481c700440f1815f02c205fa070c5e10b4e1f1430440af8eca1fb409f883a807f01b44d44011802200fc07080b7015e128407140af815e0be41884011802200fc08c803f036a070400180e1026a038e094819b01c6069c0958953020a254209ac66102a6082a070c03f031204d40d181a7027226cc08289ae8023048c0b9813d007e03840d181350022077c0d34135914204e443e40e1826e04d4070887f117605bc47c417382e6048a0d3c8f3020a23b2094c129026a22d44628877020a230a0b9c03f02e614a40a68003075a1272008c00902de004420989ac82e719841b38223007e082c1ff81a701aa05240ee841d02e600a401a83d5065d03860af80e0831304dc09a887f11f622ec47c81058312055c08241a3917204e4499419b924a04ac45c4159871a076a071c88b025621f201fc159022e23040918117007e08d40ac88c1021e0d540d0403f8336056408b88c101c604ac09a84a1034608a41aa803e8337056408880af03b6053c246820a815f035406680ae82b3045c0ac8235033607a4151869b046208cc065843d08d6089c11f8139114200ec10c87aa847f045c11f8234844f09042e0821980a606620f4c1230337045c0ac8235021e066c34d823308d61ef20cdc159021e045c0cd41df827200ec450419b83d208d20acc117021204540ac82a3046208cc24e820b0706089412980c90196033421e832d03be053c0be89f882b3056409140e38942045c0d180e310fa22ac0358a1f007d038e0948135044e038c4524159822e05640cd8117021e07a650f81a08337238444e89a11336246c01d83330e5a0864005899f04b226720acc10f0222045c0cd81a1044e07a40ac80e182c612a4070419b83b6068c0a28367033508fe47988f511da0cc41c989e102ba13b419d847311de0b0c12c88f0846b08fc09b813511d5068e11a8129026a22fa0d0c1a1048e05840b185d90346173a123c24702c21f3a123c59d02c6193a120c16302ae16b410185ca847f238409c89a2846b238409589468453222c0358904843701b4124839909ea000424386c2843301b43c5824283b7000c1b0833f0939069e188815100060e3419f419b84460ca40b98382831304140b1868482ff069c2f04173883a01920b7c009002211fc24389c109ea042c189824882cf0194197415d8666199a082c009067a0ccc0824153843a11a401a837c820b12d41a8815509f9038e0c285cf02aa1aba070c15f02c61b8206fc9690142232a06cc40104c9) (ReplayFast.packedGroup 6 0x13c429082b500da1d4207ac0f50d19057613f82d281eb271c12740d1800607d2026c0d102ba0d140f28a0302ea0132013c0f5004d04f607a813c82bb03d40c8405f81ea017a0acc0f502b102ae07a80aa826b03d409a401181ea004209fc0f5027d003e07a800e813b03d404e408f81ea023a032c0f500c9032607a89f8805303d4014408d811a032200ec0f5003901ce15e83cb00e500be0178118829f010c0c08a22828f1074210889b02732244093c13b10f10456001890a81bb0cf406e40f5824e045400181390ffa03d414e875c8273000c08a8127067a03d41998221043a1d7400486490da618ca093c003101d048e00486c28237000c4484113800625da00dc23d0035015610382de8077015401d40f386620572078c9cd028d0046224801081cb119c0ce4023804611b2038c3df00e22832071c2910d51038627584f509da2704243837081bb12ec39e40a38146288a06bc931124604cc45b40d58c3209ba067c19b031206bc0d6862e819b03c415883bd03661ad205ac89900da245a049c0b50dbd009e0c9802703b2024c0be40c985ca044a05ac1f90cf902ae221843b027102a606a80e0814b163c5048127080a0b5a02ac0a500a900ee052803b01de17ca040c34704ad00ee05280550c99006601d83b10152105420e80ab04420e0400c832f01020592055c0ab00760ec41d980a9082a10740e28381065e095406e8160815700ec1d883b30152105420e821d036a02ac224845902c902ae0b08381019102a61f982ab0076109420a841d084e067c1638003016a071411080a908b2068a054c375016e02a400f80ab02dd02d600182c700760ec41558425083a109c1ba821d036a279c11b80e5019a007c1c0801d01e604a40928749142e02d40f5896f125222444bb8939023611f205ac6710d12053c345403b864a094c13683b5024614ec10580d7019e02d401d405581ee0152060c0c101c5068e00c802883430f54040419d867e09dc0404197832e01020bdc00302f505261b58148802310f4008419588ea04620b7c6910d4e05bc34c412f800604ba079c67d0cfe03cc33d4131804a19f206ac1fd01aa07ac34340e38262038a079c0f3070905be1c3819481e703cc0b740e181aa038436a4149829204920cdc041031206cc31341978cf206cc30a418791ae01b443c4145925e263439e8894810f021c44940af831a0712055c01f028900ee05581150ffe00ec0574165832e096a055c21d043e02aa05cc0b9051d05160b28693028a061a0c8c1910051065e04781ef0051065625981ec832300bc1c7405f80be0a9421e8443089203220c4c6af0d7e06c4314416780120cf40b3417f8006232a0bdc0f7072900ee3b287ff00761e3a0bcc0031232240409988a6825f232c49b812f12c505ce0bc817b02e619320bdc1b1035a1c920bcc0410dbe06cc31e4173835e19aa0aec249063a05720b7c0f701da164a0b3c54306a1057e1d8832e80df27dc037815e82c7009446640db8006036a0b0c0a702b2096a0afc9670642244a0acc029001e0f620abc3a7056d0556001898712de04ec467406f80e201bc44041538086195a0a7c389030d052e0018966828f064410a80bd0e8105161c483870ce504f60c981d3004d00fe224803e8273023c20a8382826f109c151413586d2054a098c20303f21b92091c3f10245034611080d0825b284c137412b92e604ec46b412994060542091c3ed011e152a089c003095503fe001856481ab07cc06a40fb88be06a207cc003093100b6202802c805f042401740eb84c601fa064c0c90051036606c832e805f045401740e3818219e40fd868281c307c433c40d583ce07e433b40ab81aa02aa06dc8cb12da04ec4b140ad815a000c075813081ab07e410181f10e1d031600188db0276264a060c1f303fa07fc34b40839276233c099898680ef0ccc198898680bb000c2b3405b800615d202cc2a1051d01360f0840300ed00fe221837301cd00de10381c4806b11ac04f40198702039a008c0e30069000e07c800300ba00fc07c804d0006016400881b502320e5c0e780c1040a03540d8808305ee09bc1ab803702e60ccc00c405981fa06d44e9843d0022279c1028383065a05f40628198800700fc07c804d072e073c001811902121bbc09a825a800703e410e8011009a279c1cb80030245014637d8382809b00fc07c821d002201442348207147a013402c81b50232044c02d8159018203540d881cf0b1206e206ac77f02c6055c2ca40c18b7a1d62041c259143603fc29e405b80220e0420d81db01a1016607c8051007e11a451e805902320424377825b01c20b140e7405981f2014401f805908d228f4026811701050136095804c80b3036c028404d8eb21dfc02687d480a303e4094805d01aa00fc0e7812900a203e40da80110422078c02c879f0eb21dfc0d88053076a14fc0ac805b0182013435186a705c603ea028c0f9093a0e0c11286fb08d60142094c12904b60b1401f81cf025a04640848135858e038202cc16302ae16b42e580590b8904b600180f9043a0044091c22f024504ae0b181570f5104a601f80f9043a00443778119045e0704001812380ca0ed2088c5d3004a19fa07dc6ad08621a9a01bc0fb006e23ea07dc12b02722552070c0fb01c2055436286b70f8a18b207dc16302ae17142ca87c50b7d))) (q (ReplayFast.packedGroup 6 0xcd4008824909d6009c4ac811b119a24a40838043004702ec0048022804f000c0c1813b1191004600f81550006005c05b8010803f0ecc00a800d0006036c151818502b6058c03f4011874a16241ff8749031a00440aa8003002e0cd40568015001a045c0da8101004e052401f802904de007c0a38a1304360d3412c8144806f28240d08036802b0074023801502f2045414b8429084200bc1d8812c808f000c00c8017033e102c00a8917114e04cc0c58881121a045c26380f311fa276c05d89e908f900560018039002d001e1738884800b235c46d8879000a011c24384f50d1a233a002c8db11ae21e40c38787119e001408b88ca800b1a34276847309e2148427a848706660f7c16182b90d86005410d846101da0014003808b0136023a023c123116d00e609d88a68067007400bc9930072226c0198931002e2372019c117006500e6019811700ee261c44d8261126100ce01c898f1232226c4b6806b006613d424386cd04b2262201cc89b12da00e449882c9090e13d40194039807226244b68919130e226c1a582ab00d6264c1ef80e702ad00e64c9889b12da01dc03840338486261a00bc33d006600e40048103102601dc4c3823b0c920924173863308b613ac4e0873d0216015c033854d0aa613340638201008e005a039c33d017d01460e88177024208b405c404b8096173c039867905ea1b7c06186e4809701cc33c86df0db20074370800300960142039c0910dbe003437285cf019a18d407786d90dc20e1c04f80b300e61b6c15780750dd9027e36f800d0dca173c066863501de1b64370838701a1024602086e10db20e1c00686e5019a18d436f857900eb14c42a780f880a3173c137825d063e0352025c099049619e436f85cf004a1b6405e8482807b0064056403b815e00a2016c03b0079008637a85d10d620244378401d80420064025801d02310086028801906ea0f6c16283b30096094c1c1820b0232021416a807506b204244ff826d0522027c0168453000601bc0608099081a083c0e380dd12fa26144c088931276008415b851d0a46148425e84870a82047400a814304e503760ab898d1226037444a40c184260304292897481d3288c02180e881d7225c146889481d301144cc89450266237a073c29113fd039611d824481030a7c04040dd8666032e1cc80010c6502560018961119204cc49a40838006020a039c09500e6032c1fe404b87620c92009c04b002502ae147826f04fe186203fc19700fe06c405540cf87420772047c0f7061d00d60e0803480eb006409b808f04da01d2047c46b019e023c1e58194819f11ac06740c385d2030a06ac38708c20732067c27707e9033617b80f48193029406a401b8206006a029c03100a5030e0bd8491018603a429640bd8afe15ca05cc20f001a0832055c623035a1a5204ec0b902fe016c001812f12d2013405080bd01560cac213849d013902f60018965009a259c447896b0666086a05cc26d00b502de19a856c8163000c447404d8006242201fc417083e00a2018c04d085202e402684290062081c0694031801a18ac0268429084e00c407383d701d600fa018c04d084e108400684290832033422c8031016226e41068101027902c601780e4809b0e94213871d085209bc0068749058e04042c483a50eae108420c8011019a04d40268a03023200c409e40af853e056203fc6230c2e06bc30a403b937e09d2006c00d084a109c05b400d801a0ecc17c80c901fa279c05b80cd0076032417c80b7019a10642108003001a0aac1d980fd13ce026401780af02be18c40fb83d700fd02be4b6890912ca223c19a821a80770aac0e283d707aa27fa006c3b305f2032407e89e7016200340b987230e4a17cc05b80cd076e08e44e1825d0ac21c6426e89b4801b000c1d982f90192279c07e8099016e08242108419019a1624006898f1302235c489895d066a04cc0a7893d12ce04840e2825b07ae0412006c2f913ce03f40588003076600ec144825905e6035400680bd0c61003600680af0ae900362ba80ff00ba045c03b80d701c203741248169001a25ea05ec19f02b6046406a810f00ba05e4067806b0282193a058c00305f202f4078816a811702c404540c78162031a078c1e3016d02f607e83b313ce000c17c840b013202f2066c421083200a205ec03b02e603c4271854f09ca1374270855d021a02f426d80cd01f61c0c0e282bb12cd033635a8435019a16940ae8652821b1d043058731145226d2066c10d0d6a033421a83bb0772058439786090e6e00ac1e782a682c30d3c0c7837702ca05742fe85850b0e05820b2c7290b1616340b0c2bb064e262c29382ea82bb00ac51540e593aa09ba064c15d05f2000c222843f089203f44f384a509ce00bc08c81e50b120664064838b01ca18c42ba415d889203f44f382f9094a0ecc0e2811709ce0d9207ec2f901eb139c2b540e180120cf407040bf867624b2058c2ff05fa0c0c39582ed000602c407a830305fa1a6407e8269017e04cc0ae80a50fd503f613780ab02ba0b5a05fc0f50f8e028443740b182c20bfc17e83030e5602541698437017e099c05b84930162078c32980fd0e3209fc14782ab057a1cc40d986f282c30bfc17e83030e56025416982f105b103d63be87a702c21e6c07a879482c3096418082fd0f421e543d383330492) (q (ReplayFast.packedGroup 5 0x241c00b890d066a0034007800513c213ac27a84ed098a121c2398011003309644874011922e1b3439c806903620b440308910801f0b14002c00f000a00440dd80110032003c002811713e228dc0e181bf0e92007c05c802113e60a0c1da4021946e00841ab812504721bea010c12902a2047c1d1805f014d007e05683230a22033c0944015911a19944934011801e0214002400f8006235c007801d002e04cc49e80110296000c00e8017010a244c037800d00a20f040c0895c8023000c46b8895001e007400b8133127a2604028823b13c2257427581071226045c0218023125d003e0018033000604aa003c0030271001600282ab001a000c453801d002e05e409d811500a222044868907066a0924275850f122e003c04c800700220134037819507be0a4406e4011822e038447e400f800604ec08a8213000f001c510806113fe038c4884007838200d40ca4005801a0014036801d0556000c00b800f022e021c05a8551110a001c081833d0e0e0ddc07283db0f39003e001806e800b0aac002800d0006003c00e80170022103400a82f700c209bc1ed8397041e096c00f8315014e0654204813e803f000c14880ab01ba020a00ac2f7051d0046312837b0c41001600182ab0009003e0068003004a00cc2d5837b0b4d003600a8011001e003400f804b00420ecc02081b70112009c15986f50ba2024c17786e6804f185431e808d0c75008600f8011001a000c054820d1199007e00a82ab00220bd400e800f00aa034c00188cf1192229c0c38152802b003c00a85970c7e000c008863d005a00ac31b4015802a0b14144800f0082004417a8003003a005c46c88a711b6233c46a89e10662011427580a31446131428788cd00622324009839d02e20d7c37481c70356234c16582e5119628240108459022e053200ac0110006235a008c2f5003a003c0088015003d0046006800f00220034007802705660ecc02040278b2e009430a401f8006005c006811106f204ec4b9898b006225744c089130086012200ac00f001a0044001801d002e04441bc813b02660bd4155828904de05ac0258055141205e40568083127e00c405080e8802304c42e8400f802a0ecc0088429084200c420c842704de009c08b800f003e00dc1ab400f8006109c00b841900621084205805d0106025407f823b066a1a3407984eb06ee00bc0078028805f109c001842901061a3400b840b01e60ddc2758335047600c404a826f08420ec419781350052095c0408058805327040838073064e035c0b6873c804f00bc00f809d0302025200fca1300ca0e8c05282a88023007400a8003002e007c08b81550476) (ReplayFast.packedGroup 4 0x74002800100160a2414680030192016a001c00d001e288437d8005051a0a24006826f04ca0364052878100790006005801d0006005c0318001022e00440038155066a18cc0048929027622da008c00b003a018c00081bb0e9206fc08b8005051201ec03e828d01720a6410984210832000c0088005051a003c00180170026224c4c28083119e25fc495895b1306085c1988079073a059c050804f00ca00ec1bb8495003625ea009c003000a0aac00b8335002a010c1cc801301d6028443c40138006072c3328025116d00060028003002e01344b280b1066a18cc146800101be0e62008c881121a199447e400b803a000c00b80050022002c12c80128017000c00b80110032002c093811b0017000c00b800b00d6008400f8112804301ac0058003002e031400fc3310c66055200cc00300720452009c00311a204ec4b84011801e0014001828d00a600444498083119e24344c1895b00d606040218097092a131427b850f051225fc0e4801312fa071c50440118006005c00289e109ea121c00f80111102018c3668018803f000c0078005051a005c4f084f509360cd4029802100d6007a010c097119222344af80a10195007e00180050aa2224c43c805d00a222340c08043051a012444b401180062204001817900a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15356 : (runProg 6 (evenMask 217) (s15356,get4 s15356 0) p15356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h100 h102 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s15356 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6360 u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1519,(R u127 Z3162 127),(R Z4892 u72 72)⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R (R Z6734 u68 68) u74 74) u88 88),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,(R u106 Z2112 106),Z3352,(R Z5113 u90 90)⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z7068 u74 74) u88 88),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,(R u63 (R u15 Z2420 15) 63),Z3668,(R (R Z5629 u103 103) u120 120)⟩,⟨⟨Z1291,(R (R Z7526 u88 88) u98 98),Z1291,Z1291⟩,(R u102 Z2787 102),(R Z4005 u72 72),(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6458,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u122 Z3216 122),(R Z4918 u120 120)⟩,⟨⟨Z689,(R Z6837 u68 68),Z689,Z689⟩,Z2229,Z3451,(R Z5183 u112 112)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z7170 u74 74) u116 116),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u49 Z2516 49),Z3729,Z5745⟩,⟨⟨Z1395,(R Z7640 u116 116),Z1395,Z1395⟩,(R u122 (R u113 Z2943 113) 122),(R Z4745 u72 72),(R Z6083 u70 70)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z6540 u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3251 127),(R Z4977 u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z6935 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u100 Z2276 100),Z3538,(R Z5496 u120 120)⟩,⟨⟨Z1153,(R (R Z7408 u88 88) u116 116),Z1153,Z1153⟩,(R u49 Z2610 49),Z3797,(R (R Z5869 u112 112) u120 120)⟩,⟨(R u84 Z1438 84),(R u63 Z3036 63),(R Z4802 u72 72),(R Z6152 u74 74)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z6620 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1896 u38 38),(R u63 Z3272 63),(R Z5047 u112 112)⟩,⟨⟨(R u79 Z755 79),(R Z6971 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2348,Z3616,(R (R Z5539 u90 90) u120 120)⟩,⟨⟨(R u22 Z1197 22),(R Z7499 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,(R u113 Z2727 113),Z3863,(R Z5980 u68 68)⟩,⟨Z1499,(R Z3093 u58 58),(R (R Z4835 u72 72) u120 120),Z6276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6372 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1536,(R u127 Z3166 127),(R (R (R Z4898 u72 72) u112 112) u120 120)⟩,⟨⟨Z618,(R Z6781 u68 68),Z618,Z618⟩,(R u122 (R u106 Z2165 106) 122),Z3380,(R Z5134 u112 112)⟩,⟨⟨Z917,(R (R Z7083 u74 74) u88 88),Z917,Z917⟩,Z2467,Z3684,(R (R Z5647 u112 112) u120 120)⟩,⟨⟨(R (R Z1310 u18 18) u58 58),(R Z7537 u88 88),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,(R u63 Z2815 63),Z4049,(R (R Z6048 u70 70) u88 88)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6476,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1629,(R u122 Z3222 122),Z4955⟩,⟨⟨Z694,(R (R Z6889 u70 70) u74 74),Z694,Z694⟩,Z2241,Z3458,(R Z5188 u112 112)⟩,⟨⟨(R u22 Z1078 22),(R Z7309 u88 88),(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R u113 Z2530 113),Z3756,(R (R Z5824 u103 103) u112 112)⟩,⟨⟨Z1401,Z7680,Z1401,Z1401⟩,(R u113 Z2956 113),(R Z4749 u72 72),(R (R Z6092 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6558 u98 98) u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1737 u2 2) u38 38) u42 42),(R u127 Z3257 127),Z4989⟩,⟨⟨(R u79 Z742 79),(R (R Z6946 u70 70) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u100 Z2288 100),Z3566,(R Z5506 u120 120)⟩,⟨⟨Z1171,(R Z7424 u98 98),Z1171,Z1171⟩,(R u113 Z2635 113),Z3823,Z5890⟩,⟨Z1452,(R u127 Z3049 127),(R Z4811 u72 72),(R Z6164 u74 74)⟩⟩,⟨⟨⟨Z576,(R Z6680 u116 116),Z576,Z576⟩,(R u104 (R u102 Z1953 102) 104),(R u127 Z3294 127),(R (R Z5051 u112 112) u120 120)⟩,⟨⟨(R u15 Z760 15),(R (R Z6979 u70 70) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2364,Z3620,(R (R Z5564 u90 90) u103 103)⟩,⟨⟨Z1235,(R Z7508 u88 88),Z1235,Z1235⟩,(R u113 Z2738 113),Z3873,(R (R Z5992 u68 68) u98 98)⟩,⟨Z1504,(R Z3097 u58 58),(R (R Z4846 u72 72) u120 120),Z6288⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R (R Z6392 u88 88) u116 116),(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,(R (R Z1551 u86 86) u90 90),Z3201,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R u15 Z634 15),(R (R Z6795 u68 68) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2189,Z3397,(R Z5144 u112 112)⟩,⟨⟨(R u84 Z950 84),(R (R Z7089 u74 74) u88 88),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2479 u40 40),Z3701,Z5700⟩,⟨⟨Z1366,(R Z7562 u88 88),Z1366,Z1366⟩,Z2866,Z4703,(R Z6060 u70 70)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R Z6496 u98 98),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,(R Z1653 u88 88),(R u63 Z3237 63),(R Z4966 u90 90)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R (R Z6898 u70 70) u74 74) u116 116),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,Z2252,Z3465,(R (R Z5427 u90 90) u112 112)⟩,⟨⟨(R u22 Z1085 22),(R Z7318 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u49 Z2542 49),Z3761,(R (R Z5833 u103 103) u112 112)⟩,⟨⟨Z1410,Z7723,Z1410,Z1410⟩,(R u122 (R u106 Z2997 106) 122),(R Z4757 u72 72),(R (R Z6116 u74 74) u88 88)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u42 42),Z6572,(R (R Z483 u2 2) u42 42),(R (R Z483 u2 2) u42 42)⟩,(R Z1788 u36 36),(R u127 Z3263 127),Z5010⟩,⟨⟨(R u79 Z746 79),(R (R Z6950 u70 70) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2303,Z3579,(R (R Z5518 u90 90) u120 120)⟩,⟨⟨(R Z1180 u88 88),(R Z7434 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R (R Z2670 u20 20) u36 36),Z3830,(R (R Z5955 u68 68) u70 70)⟩,⟨Z1478,(R u127 Z3057 127),(R (R (R Z4822 u72 72) u90 90) u112 112),Z6244⟩⟩,⟨⟨⟨Z585,(R Z6702 u116 116),Z585,Z585⟩,(R Z1998 u40 40),Z3319,Z5090⟩,⟨⟨(R u15 Z764 15),(R Z6987 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u102 Z2383 102),Z3637,(R (R Z5577 u90 90) u112 112)⟩,⟨⟨Z1259,(R Z7513 u88 88),Z1259,Z1259⟩,(R u113 Z2745 113),Z3878,(R Z6012 u68 68)⟩,⟨(R u22 Z1508 22),(R u122 Z3110 122),(R Z4854 u72 72),Z6314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z6436,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u122 Z3210 122),(R Z4913 u103 103)⟩,⟨⟨Z671,(R (R (R Z6803 u68 68) u88 88) u116 116),Z671,Z671⟩,Z2209,Z3417,(R (R Z5168 u103 103) u112 112)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R Z7093 u74 74) u88 88),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,(R u49 Z2512 49),Z3722,(R (R Z5728 u103 103) u112 112)⟩,⟨⟨Z1390,Z7621,Z1390,Z1390⟩,(R Z2883 u40 40),(R Z4738 u72 72),(R Z6066 u70 70)⟩⟩,⟨⟨⟨Z364,Z6516,Z364,Z364⟩,(R Z1657 u88 88),(R u63 Z3247 63),(R Z4973 u90 90)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6921 u70 70),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R (R Z2268 u36 36) u42 42),Z3505,(R Z5451 u120 120)⟩,⟨⟨(R u22 Z1092 22),(R Z7400 u88 88),(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R u49 Z2596 49),Z3765,(R Z5858 u112 112)⟩,⟨Z1427,(R u63 Z3019 63),(R Z4766 u72 72),(R (R Z6132 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z6590 u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u104 (R u100 Z1849 100) 104),(R u63 Z3267 63),(R Z5043 u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z6955 u70 70) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2343,Z3594,(R (R Z5534 u90 90) u103 103)⟩,⟨⟨Z1190,(R Z7490 u88 88),Z1190,Z1190⟩,Z2700,Z3856,(R Z5970 u68 68)⟩,⟨Z1490,Z3068,(R Z4827 u72 72),(R Z6256 u98 98)⟩⟩,⟨⟨⟨Z591,(R (R (R Z6717 u68 68) u70 70) u88 88),Z591,Z591⟩,Z2095,Z3326,(R Z5104 u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z6999 u70 70) u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u102 Z2394 102),Z3649,(R (R Z5584 u90 90) u120 120)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z7520 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u22 Z2766 22),Z3882,(R Z6022 u68 68)⟩,⟨(R u22 Z1514 22),(R u63 Z3128 63),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z6340 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6362 u88 88) u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u22 Z1520 22),(R u127 Z3163 127),(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R Z614 u74 74),(R (R Z6746 u68 68) u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u106 Z2115 106),Z3355,(R Z5114 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7070 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u63 (R u15 Z2421 15) 63),Z3680,(R Z5639 u112 112)⟩,⟨⟨Z1294,(R (R Z7527 u88 88) u98 98),Z1294,Z1294⟩,(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z4007 u72 72),(R Z6040 u70 70)⟩⟩,⟨⟨⟨(R u22 Z250 22),Z6460,(R u22 Z250 22),(R u22 Z250 22)⟩,(R u127 (R u79 Z1599 79) 127),Z3218,Z4919⟩,⟨⟨Z690,(R (R Z6885 u70 70) u74 74),Z690,Z690⟩,Z2236,Z3452,(R Z5184 u120 120)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z7293 u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u49 Z2517 49),Z3732,(R (R Z5747 u112 112) u120 120)⟩,⟨⟨Z1397,Z7641,Z1397,Z1397⟩,(R u122 (R u113 Z2946 113) 122),(R Z4746 u72 72),(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z6548 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R u127 Z3253 127),(R Z4978 u90 90)⟩,⟨⟨(R u15 Z732 15),(R (R Z6936 u70 70) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u100 Z2277 100),Z3550,Z5501⟩,⟨⟨Z1154,(R Z7409 u88 88),Z1154,Z1154⟩,(R u113 Z2632 113),Z3799,(R (R Z5870 u112 112) u120 120)⟩,⟨(R u84 Z1440 84),(R u63 Z3037 63),(R Z4807 u72 72),(R Z6156 u74 74)⟩⟩,⟨⟨⟨Z565,Z6656,Z565,Z565⟩,(R u102 Z1905 102),(R u63 Z3273 63),(R Z5048 u120 120)⟩,⟨⟨(R u79 Z757 79),(R (R Z6972 u70 70) u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2351,Z3617,(R Z5540 u90 90)⟩,⟨⟨(R u22 Z1198 22),(R Z7501 u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u113 Z2731 113),Z3864,(R Z5984 u68 68)⟩,⟨Z1500,(R Z3094 u58 58),(R Z4836 u72 72),Z6280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6380 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1542,Z3177,(R (R Z4899 u72 72) u112 112)⟩,⟨⟨(R u15 Z621 15),(R Z6782 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u122 (R u106 Z2168 106) 122),Z3392,(R Z5135 u120 120)⟩,⟨⟨(R Z940 u20 20),(R (R Z7084 u74 74) u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2475 u40 40),Z3686,(R Z5648 u112 112)⟩,⟨⟨(R (R Z1314 u18 18) u58 58),(R Z7557 u88 88),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,(R u127 Z2847 127),(R (R Z4633 u103 103) u112 112),(R Z6054 u70 70)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6480,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1630,Z3223,Z4960⟩,⟨⟨Z695,(R (R Z6890 u70 70) u74 74),Z695,Z695⟩,Z2242,Z3460,(R Z5190 u120 120)⟩,⟨⟨(R u22 Z1079 22),(R (R Z7310 u88 88) u98 98),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u113 Z2531 113),Z3758,(R (R Z5828 u103 103) u112 112)⟩,⟨⟨Z1404,(R Z7685 u116 116),Z1404,Z1404⟩,(R u113 Z2958 113),(R Z4750 u72 72),(R Z6106 u74 74)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z6560 u98 98) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1765,(R u127 Z3258 127),Z5006⟩,⟨⟨(R u79 Z743 79),(R (R Z6947 u70 70) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2295,Z3572,(R Z5507 u120 120)⟩,⟨⟨(R Z1176 u88 88),Z7425,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2636 113),Z3826,Z5918⟩,⟨Z1469,(R u127 Z3050 127),(R Z4812 u72 72),Z6236⟩⟩,⟨⟨⟨Z579,Z6684,Z579,Z579⟩,(R u102 Z1958 102),(R u127 Z3297 127),(R Z5052 u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6980 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2374 u38 38) u42 42),Z3632,(R Z5572 u90 90)⟩,⟨⟨Z1236,(R (R Z7509 u88 88) u116 116),Z1236,Z1236⟩,(R u113 Z2739 113),Z3874,(R Z5996 u68 68)⟩,⟨(R u22 Z1505 22),(R u122 Z3100 122),(R Z4847 u72 72),(R Z6295 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R Z6393 u88 88),(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,(R (R Z1552 u86 86) u90 90),(R Z3203 u58 58),(R Z4903 u72 72)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2191,Z3399,(R Z5145 u120 120)⟩,⟨⟨(R u84 Z952 84),(R (R Z7090 u74 74) u88 88),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u49 Z2509 49),Z3703,(R (R Z5702 u112 112) u120 120)⟩,⟨⟨Z1370,(R (R Z7564 u88 88) u116 116),Z1370,Z1370⟩,Z2872,(R Z4733 u72 72),(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨Z354,Z6500,Z354,Z354⟩,(R Z1654 u88 88),(R u63 Z3238 63),(R Z4967 u90 90)⟩,⟨⟨(R Z720 u74 74),(R (R Z6899 u70 70) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2261,Z3467,(R (R Z5428 u90 90) u120 120)⟩,⟨⟨(R u22 Z1086 22),Z7351,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u49 Z2544 49),Z3762,(R (R Z5835 u103 103) u120 120)⟩,⟨⟨Z1413,(R Z7730 u116 116),Z1413,Z1413⟩,(R u122 (R u106 Z3003 106) 122),(R Z4763 u72 72),(R Z6120 u74 74)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u42 42),Z6580,(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,(R Z1789 u36 36),Z3264,(R (R Z5032 u103 103) u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R Z6951 u70 70) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2305,Z3589,(R Z5519 u90 90)⟩,⟨⟨(R u22 Z1184 22),(R Z7441 u116 116),(R u22 Z1184 22),(R u22 Z1184 22)⟩,(R (R Z2671 u20 20) u36 36),Z3831,(R (R Z5956 u68 68) u70 70)⟩,⟨Z1479,(R u127 Z3061 127),(R (R (R Z4823 u72 72) u90 90) u120 120),Z6248⟩⟩,⟨⟨⟨Z586,(R Z6704 u116 116),Z586,Z586⟩,(R Z2001 u40 40),Z3320,(R Z5094 u103 103)⟩,⟨⟨(R u15 Z765 15),(R (R Z6989 u70 70) u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2384,Z3639,(R Z5579 u90 90)⟩,⟨⟨Z1260,(R Z7517 u88 88),Z1260,Z1260⟩,Z2750,Z3879,(R Z6016 u68 68)⟩,⟨(R u22 Z1511 22),(R u122 Z3113 122),(R (R Z4855 u72 72) u112 112),Z6316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z6438 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u63 (R u15 Z1573 15) 63),Z3212,Z4915⟩,⟨⟨Z678,(R (R Z6804 u68 68) u88 88),Z678,Z678⟩,Z2212,Z3420,(R Z5170 u103 103)⟩,⟨⟨(R u22 Z1025 22),(R Z7107 u74 74),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u49 Z2513 49),Z3724,(R (R Z5729 u103 103) u120 120)⟩,⟨⟨Z1392,(R Z7633 u98 98),Z1392,Z1392⟩,Z2912,(R Z4739 u72 72),(R Z6067 u70 70)⟩⟩,⟨⟨⟨Z365,(R Z6522 u116 116),Z365,Z365⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3248 127),(R Z4974 u90 90)⟩,⟨⟨(R u15 Z727 15),(R Z6930 u70 70),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u106 (R u100 Z2270 100) 106),Z3506,Z5458⟩,⟨⟨(R u22 Z1096 22),(R (R Z7401 u88 88) u98 98),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u49 Z2597 49),Z3773,(R Z5860 u120 120)⟩,⟨(R u84 Z1428 84),(R u63 Z3023 63),(R Z4767 u72 72),(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z6592 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R u63 Z3269 63),(R Z5044 u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2344,Z3595,(R Z5536 u90 90)⟩,⟨⟨Z1191,(R (R Z7491 u88 88) u98 98),Z1191,Z1191⟩,(R u49 Z2706 49),Z3858,(R Z5972 u68 68)⟩,⟨Z1495,Z3071,(R (R Z4830 u72 72) u103 103),Z6260⟩⟩,⟨⟨⟨Z601,(R (R Z6719 u68 68) u70 70),Z601,Z601⟩,(R Z2107 u42 42),Z3327,(R (R Z5107 u90 90) u103 103)⟩,⟨⟨(R u79 Z785 79),(R (R Z7034 u70 70) u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2401,Z3651,(R Z5586 u90 90)⟩,⟨⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R Z7522 u88 88) u98 98),(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,(R u22 Z2768 22),Z3883,(R Z6024 u68 68)⟩,⟨(R u22 Z1515 22),(R u63 Z3140 63),(R (R Z4881 u72 72) u103 103),(R Z6352 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6364 u88 88) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1529,(R u127 Z3164 127),(R (R Z4895 u72 72) u120 120)⟩,⟨⟨(R (R Z615 u68 68) u74 74),(R (R Z6765 u68 68) u88 88),(R (R Z615 u68 68) u74 74),(R (R Z615 u68 68) u74 74)⟩,Z2121,Z3357,Z5125⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7071 u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u127 (R u79 Z2443 79) 127),Z3682,(R Z5640 u120 120)⟩,⟨⟨Z1300,(R (R (R Z7528 u88 88) u98 98) u116 116),Z1300,Z1300⟩,Z2806,(R (R Z4033 u72 72) u112 112),(R Z6042 u70 70)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z6472,(R u22 Z261 22),(R u22 Z261 22)⟩,Z1606,(R u122 Z3220 122),Z4920⟩,⟨⟨Z691,(R (R Z6886 u70 70) u74 74),Z691,Z691⟩,Z2238,Z3454,Z5185⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z7296,(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R u49 Z2518 49),Z3733,(R Z5748 u112 112)⟩,⟨⟨Z1398,(R Z7650 u98 98),Z1398,Z1398⟩,(R u122 (R u113 Z2947 113) 122),(R (R Z4747 u72 72) u112 112),(R (R Z6090 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6552 u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u127 Z3254 127),Z4980⟩,⟨⟨(R u15 Z735 15),(R (R Z6943 u70 70) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u106 (R u100 Z2282 100) 106),Z3553,(R (R Z5503 u112 112) u120 120)⟩,⟨⟨Z1167,Z7417,Z1167,Z1167⟩,(R u113 Z2633 113),Z3800,(R Z5872 u120 120)⟩,⟨(R Z1443 u90 90),Z3042,(R (R Z4809 u72 72) u112 112),(R (R Z6160 u74 74) u116 116)⟩⟩,⟨⟨⟨Z567,Z6660,Z567,Z567⟩,(R (R (R Z1923 u69 69) u97 97) u103 103),(R u63 Z3274 63),Z5049⟩,⟨⟨Z758,(R Z6973 u70 70),Z758,Z758⟩,Z2352,Z3618,(R Z5541 u90 90)⟩,⟨⟨Z1202,(R (R Z7502 u88 88) u98 98),Z1202,Z1202⟩,(R u113 Z2732 113),Z3866,(R Z5986 u68 68)⟩,⟨Z1501,(R Z3095 u58 58),(R Z4837 u72 72),(R Z6284 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z6384 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1547 u86 86) u90 90),(R Z3199 u58 58),(R (R Z4900 u72 72) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z6793 u68 68) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u122 (R u106 Z2174 106) 122),Z3393,Z5136⟩,⟨⟨(R Z941 u20 20),(R (R (R Z7085 u74 74) u88 88) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2477,Z3688,(R Z5650 u120 120)⟩,⟨⟨Z1341,(R (R Z7558 u88 88) u116 116),Z1341,Z1341⟩,(R u127 Z2850 127),(R (R Z4635 u103 103) u112 112),(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z6482 u116 116),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1631,Z3227,(R Z4963 u120 120)⟩,⟨⟨Z697,(R (R (R Z6891 u70 70) u74 74) u98 98),Z697,Z697⟩,Z2248,Z3463,(R Z5191 u120 120)⟩,⟨⟨(R u22 Z1080 22),(R Z7311 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u113 Z2534 113),Z3759,(R Z5830 u103 103)⟩,⟨⟨Z1406,(R (R Z7694 u98 98) u116 116),Z1406,Z1406⟩,(R u122 Z2992 122),(R Z4753 u72 72),(R Z6108 u74 74)⟩⟩,⟨⟨⟨Z471,(R Z6562 u98 98),Z471,Z471⟩,Z1782,(R u127 Z3260 127),(R Z5008 u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z6948 u70 70) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2300,Z3575,(R Z5509 u90 90)⟩,⟨⟨(R Z1177 u88 88),Z7429,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2645 u116 116),Z3828,Z5938⟩,⟨Z1470,(R u127 Z3051 127),(R (R Z4813 u72 72) u90 90),(R Z6238 u88 88)⟩⟩,⟨⟨⟨Z580,(R Z6692 u116 116),Z580,Z580⟩,(R u104 (R u102 Z1964 102) 104),Z3317,(R Z5053 u112 112)⟩,⟨⟨(R u15 Z762 15),(R (R Z6982 u70 70) u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 (R u102 Z2379 102) 106),Z3633,(R (R Z5573 u90 90) u112 112)⟩,⟨⟨Z1239,(R Z7510 u88 88),Z1239,Z1239⟩,(R u113 Z2743 113),Z3875,(R Z6000 u68 68)⟩,⟨Z1506,(R u122 Z3101 122),(R (R Z4851 u72 72) u103 103),Z6306⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R Z6412 u98 98),(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,(R u63 (R u15 Z1563 15) 63),(R u122 Z3208 122),(R Z4907 u90 90)⟩,⟨⟨(R u79 Z648 79),(R (R Z6801 u68 68) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2193,Z3412,Z5146⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z7091 u74 74) u88 88),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u49 Z2510 49),Z3716,(R Z5703 u112 112)⟩,⟨⟨Z1371,Z7574,Z1371,Z1371⟩,Z2877,(R Z4736 u72 72),(R (R Z6063 u70 70) u98 98)⟩⟩,⟨⟨⟨Z356,Z6504,Z356,Z356⟩,Z1655,(R u63 Z3241 63),(R Z4968 u90 90)⟩,⟨⟨(R Z721 u70 70),(R Z6917 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,(R (R Z2264 u36 36) u42 42),Z3498,Z5432⟩,⟨⟨(R u22 Z1090 22),(R Z7398 u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R u49 Z2547 49),Z3763,(R Z5854 u120 120)⟩,⟨(R u84 Z1425 84),(R u122 (R (R Z3013 u90 90) u114 114) 122),(R (R Z4764 u72 72) u112 112),(R Z6124 u74 74)⟩⟩,⟨⟨⟨Z512,Z6584,Z512,Z512⟩,(R u100 Z1799 100),(R u63 Z3265 63),(R (R Z5033 u103 103) u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R Z6953 u70 70) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2318,Z3591,(R Z5521 u90 90)⟩,⟨⟨(R u22 Z1185 22),(R Z7486 u116 116),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R (R Z2672 u20 20) u36 36),Z3832,(R (R Z5960 u68 68) u74 74)⟩,⟨Z1481,(R u127 Z3062 127),(R (R Z4824 u72 72) u90 90),Z6250⟩⟩,⟨⟨⟨Z588,(R (R (R Z6713 u68 68) u70 70) u74 74),Z588,Z588⟩,(R Z2002 u40 40),Z3324,(R Z5099 u120 120)⟩,⟨⟨(R u15 Z766 15),(R Z6990 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 (R u102 Z2391 102) 106),Z3641,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨⟨Z1274,(R Z7518 u88 88),Z1274,Z1274⟩,Z2753,Z3880,(R (R Z6018 u68 68) u116 116)⟩,⟨Z1512,(R Z3122 u116 116),(R (R Z4856 u72 72) u120 120),Z6336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z6440 u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u122 Z3214 122),Z4916⟩,⟨⟨Z682,(R Z6818 u68 68),Z682,Z682⟩,Z2214,Z3434,Z5178⟩,⟨⟨Z1049,(R Z7116 u74 74),Z1049,Z1049⟩,(R u49 Z2514 49),Z3725,(R Z5739 u112 112)⟩,⟨⟨Z1393,Z7634,Z1393,Z1393⟩,(R u49 Z2932 49),(R Z4740 u72 72),(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R Z6524 u116 116),(R Z377 u40 40),(R Z377 u40 40)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3249 127),(R (R Z4975 u90 90) u112 112)⟩,⟨⟨(R u15 Z728 15),(R (R Z6932 u70 70) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u106 Z2271 106),Z3517,(R Z5461 u120 120)⟩,⟨⟨Z1129,(R Z7406 u88 88),Z1129,Z1129⟩,(R u49 Z2598 49),Z3793,(R Z5864 u112 112)⟩,⟨(R u84 Z1429 84),(R u63 Z3024 63),(R (R Z4799 u72 72) u90 90),(R Z6140 u74 74)⟩⟩,⟨⟨⟨(R u79 Z544 79),Z6612,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1871,(R u63 Z3270 63),Z5045⟩,⟨⟨(R u79 Z752 79),(R (R Z6957 u70 70) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2345,Z3613,(R Z5537 u90 90)⟩,⟨⟨Z1192,(R Z7496 u88 88),Z1192,Z1192⟩,(R u49 Z2707 49),Z3860,(R (R Z5974 u68 68) u88 88)⟩,⟨Z1496,Z3088,(R Z4832 u72 72),Z6264⟩⟩,⟨⟨⟨Z610,(R (R Z6720 u68 68) u70 70),Z610,Z610⟩,(R Z2108 u42 42),Z3328,(R (R Z5111 u90 90) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z7054 u74 74) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3661,(R Z5605 u120 120)⟩,⟨⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R Z7523 u88 88) u98 98),(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,(R u22 Z2771 22),Z3884,(R (R Z6031 u70 70) u74 74)⟩,⟨(R u22 Z1517 22),(R u127 Z3153 127),(R (R Z4890 u72 72) u112 112),(R Z6354 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z6366 u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1530,(R u127 Z3165 127),(R Z4896 u72 72)⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z6779 u68 68) u88 88),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,(R (R Z2135 u73 73) u97 97),Z3359,Z5127⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7082 u74 74) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u127 (R u79 Z2446 79) 127),Z3683,Z5645⟩,⟨⟨(R Z1309 u18 18),(R (R Z7529 u88 88) u98 98),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u63 Z2814 63),(R (R Z4035 u72 72) u112 112),(R (R Z6045 u70 70) u88 88)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),Z6474,(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,Z1617,(R u122 Z3221 122),(R Z4952 u90 90)⟩,⟨⟨Z692,(R (R (R Z6887 u70 70) u74 74) u88 88),Z692,Z692⟩,Z2240,Z3456,(R (R Z5187 u112 112) u120 120)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z7307 u88 88),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,(R u49 Z2524 49),Z3742,(R Z5750 u120 120)⟩,⟨⟨Z1400,Z7658,Z1400,Z1400⟩,(R u113 Z2953 113),(R (R Z4748 u72 72) u120 120),(R (R Z6091 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z6556 u98 98),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1736 u2 2) u36 36) u42 42),(R u127 Z3255 127),(R Z4988 u120 120)⟩,⟨⟨(R u15 Z741 15),(R Z6944 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u106 (R u100 Z2283 100) 106),Z3563,(R Z5504 u112 112)⟩,⟨⟨Z1168,Z7423,Z1168,Z1168⟩,(R u113 Z2634 113),Z3813,(R Z5874 u68 68)⟩,⟨Z1447,(R u127 Z3045 127),(R (R Z4810 u72 72) u120 120),(R Z6163 u74 74)⟩⟩,⟨⟨⟨Z569,(R Z6664 u116 116),Z569,Z569⟩,(R u104 (R u102 Z1952 102) 104),(R u127 Z3291 127),Z5050⟩,⟨⟨(R u15 Z759 15),(R Z6977 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2358,Z3619,(R (R (R Z5562 u90 90) u103 103) u112 112)⟩,⟨⟨(R Z1207 u20 20),(R Z7507 u88 88),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u113 Z2733 113),Z3868,(R Z5988 u68 68)⟩,⟨(R u22 Z1502 22),Z3096,(R (R Z4845 u72 72) u112 112),Z6286⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z6390 u88 88) u116 116),Z146,Z146⟩,(R (R Z1548 u86 86) u90 90),(R Z3200 u58 58),(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u15 Z630 15),(R (R Z6794 u68 68) u88 88),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u106 (R (R Z2184 u74 74) u98 98) 106),Z3395,Z5137⟩,⟨⟨(R u84 Z948 84),(R (R Z7086 u74 74) u88 88),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2478 u40 40),Z3697,Z5662⟩,⟨⟨Z1364,(R Z7559 u88 88),Z1364,Z1364⟩,(R (R Z2855 u103 103) u120 120),Z4701,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z6484 u116 116),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1645,(R u63 Z3233 63),Z4964⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z6896 u70 70) u74 74),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,Z2249,Z3464,(R Z5420 u90 90)⟩,⟨⟨(R u22 Z1084 22),(R Z7315 u88 88),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3760,(R (R (R Z5832 u103 103) u112 112) u120 120)⟩,⟨⟨Z1407,(R Z7695 u98 98),Z1407,Z1407⟩,(R u122 (R u106 Z2994 106) 122),(R Z4755 u72 72),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u42 42),(R Z6564 u98 98),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,(R Z1786 u36 36),(R u127 Z3261 127),(R Z5009 u120 120)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2302,Z3578,(R Z5510 u90 90)⟩,⟨⟨(R Z1179 u88 88),(R Z7431 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2658,Z3829,(R (R Z5954 u68 68) u70 70)⟩,⟨Z1471,(R u127 Z3056 127),(R (R Z4815 u72 72) u90 90),Z6242⟩⟩,⟨⟨⟨Z581,Z6695,Z581,Z581⟩,(R u102 (R (R Z1975 u70 70) u98 98) 102),Z3318,(R Z5054 u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z6983 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u106 Z2380 106),Z3635,(R Z5575 u90 90)⟩,⟨⟨Z1242,(R (R Z7512 u88 88) u98 98),Z1242,Z1242⟩,(R u113 Z2744 113),Z3877,(R Z6008 u68 68)⟩,⟨Z1507,(R u122 Z3109 122),(R Z4853 u72 72),(R Z6310 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z6416,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u63 (R u15 Z1569 15) 63),(R u122 Z3209 122),Z4910⟩,⟨⟨(R u79 Z660 79),(R (R Z6802 u68 68) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2198,Z3413,Z5147⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R (R (R Z7092 u74 74) u88 88) u116 116),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R u49 Z2511 49),Z3719,(R Z5705 u120 120)⟩,⟨⟨Z1382,(R Z7591 u98 98),Z1382,Z1382⟩,(R Z2880 u40 40),(R (R Z4737 u72 72) u90 90),(R (R Z6064 u70 70) u98 98)⟩⟩,⟨⟨⟨Z359,Z6512,Z359,Z359⟩,(R Z1656 u88 88),(R u63 Z3242 63),(R (R Z4971 u90 90) u103 103)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6918 u70 70) u88 88),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R (R Z2266 u36 36) u42 42),Z3500,(R Z5440 u120 120)⟩,⟨⟨(R u22 Z1091 22),(R Z7399 u88 88),(R u22 Z1091 22),(R u22 Z1091 22)⟩,Z2594,Z3764,(R (R Z5857 u112 112) u120 120)⟩,⟨Z1426,Z3018,(R (R Z4765 u72 72) u120 120),(R Z6128 u74 74)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z6588,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u63 Z3266 63),Z5042⟩,⟨⟨(R u79 Z749 79),(R (R Z6954 u70 70) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2342,Z3593,(R Z5530 u90 90)⟩,⟨⟨(R u22 Z1186 22),(R Z7489 u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R (R Z2673 u20 20) u36 36),Z3854,(R Z5968 u68 68)⟩,⟨Z1482,(R u127 Z3063 127),(R Z4826 u72 72),Z6252⟩⟩,⟨⟨⟨Z590,(R (R Z6716 u68 68) u70 70),Z590,Z590⟩,Z2083,Z3325,(R Z5103 u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z6996 u70 70) u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u106 (R u102 Z2392 102) 106),Z3642,(R (R Z5582 u90 90) u112 112)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z7519 u88 88) u116 116),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,(R u22 Z2757 22),Z3881,(R (R Z6020 u68 68) u116 116)⟩,⟨Z1513,(R u63 Z3127 63),(R Z4857 u72 72),(R Z6338 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R Z6456 u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u122 Z3215 122),(R Z4917 u112 112)⟩,⟨⟨Z688,(R Z6827 u68 68),Z688,Z688⟩,Z2223,Z3437,(R Z5180 u120 120)⟩,⟨⟨Z1064,(R (R Z7135 u74 74) u98 98),Z1064,Z1064⟩,(R u49 Z2515 49),Z3726,(R Z5740 u120 120)⟩,⟨⟨Z1394,Z7638,Z1394,Z1394⟩,(R u122 (R u113 Z2940 113) 122),(R (R Z4743 u72 72) u103 103),(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R Z6536 u98 98),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3250 127),(R (R Z4976 u90 90) u120 120)⟩,⟨⟨(R u15 Z730 15),(R Z6934 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u106 Z2272 106),Z3536,Z5462⟩,⟨⟨Z1130,(R Z7407 u88 88),Z1130,Z1130⟩,(R u49 Z2608 49),Z3794,(R Z5866 u120 120)⟩,⟨(R u84 Z1437 84),(R u63 Z3025 63),(R Z4800 u72 72),(R Z6148 u74 74)⟩⟩,⟨⟨⟨(R u79 Z545 79),Z6616,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1886,(R u63 Z3271 63),Z5046⟩,⟨⟨(R u79 Z753 79),(R Z6965 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2347,Z3614,(R (R Z5538 u90 90) u112 112)⟩,⟨⟨(R u22 Z1196 22),(R Z7497 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,(R u49 Z2719 49),Z3861,(R (R Z5976 u68 68) u88 88)⟩,⟨Z1497,Z3091,(R (R Z4834 u72 72) u112 112),Z6272⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z6729 u68 68) u70 70),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u106 Z2110 106),Z3351,(R (R Z5112 u90 90) u120 120)⟩,⟨⟨(R u79 Z790 79),(R Z7066 u74 74),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3665,Z5606⟩,⟨⟨Z1289,(R (R Z7525 u88 88) u98 98),Z1289,Z1289⟩,(R Z2774 u38 38),Z3886,(R (R Z6032 u70 70) u74 74)⟩,⟨(R u22 Z1518 22),(R u127 Z3154 127),(R (R Z4891 u72 72) u120 120),(R Z6358 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15356 ok15356)
