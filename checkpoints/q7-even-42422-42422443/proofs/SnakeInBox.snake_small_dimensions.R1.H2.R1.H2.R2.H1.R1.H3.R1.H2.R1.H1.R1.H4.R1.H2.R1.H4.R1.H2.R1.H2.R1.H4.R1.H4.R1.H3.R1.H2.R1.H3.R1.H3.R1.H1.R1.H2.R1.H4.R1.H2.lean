import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s24765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 352293) (lf 927840484519739416) (lf 352293) (lf 352293)) (node (lf 48933972369477) (lf 105014769303560) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 134149814779916) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476787339) (lf 878307492130979886) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 900815588623450158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043081) (lf 1564710) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457138689183988937637950) (lf 846770192460890148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981044251920580612) (lf 1008913531800387648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441222253865320480) (lf 1116992771199762486) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1153045214564941984) (lf 1098999268176199772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 852006) (lf 3522847) (lf 3522847))) (node (node (lf 990895282450497676) (lf 1117012567442522202) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 8389533803) (lf 1098993765584617480) (lf 8389533803) (lf 8389533803)) (node (lf 3490127) (lf 7748524331441874059332) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597575) (lf 107212047581200) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 105558753935384) (lf 16040452239) (lf 16040452239)) (node (lf 51132995510293) (lf 882810539720867852) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 81370840072212) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 878301994975412276) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 7527136372163099492404) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1004413779524010034) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 891816085010481188) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 1080973869248479267) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943860034904130) (lf 981886981670387770) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 882786895388639240) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 891806191687614506) (lf 3457327) (lf 3457327))) (node (node (lf 1826977) (lf 837748699420622864) (lf 1826977) (lf 1826977)) (node (lf 5167996997) (lf 1008918475039309900) (lf 5167996997) (lf 5167996997)) (node (lf 7449960527) (lf 76968364376076) (lf 7449960527) (lf 7449960527)) (node (lf 3277145) (lf 9002983993249698086980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 79173158985744) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 1008918473160097816) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 1004413777510744084) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710125199448) (lf 103364025614356) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 9346855575561) (lf 107214598209590) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029082) (lf 8855355988668131672116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767885) (lf 972885277557686335) (lf 53332555767885) (lf 53332555767885)) (node (lf 1157561459784024256) (lf 13556596772) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3959644179) (lf 113260637093966) (lf 3959644179) (lf 3959644179)) (node (lf 56630687948871) (lf 1008911876090396736) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 846770192460890120) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 891810589734125618) (lf 3473723) (lf 3473723))) (node (node (lf 1581217) (lf 8855256889685120040976) (lf 1581217) (lf 1581217)) (node (lf 990904631520952460) (lf 1117010363385823316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723048) (lf 9395552268) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539297) (lf 118760812511306) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852274697) (lf 117660831105048) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987297813) (lf 117656066375704) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 122609103093796) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250203) (lf 7969939277134040809492) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 981886984287633466) (lf 5570256915) (lf 5570256915)) (node (lf 12953559221) (lf 963869284625989684) (lf 12953559221) (lf 12953559221)) (node (lf 778319) (lf 14094426194) (lf 778319) (lf 778319)) (node (lf 3440913) (lf 846770192460890150) (lf 3440913) (lf 3440913))) (node (node (lf 14832328845) (lf 123158389325908) (lf 14832328845) (lf 14832328845)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 945863679390810120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8117450201319434911804) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 981863889644453904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1008926171620704346) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 846753702739410956) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 16375513192) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 303117) (lf 1080962874132037656) (lf 303117) (lf 303117)) (node (lf 64327672045651) (lf 1564680) (lf 64327672045651) (lf 64327672045651)) (node (lf 136355885498548) (lf 990868890815528972) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 7453250302387237781643) (lf 927848737299611694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577388723) (lf 963865983540953134) (lf 16577388723) (lf 16577388723)) (node (lf 136354006221000) (lf 122610311200806) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105567) (lf 972870983906312228) (lf 2105567) (lf 2105567))) (node (node (lf 10182981059645284720644) (lf 1116999922857476160) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 2105537) (lf 8265006138411358617658) (lf 2105537) (lf 2105537)) (node (lf 942183) (lf 765688905285599240) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 1098999263142838310) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 1080987068958376032) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 1117002667073142856) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1024107) (lf 120953259130888) (lf 1024107) (lf 1024107)) (node (lf 3277139) (lf 8117477227315245695044) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 864780748316999696) (lf 1335443) (lf 1335443)) (node (lf 1433745) (lf 1080969471201902616) (lf 1433745) (lf 1433745)) (node (lf 102762974726248130400632852) (lf 9396019212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 9932423188) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 963869287243235380) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550665770) (lf 9150449850652492824628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1004421476105519154) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 1098981670956531748) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 109959484866595) (lf 14429905047) (lf 14429905047)) (node (lf 125907840344261) (lf 8265042170506912530496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1098959680723648520) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 120957688315946) (lf 3195187) (lf 3195187))) (node (node (lf 1826971) (lf 981863889643962384) (lf 1826971) (lf 1826971)) (node (lf 5167996941) (lf 1008919572671791182) (lf 5167996941) (lf 5167996941)) (node (lf 16175194347) (lf 882782497342259212) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 111063962566726) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 95668450738200) (lf 13221666949) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 1080977167783411736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 972882532805312532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114393) (lf 107762072190996) (lf 16712114393) (lf 16712114393))) (node (node (lf 1224988445433233416) (lf 1080963977066709046) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738222026805) (lf 7896134304032744914996) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 990899682979577924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3219847) (lf 14496235556) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 981897981551394894) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16376438980) (lf 11945787400) (lf 16376438980) (lf 16376438980)) (node (lf 3375425) (lf 120958225186866) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 864770298930003984) (lf 1335331) (lf 1335331)) (node (lf 12322848423038629232654) (lf 119855089664084) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 7305676342096147333132) (lf 7852679251) (lf 7852679251)) (node (lf 3260771) (lf 7969939306820854759498) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740205143287027277830) (lf 131952334995480) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148170901) (lf 1080987063388209176) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332377) (lf 115455096930340) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566557) (lf 972858890352525332) (lf 8389566557) (lf 8389566557))) (node (node (lf 12013707411) (lf 102265521143866) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 8855446060660679245876) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 14496292952) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 909830483788398630) (lf 3178773) (lf 3178773))) (node (node (lf 14832378005) (lf 131954482479188) (lf 14832378005) (lf 14832378005)) (node (lf 57729259986953) (lf 963880277192114248) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 13288128520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293511) (lf 891816087292264508) (lf 3293511) (lf 3293511))) (node (node (lf 7181033515) (lf 79173159387152) (lf 7181033515) (lf 7181033515)) (node (lf 102157552558725185994768402) (lf 1117015861212676192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 7748515293456293724172) (lf 2007157) (lf 2007157)) (node (lf 3506545) (lf 990907373722501202) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 1080963973643681816) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 120959097602056) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 801722100888141844) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 981891932828155950) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711606453) (lf 1116988373153251374) (lf 16711606453) (lf 16711606453)) (node (lf 51133398278219) (lf 1004413778987139114) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 846774590507466788) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 927851487487967304) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 8855337977568157040698) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 891789696731021320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 103365502009386) (lf 3211559) (lf 3211559))) (node (node (lf 516119) (lf 1117024659922944112) (lf 516119) (lf 516119)) (node (lf 129206509478091) (lf 981896874993287244) (lf 129206509478091) (lf 129206509478091)) (node (lf 1024101) (lf 666609713215078412) (lf 1024101) (lf 1024101)) (node (lf 3359063) (lf 13154189380) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 918823943845543952) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 963880277192015896) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151174) (lf 1098983321835044876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 6936777493816350752788) (lf 2039929) (lf 2039929))) (node (node (lf 13892722831) (lf 1080962877555081268) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648923) (lf 8265042163909842763828) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 12819333180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 972885277557686308) (lf 8657969249) (lf 8657969249))) (node (node (lf 48929945346057) (lf 112163272949836) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878649893058) (lf 918839882737614912) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 107756703219720) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 103366038880306) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140627507527822) (lf 79173158895632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 8265123242996786741326) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 945832893064970252) (lf 16040943823) (lf 16040943823)) (node (lf 3293533) (lf 13288407110) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2617319431) (lf 107214866432024) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834773) (lf 119852807913496) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 4228169764) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615731) (lf 9002893894868871446548) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956877) (lf 107214598537270) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 963869282075836468) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305051) (lf 13289119814) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 972892974139195428) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1080977173353726030) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 981890280205271104) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 882808885621522440) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 972875383026942002) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 864770301614358544) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 1117024657037197396) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 6936777489418304241676) (lf 8255332403) (lf 8255332403)) (node (lf 3211625) (lf 120960372670546) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033271307) (lf 10939760664) (lf 5033271307) (lf 5033271307)) (node (lf 16443220149) (lf 131949717749784) (lf 16443220149) (lf 16443220149)) (node (lf 66526963769417) (lf 134153237332004) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792889672658288700) (lf 1098959680724336660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 927847087293972544) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1080962874937835572) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 1564776) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326229) (lf 945863679390810150) (lf 3326229) (lf 3326229))) (node (node (lf 12684796045) (lf 981902379597906006) (lf 12684796045) (lf 12684796045)) (node (lf 57730333745161) (lf 109959484964936) (lf 57730333745161) (lf 57730333745161)) (node (lf 876619) (lf 972888576092618760) (lf 876619) (lf 876619)) (node (lf 3162443) (lf 118759872987196) (lf 3162443) (lf 3162443))) (node (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 105015306608690) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 9002893890470824935436) (lf 68727597867109) (lf 68727597867109)) (node (lf 3309941) (lf 9003002018643323879512) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 109964249595939) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 1080966172666970136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 860280996711710732) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 9932406804) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 9731940485) (lf 9731940485)) (node (lf 16711688373) (lf 8264979113515059462196) (lf 16711688373) (lf 16711688373)) (node (lf 50033349713947) (lf 1099000916034355242) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 972875381952888868) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 963880284506996808) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 1008908577555513402) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 76972793364488) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 7305793452179133595690) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 136350381604984) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 112158508220492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 7748299120674179547148) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 945863680867319876) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 981891930814890000) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 109959484866584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 1004400583371014164) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515496) (lf 7969795161945964691476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 900827140072210486) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 918833285667848244) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 990895278490615868) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018081) (lf 13288128548) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573011789929414664) (lf 1080976073842098252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026932878448541828) (lf 927847081992372288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 6979616776) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 107764085456946) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 8264952072126085890064) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 1117005965608026190) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 1098955282677268492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 972886378143219782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 112163272884248) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 8322187288) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 122608163455012) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255266875) (lf 118757188632596) (lf 8255266875) (lf 8255266875))) (node (node (lf 1543675923) (lf 918841538850160698) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 1116991671688134708) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 945866985240674378) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 118754235842596) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 117660831105108) (lf 10403094669) (lf 10403094669)) (node (lf 8486430125394151096454) (lf 9150666030031676768320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 103361072824328) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 7305793462074738245692) (lf 3195205) (lf 3195205))) (node (node (lf 10773348927598900822020) (lf 8043699229632225706000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 8855446079352376918102) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 7231970430594467725324) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 14496366680) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597722763) (lf 819750800632234030) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 9150395804158429397038) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 122608163455014) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1007735) (lf 311332) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 963877535526600768) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702560) (lf 9150449851752004452406) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 141302345441441) (lf 16375513183) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359007) (lf 13556596774) (lf 3359007) (lf 3359007))) (node (node (lf 846764701211852940) (lf 117660831416406) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13490503876) (lf 963880279742267464) (lf 13490503876) (lf 13490503876)) (node (lf 16040943787) (lf 851976) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 972880880585080892) (lf 3342667) (lf 3342667))) (node (node (lf 1053944578863022218) (lf 1080959575597105176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 122605478772744) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 115458116829196) (lf 66528305913909) (lf 66528305913909)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 499755) (lf 98961684070424) (lf 499755) (lf 499755)) (node (lf 64327403610195) (lf 122607492284424) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676543674628493180980) (lf 8117513225325939146764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476885643) (lf 900827139535339566) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503578646) (lf 900815591307804718) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 1826854) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 891806189405683748) (lf 2105595) (lf 2105595))) (node (node (lf 10182981059645284720658) (lf 1080969474624847936) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1581245) (lf 1080963974449463350) (lf 1581245) (lf 1581245)) (node (lf 1153045214564909216) (lf 134153237332072) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178789) (lf 16375513126) (lf 3178789) (lf 3178789))) (node (node (lf 990895282853150860) (lf 119857707188314) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 50033081294923) (lf 1008916276016054344) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584178253) (lf 990910671452045320) (lf 7584178253) (lf 7584178253)) (node (lf 3539279) (lf 7969885260326791331908) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1204363) (lf 878300893047848976) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 963875879145439256) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 1004410478438940684) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1098959680723779604) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973579) (lf 864790095440904244) (lf 1140973579) (lf 1140973579)) (node (lf 33539064487979) (lf 864790090139303988) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 12819251250) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 12616957988) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 1080973869248479299) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1008908579434659898) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9932275720) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 111062083518506) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 864770297587499024) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 1117004866096398412) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 765688905285795852) (lf 7449960495) (lf 7449960495)) (node (lf 3359067) (lf 990899677141106756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 89619862355984) (lf 4630814725) (lf 4630814725)) (node (lf 6863008549520194945170) (lf 1080976068271767576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 12819005460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 7969840197942238478356) (lf 16712130805) (lf 16712130805))) (node (node (lf 18143082815497) (lf 963877534855512118) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150619963546) (lf 9150503893848021368884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 972885284470063172) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 972888576092618788) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 113262784577614) (lf 6107127827) (lf 6107127827)) (node (lf 98530627489893313900199942) (lf 1080969471202066496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 882798990016725000) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 9002902918560800620594) (lf 3506491) (lf 3506491))) (node (node (lf 1843361) (lf 819734305340571664) (lf 1843361) (lf 1843361)) (node (lf 120960037978252) (lf 117656066375764) (lf 120960037978252) (lf 120960037978252)) (node (lf 17181843694) (lf 972854491231862796) (lf 17181843694) (lf 17181843694)) (node (lf 3162467) (lf 120959835799626) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 119859854393368) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11363716799950764785700) (lf 1008926169741606936) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526426882073) (lf 1564708) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 5570453523) (lf 5570453523)) (node (lf 105565801365684) (lf 8265123228703135580212) (lf 105565801365684) (lf 105565801365684)) (node (lf 1843423) (lf 14093639762) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 11408850982) (lf 3457297) (lf 3457297))) (node (node (lf 14832607387) (lf 131948912214051) (lf 14832607387) (lf 14832607387)) (node (lf 40136939708425) (lf 8855355999663247949896) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 972885277557686280) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 882808888037507132) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 1008885487811330064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033618231379) (lf 1117012562677792858) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 9002857861673805905932) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 8117540285406610391122) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 499725) (lf 98964368424984) (lf 499725) (lf 499725)) (node (lf 51132995624981) (lf 778248) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 9003001976861882023948) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 95668451049518) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 981880382318870574) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454570696) (lf 134155384815654) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105535) (lf 990885382684229668) (lf 2105535) (lf 2105535))) (node (node (lf 12147925139) (lf 105564056027200) (lf 12147925139) (lf 12147925139)) (node (lf 1597507) (lf 8855301948771138011194) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 801717702841434120) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 6936777505910978658346) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 1117015865977405536) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 927853679062138956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389533773) (lf 1098999263142838280) (lf 8389533773) (lf 8389533773)) (node (lf 3293523) (lf 115461874925636) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 864770297789153296) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 105561438289944) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 14966423564) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 945837291111497748) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 981883685752750132) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 864790092823658548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1099000916571226162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 909834881834975268) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 109959484866627) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 8855337980866691924032) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 93461307228168) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 11409358890) (lf 3326259) (lf 3326259))) (node (node (lf 1237135) (lf 1008885487810838544) (lf 1237135) (lf 1237135)) (node (lf 6241755205) (lf 1080977167783460942) (lf 6241755205) (lf 6241755205)) (node (lf 16175194343) (lf 891789696731217932) (lf 16175194343) (lf 16175194343)) (node (lf 3178845) (lf 115462009143366) (lf 3178845) (lf 3178845)))) (node (node (node (lf 107762072780933) (lf 107214061027352) (lf 107762072780933) (lf 107762072780933)) (node (lf 8929061901273685835922) (lf 1117005965339246616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 990896931314827284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 7748515297854340235284) (lf 17249018073) (lf 17249018073))) (node (node (lf 1224996691971784716) (lf 1080971125167358006) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362575931) (lf 8855364995867386429492) (lf 4362575931) (lf 4362575931)) (node (lf 12839366271999406669900) (lf 107764958167108) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3285391) (lf 14764703780) (lf 3285391) (lf 3285391))) (node (node (lf 1269899) (lf 1008919577168183374) (lf 1269899) (lf 1269899)) (node (lf 118211393167559) (lf 9150548936441364922432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 972875381952888840) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 11946229810) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 1080987063388209236) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 9002956974950468698186) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205143287027277828) (lf 131954482479128) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16443154611) (lf 1117015860944044056) (lf 16443154611) (lf 16443154611)) (node (lf 66526426865737) (lf 122609640030244) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566525) (lf 9002983966861419020308) (lf 8389566525) (lf 8389566525))) (node (node (lf 14161191059) (lf 107214866972730) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 9150593965840568942644) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 14967046232) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 12616957990) (lf 3195157) (lf 3195157))) (node (node (lf 12684894349) (lf 136352529055828) (lf 12684894349) (lf 12684894349)) (node (lf 57730333745221) (lf 1008916274136907848) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 972886377069330440) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342663) (lf 111063291478076) (lf 3342663) (lf 3342663))) (node (node (lf 58827831894059) (lf 8265123208911926280208) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 1117024657305698416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 7969876222341210996748) (lf 68727597867123) (lf 68727597867123)) (node (lf 3178869) (lf 9003002015344788996178) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 1116992771199516696) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 860268902083624972) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147507) (lf 846758097832935444) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 1008901984982138926) (lf 9731940491) (lf 9731940491)) (node (lf 1581239) (lf 95665833803822) (lf 1581239) (lf 1581239)) (node (lf 67626206978123) (lf 12819185706) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 882803388063301668) (lf 2056383) (lf 2056383))) (node (node (lf 1677910035) (lf 109956800512035) (lf 1677910035) (lf 1677910035)) (node (lf 680003) (lf 900822188377571386) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 909804095508938760) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 7969840210036866383914) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 1117024662070427760) (lf 778263) (lf 778263)) (node (lf 129207314784459) (lf 1008918473160163404) (lf 129207314784459) (lf 129207314784459)) (node (lf 1024077) (lf 6567707499954620760076) (lf 1024077) (lf 1024077)) (node (lf 3408215) (lf 134153572876356) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 927831143100301328) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 1008916274136809496) (lf 131954281660560) (lf 131954281660560)) (node (lf 103366625961301253300994070) (lf 105013292859412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 7231925398996240449556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222795) (lf 98966986260532) (lf 11745222795) (lf 11745222795)) (node (lf 138001394393267) (lf 8855337974269622157364) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 12617244732) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 990899676335603748) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143619751945) (lf 963882483530252364) (lf 18143619751945) (lf 18143619751945)) (node (lf 918844288368394372) (lf 8265060184905422045248) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860261) (lf 108856349065224) (lf 860261) (lf 860261)) (node (lf 3424567) (lf 7969840214434912895026) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 783705505637187600) (lf 2214797329) (lf 2214797329)) (node (lf 112713566560397) (lf 981897976786665550) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 972854491231846412) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 105564055535640) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299827) (lf 123151745450008) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603593) (lf 14965588004) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615723) (lf 9002902902068126203924) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805715085) (lf 864793393975787578) (lf 10805715085) (lf 10805715085)) (node (lf 8389107771) (lf 981883680853753908) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 13288333382) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 990907372917112868) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 8855446067257749012544) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 891816085010481160) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 9002983983354093436978) (lf 3522881) (lf 3522881))) (node (node (lf 1400995) (lf 8855337954478412857360) (lf 1400995) (lf 1400995)) (node (lf 131405532717199) (lf 131949717749844) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 97865930522636) (lf 7718199347) (lf 7718199347)) (node (lf 3260777) (lf 14093713490) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2885804043) (lf 8322048024) (lf 2885804043) (lf 2885804043)) (node (lf 16443154581) (lf 136347764326424) (lf 16443154581) (lf 16443154581)) (node (lf 53332287234073) (lf 134155384815652) (lf 53332287234073) (lf 53332287234073)) (node (lf 1056887) (lf 93461307244580) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 927848738507571264) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 1116991671956865076) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 852063) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 972885277557686310) (lf 3375385) (lf 3375385))) (node (node (lf 14832279693) (lf 1008923977362178134) (lf 14832279693) (lf 14832279693)) (node (lf 12101460469257547055112) (lf 8265105225299742343240) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 876587) (lf 14093533192) (lf 876587) (lf 876587)) (node (lf 3195211) (lf 120958896275516) (lf 3195211) (lf 3195211))) (node (node (lf 837765199679471754) (lf 1080943083728535568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 1564767) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 108861046964236) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342709) (lf 1098997064119681112) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138823) (lf 13086916643) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 102262903357464) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 860285394758287372) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 945837291111481364) (lf 7986896951) (lf 7986896951))) (node (node (lf 13758505101) (lf 1116988376039227438) (lf 13758505101) (lf 13758505101)) (node (lf 2039989) (lf 9150422829054728552500) (lf 2039989) (lf 2039989)) (node (lf 67626072694811) (lf 1004406082942500914) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958111) (lf 97863514603556) (lf 1958111) (lf 1958111))) (node (node (lf 5838659603) (lf 981894683016511560) (lf 5838659603) (lf 5838659603)) (node (lf 1728707) (lf 1080966172667183162) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1098955282677071880) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 107763548586026) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 136352529088632) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 8265123241897275113548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211047) (lf 8117234002149041668108) (lf 7584211047) (lf 7584211047)) (node (lf 3539287) (lf 9002956971651933814852) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319405306755432466) (lf 112155823800344) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1004406080929234964) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515480) (lf 801722104512135188) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892968591) (lf 918841538581725238) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109995) (lf 7896125296833490157620) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294605) (lf 13154902084) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248952545) (lf 972886377069330468) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573015638421454856) (lf 1117004870861127756) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1630279) (lf 927847084676726848) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 134148203511816) (lf 958565) (lf 958565)) (node (lf 3359035) (lf 7969876243231931924530) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 8855247882485865283600) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 981902372551442516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 765688905285812236) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 9002983994349209714758) (lf 3473761) (lf 3473761)))) (node (node (node (lf 108861718642823) (lf 113262784528408) (lf 108861718642823) (lf 108861718642823)) (node (lf 33538661720085) (lf 1008923970718318616) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 107764957872164) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 120956211920916) (lf 8255135803) (lf 8255135803))) (node (node (lf 1812111379) (lf 927843788759089210) (lf 1812111379) (lf 1812111379)) (node (lf 8389107765) (lf 98964368687156) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1098997064119549988) (lf 3326217) (lf 3326217))) (node (node (lf 12684845205) (lf 119857706909780) (lf 12684845205) (lf 12684845205)) (node (lf 8486466154191170060422) (lf 1080969472007602240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135255904018630) (lf 891820483057057800) (lf 135255904018630) (lf 135255904018630)) (node (lf 3227973) (lf 7453367414664683094076) (lf 3227973) (lf 3227973))) (node (node (lf 30239724199943) (lf 8265060158517142978576) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 9150593984532266614870) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 7453331359479384997900) (lf 16443662515) (lf 16443662515)) (node (lf 3195245) (lf 134154915053656) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10403029131) (lf 878301994572759086) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 810743598760230958) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 122608700391462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007727) (lf 120952453382180) (lf 1007727) (lf 1007727))) (node (node (lf 29138736029715) (lf 981890282822516800) (lf 29138736029715) (lf 29138736029715)) (node (lf 1441222253865320508) (lf 8855337975369133785142) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1153045214564942040) (lf 16376389748) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 14093533222) (lf 3440927) (lf 3440927))) (node (node (lf 990879889287708812) (lf 1008926174237950042) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 118760746303684) (lf 8855419050058031251528) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250187) (lf 16375513096) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 9002983988851651575868) (lf 3359055) (lf 3359055))) (node (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 12818087944) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 118756651761676) (lf 68727329169461) (lf 68727329169461)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 352269) (lf 963869282075574296) (lf 352269) (lf 352269)) (node (lf 48933972369429) (lf 122608163454984) (lf 48933972369429) (lf 48933972369429)) (node (lf 136355885498596) (lf 9002956940865608237068) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13624369291) (lf 918829992434565166) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544503480342) (lf 918829987132964910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866687688) (lf 122609640030246) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 11408850980) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840614172431630340) (lf 1080969471201927232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17248559293) (lf 7379562422871689527354) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 666609712007053320) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 1098993765584617510) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 119859854671962) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 9150666034429723279432) (lf 58829979639883) (lf 58829979639883)) (node (lf 925803) (lf 118754235842568) (lf 925803) (lf 925803)) (node (lf 3162451) (lf 111063828348996) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 981890277923356696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 909832137485139980) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 801722100888158228) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 900827139937992756) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 8265006135112823734324) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 11946156082) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 972880879511109668) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 1080973874818842696) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 7527172407557188288576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 945837291111350280) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 115460130095146) (lf 3522863) (lf 3522863))) (node (node (lf 1269903) (lf 918813493921251344) (lf 1269903) (lf 1269903)) (node (lf 6241755211) (lf 963883575726997582) (lf 6241755211) (lf 6241755211)) (node (lf 7449927759) (lf 801717702841630732) (lf 7449927759) (lf 7449927759)) (node (lf 3391835) (lf 9003002007648207601732) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 79173159247888) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273753084066) (lf 1117004865827602456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 9932890132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 846758100785922068) (lf 16712130777) (lf 16712130777))) (node (node (lf 10035172900632860393480) (lf 981891933365026870) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227823600260169882) (lf 918833288352202804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 972885278027612228) (lf 68725987057741) (lf 68725987057741)) (node (lf 3187075) (lf 990902974870536228) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 963883583041880142) (lf 3959644171) (lf 3959644171)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 11408850952) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 115460666966066) (lf 3522875) (lf 3522875))) (node (node (lf 15100813457) (lf 7084387473004291375120) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 1008926169741606996) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 1098955282677284876) (lf 1990771) (lf 1990771)) (node (lf 3195235) (lf 13556842570) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740205138888510980100) (lf 123156241842200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716799950764785684) (lf 1080983764853276696) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332287332425) (lf 778276) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846119099) (lf 9002956945263654748180) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 1080966176089964602) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 14966997074) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 846774590507466790) (lf 3490065) (lf 3490065))) (node (node (lf 10805747853) (lf 131952334995540) (lf 10805747853) (lf 10805747853)) (node (lf 57730333745223) (lf 918844283468480584) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044900) (lf 990899676335603720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 9002893916859104002108) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 1080943082922999824) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 9150666047623862812768) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 7453367388276404027404) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 972892975212986450) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 1351112876378849292) (lf 864791188308672536) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 64327135158341) (lf 1826824) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615604) (lf 1098955282677825548) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140957195) (lf 107214061338670) (lf 1140957195) (lf 1140957195)) (node (lf 12953510069) (lf 1008901980485746734) (lf 12953510069) (lf 12953510069)) (node (lf 136354476007624) (lf 882810541734133802) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056439) (lf 93465468026916) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 107215269625920) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 9150449853951027707962) (lf 565315) (lf 565315)) (node (lf 843811) (lf 846753699786227720) (lf 843811) (lf 843811)) (node (lf 3326245) (lf 97867943788586) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 123156242071648) (lf 221199) (lf 221199)) (node (lf 99740291233316286277107722) (lf 927853681746493516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1024113) (lf 134148204068872) (lf 1024113) (lf 1024113)) (node (lf 3342675) (lf 118760409858116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7158066364012550996100) (lf 878307490117713936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581201) (lf 918844280247222296) (lf 1581201) (lf 1581201)) (node (lf 65426915254343) (lf 972882532268441612) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 1098959680723795988) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 1008905283517022260) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 7527172400960118521908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 891816086688284732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 13153894436) (lf 8658034785) (lf 8658034785))) (node (node (lf 13745439023113) (lf 109964250021960) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571875973) (lf 9150485886046581620800) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 97859890610184) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 134151828045866) (lf 3375413) (lf 3375413))) (node (node (lf 1564823) (lf 1080943082922508304) (lf 1564823) (lf 1564823)) (node (lf 5167947789) (lf 1117005965339295822) (lf 5167947789) (lf 5167947789)) (node (lf 16175194319) (lf 909804095509135372) (lf 16175194319) (lf 16175194319)) (node (lf 3244381) (lf 118760544075846) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 107214463729688) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 113258019799064) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1098983322371915796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 7969876226739257507860) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971784712) (lf 1116999922186387510) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723839311931) (lf 9150512901047276126260) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043788) (lf 1098986074036666436) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3293443) (lf 852004) (lf 3293443) (lf 3293443))) (node (node (lf 1532059) (lf 1008919579315667022) (lf 1532059) (lf 1532059)) (node (lf 127007486189767) (lf 8265123235300205346880) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 97863514603528) (lf 7449944167) (lf 7449944167)) (node (lf 3440961) (lf 134152364916786) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 1117015860944044116) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 765688909446594572) (lf 7986896979) (lf 7986896979)) (node (lf 3342691) (lf 9002983996548232970314) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1138699) (lf 136350381572120) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 123153624596504) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972287513) (lf 122610042732580) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727329235005) (lf 990873288862040084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 1008905280899776564) (lf 516143) (lf 516143)) (node (lf 12987084341976450695256) (lf 14764728412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3277077) (lf 1098981670956531750) (lf 3277077) (lf 3277077))) (node (node (lf 14832377997) (lf 10939760724) (lf 14832377997) (lf 14832377997)) (node (lf 48933166948361) (lf 1080973869248577608) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860028488) (lf 1098987168514752520) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457353) (lf 8117477222917199183932) (lf 3457353) (lf 3457353))) (node (node (lf 90068884532267569981440010) (lf 981863891926204432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020455122562727954) (lf 14965792806) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 8117450174931155845132) (lf 66528306159701) (lf 66528306159701)) (node (lf 3195253) (lf 1098993765584797778) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 100063880069144) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672078421) (lf 122604942032908) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 882786895388770324) (lf 8121147495) (lf 8121147495))) (node (node (lf 112709673787531) (lf 1008913530592428078) (lf 112709673787531) (lf 112709673787531)) (node (lf 2039991) (lf 7084387492795500675124) (lf 2039991) (lf 2039991)) (node (lf 51133398212635) (lf 11409285162) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 891810587452260388) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 109962102210632) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 918836584202731578) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9395339272) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 846770195413827626) (lf 3326247) (lf 3326247))) (node (node (lf 778255) (lf 131952335093872) (lf 778255) (lf 778255)) (node (lf 8634058124478226456770) (lf 1080976068271833164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594113032268) (lf 7231790286609372577804) (lf 13429788193594113032268) (lf 13429788193594113032268)) (node (lf 3424599) (lf 7969939303522319876164) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 89619862028304) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1080973869248479256) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 122605478903828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 7305712375291212873748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 107214464319540) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 900818889842688052) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 14966816828) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657838145) (lf 107759119400996) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 981896882039767116) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 8855355995265201438784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 294920) (lf 7852597349) (lf 7852597349)) (node (lf 3473719) (lf 846774593460338738) (lf 3473719) (lf 3473719))) (node (node (lf 4362346521) (lf 783705508321542160) (lf 4362346521) (lf 4362346521)) (node (lf 121509793849485) (lf 1008919574550937678) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 990868890009763852) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 7969939304621831503942) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 109964249595928) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 131948912214040) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 122607492284452) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 111060607123476) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170764) (lf 900827140340645946) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362575925) (lf 1008905279020630068) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 13556768842) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 1098993765584617508) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 113260637421646) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9150593972437638709312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 12616957960) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 9003001997752602951730) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 900799098633388048) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 8265123247394833252438) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 8117369110137863028748) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 134154512400466) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2885902347) (lf 13087244312) (lf 2885902347) (lf 2885902347)) (node (lf 134702859460757) (lf 810743596075876398) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769369) (lf 122606955348006) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056879) (lf 97859890626596) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 105564055699520) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 7084387493895012302902) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450662432) (lf 1826920) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3424537) (lf 1098986069003108390) (lf 3424537) (lf 3424537))) (node (node (lf 14832607381) (lf 1080981571400237142) (lf 14832607381) (lf 14832607381)) (node (lf 119310502125765) (lf 8855401035659521736776) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 14496235528) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 12617318460) (lf 3244363) (lf 3244363))) (node (node (lf 1053944579064422562) (lf 1116971880747565072) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 115461539487826) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 111060070252556) (lf 68727597867061) (lf 68727597867061)) (node (lf 3252619) (lf 1098999263142936668) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 13087244323) (lf 1204359) (lf 1204359)) (node (lf 11745452175) (lf 918839882200645656) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610133) (lf 860290892316508172) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 972858889278357524) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758472325) (lf 95668451377198) (lf 13758472325) (lf 13758472325)) (node (lf 2040001) (lf 837768495059386420) (lf 2040001) (lf 2040001)) (node (lf 104576584825608357357961290) (lf 882810542271004722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1958079) (lf 1098976173398310948) (lf 1958079) (lf 1958079))) (node (node (lf 5838659591) (lf 1008916278633300040) (lf 5838659591) (lf 5838659591)) (node (lf 1613893) (lf 102262903570490) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 81366276538376) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 882798992432857130) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 810727101253746704) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 981896877275037772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 666609717644263436) (lf 7584211023) (lf 7584211023)) (node (lf 3178841) (lf 8117540277710028996676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 4630618117) (lf 4630618117)) (node (lf 102816619602099) (lf 963882476215304216) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 882810540257738772) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 9002812830075578630164) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7600842263877932630150) (lf 927848737836482614) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010609527555859234970) (lf 8043699249423435006004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 13154115652) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248952513) (lf 108858631045156) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573015638421438472) (lf 112161125793868) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 47834058006599) (lf 963875879145603136) (lf 47834058006599) (lf 47834058006599)) (node (lf 827461) (lf 311304) (lf 827461) (lf 827461)) (node (lf 3391803) (lf 9002893911361545863218) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 9150395787665754980368) (lf 6510092321) (lf 6510092321)) (node (lf 112713499443340) (lf 1008923970718318676) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211049) (lf 801717702841647116) (lf 7584211049) (lf 7584211049)) (node (lf 3490145) (lf 1098987168515031110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13745036271623) (lf 13086916632) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524299813) (lf 1080981565829988376) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287348761) (lf 122608700391460) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315739) (lf 9932963860) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 102265520816186) (lf 3422724115) (lf 3422724115)) (node (lf 12953559227) (lf 8265105214304626065460) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 990902981514461258) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 1098999263142838308) (lf 3293453) (lf 3293453))) (node (node (lf 14832328853) (lf 119859854393428) (lf 14832328853) (lf 14832328853)) (node (lf 8486466157489704943750) (lf 1116998269026631744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 909834881834975240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260741) (lf 107764756545596) (lf 3260741) (lf 3260741))) (node (node (lf 56628540203047) (lf 918813497142902800) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 1008923972597448790) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 103363488743436) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 14764802140) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11476770955) (lf 837765199141748782) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 819750795330633774) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 122608834625574) (lf 123709622509769) (lf 123709622509769)) (node (lf 974959) (lf 6979633188) (lf 974959) (lf 974959))) (node (node (lf 46730922074131) (lf 981891934036115520) (lf 46730922074131) (lf 46730922074131)) (node (lf 11806492703664705601568) (lf 900819989354315830) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976714764448) (lf 990907379560972370) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473695) (lf 14496235558) (lf 3473695) (lf 3473695))) (node (node (lf 990895282853200020) (lf 1008926176385433690) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14497161414) (lf 981894678251782216) (lf 14497161414) (lf 14497161414)) (node (lf 16846250155) (lf 972892974139195400) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 9003002003250161090620) (lf 3408207) (lf 3408207))) (node (node (lf 4093992997) (lf 95665833492504) (lf 4093992997) (lf 4093992997)) (node (lf 8929206034056095482002) (lf 14965571592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 120955675049996) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 499749) (lf 1008905279020367896) (lf 499749) (lf 499749)) (node (lf 51132995625029) (lf 122608700391432) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498612) (lf 972854492306014220) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13624500363) (lf 918841538044854318) (lf 13624500363) (lf 13624500363)) (node (lf 12282388631) (lf 927837186387722286) (lf 12282388631) (lf 12282388631)) (node (lf 136354476007638) (lf 122610042732582) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105583) (lf 945849385739436068) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645083369476) (lf 1080971125838446656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581217) (lf 864793388674187322) (lf 1581217) (lf 1581217)) (node (lf 876647) (lf 76968229961736) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 1098997064119549990) (lf 3227941) (lf 3227941))) (node (node (lf 270359) (lf 1080987066810892384) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 1080973870054113352) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389484621) (lf 1098997064119549960) (lf 8389484621) (lf 8389484621)) (node (lf 3227987) (lf 7969903274725300846660) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597579) (lf 837759150552727568) (lf 1597579) (lf 1597579)) (node (lf 1581231) (lf 1008911876090232856) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400632900) (lf 12818939916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 882786895388786708) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 107214463991860) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 8855301945472603127860) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 1004418177570586674) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 103361072824356) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 1117002671837872200) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115943859833552900) (lf 900825484228100160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 81370839941128) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 118758665027626) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 963849490866044944) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 981897974504915022) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 846753699786424332) (lf 7449731119) (lf 7449731119)) (node (lf 3440987) (lf 1098986069003403332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 107212048400400) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 112158508154904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 14966489108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018101) (lf 9002857866071852417044) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035172900632860393480) (lf 1008913531129298998) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1548349) (lf 927840484922605620) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 1004421477313478724) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 14093533220) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 981897979403911246) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 105561438453824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 891810587452260360) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 118759201898546) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 837748703850086416) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556239) (lf 1080983764853276756) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255348851) (lf 6936741460621285212172) (lf 8255348851) (lf 8255348851)) (node (lf 3228003) (lf 134153975529546) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740205143286557491204) (lf 123158389325848) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685058227) (lf 119855089664024) (lf 12685058227) (lf 12685058227)) (node (lf 66526963769429) (lf 1826852) (lf 66526963769429) (lf 66526963769429)) (node (lf 1130536563082215610) (lf 8117540251321749930004) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 981883683135504436) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 14497079384) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 11945787430) (lf 3522833) (lf 3522833))) (node (node (lf 12684894357) (lf 131948912214083) (lf 12684894357) (lf 12684894357)) (node (lf 48933166964745) (lf 927851482723237960) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 1098986069003108360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 108864268189756) (lf 3227975) (lf 3227975))) (node (node (lf 3959808043) (lf 1116971880478834704) (lf 3959808043) (lf 3959808043)) (node (lf 102158438020456222141603906) (lf 1080987064193646688) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3482023) (lf 9002984000946279481426) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 122610042732552) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355885383860) (lf 81366410887188) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 5167521805) (lf 963877534318641198) (lf 5167521805) (lf 5167521805)) (node (lf 1499317) (lf 1080959575597416494) (lf 1499317) (lf 1499317)) (node (lf 1794139) (lf 891806191083634730) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 1098971775351734308) (lf 2056431) (lf 2056431))) (node (node (lf 98966046916740) (lf 918844286085726280) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 864793391358541882) (lf 581699) (lf 581699)) (node (lf 942187) (lf 882782497342062600) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 8117369126630537445418) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 123158389555296) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 963882476215369804) (lf 120410416455883) (lf 120410416455883)) (node (lf 925773) (lf 666609713080860684) (lf 925773) (lf 925773)) (node (lf 3424597) (lf 120959433146436) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 900827137522073616) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 109956800512024) (lf 1974465) (lf 1974465)) (node (lf 48934106488855) (lf 1004421473555382284) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 93468420816916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 1008913530995081268) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648939) (lf 900818887158333492) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1004413780195098684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 945863679390810148) (lf 8658034753) (lf 8658034753))) (node (node (lf 48929945346069) (lf 927853686511222860) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311429) (lf 900825486912454720) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 103358119837704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 9003001993354556440618) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1116971880478343184) (lf 1564815) (lf 1564815)) (node (lf 6241755149) (lf 113258019848270) (lf 6241755149) (lf 6241755149)) (node (lf 16175194287) (lf 9395535884) (lf 16175194287) (lf 16175194287)) (node (lf 3277149) (lf 120959567364166) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1006706695) (lf 107214597963800) (lf 1006706695) (lf 1006706695)) (node (lf 33538661834789) (lf 117653516222488) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1099000914557960212) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971768328) (lf 100066497888310) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094124085) (lf 927840487606960180) (lf 4094124085) (lf 4094124085)) (node (lf 123709890977997) (lf 1099000917779185732) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326211) (lf 16375513124) (lf 3326211) (lf 3326211))) (node (node (lf 1794203) (lf 1080977171206242382) (lf 1794203) (lf 1794203)) (node (lf 113812943986823) (lf 9150566950839874437184) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986815079) (lf 1098976173398310920) (lf 7986815079) (lf 7986815079)) (node (lf 3473729) (lf 7969939293626715226162) (lf 3473729) (lf 3473729))) (node (node (lf 352291) (lf 9150449830861283524624) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 123153624596564) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 9002776796880513089548) (lf 8255332435) (lf 8255332435)) (node (lf 3178857) (lf 118761349382226) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2885787659) (lf 136352529055768) (lf 2885787659) (lf 2885787659)) (node (lf 12685058197) (lf 1117024657037197336) (lf 12685058197) (lf 12685058197)) (node (lf 66526426865689) (lf 12818645028) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389369917) (lf 9003001981259928535060) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 9150666023434607001652) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517664) (lf 14967079004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293461) (lf 13153894438) (lf 3293461) (lf 3293461))) (node (node (lf 14832607393) (lf 13087244372) (lf 14832607393) (lf 14832607393)) (node (lf 57729259970569) (lf 1117002666804412488) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 13556596744) (lf 1925227) (lf 1925227)) (node (lf 3539273) (lf 115461338054716) (lf 3539273) (lf 3539273))) (node (node (lf 102816082649227) (lf 1008885489690476560) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 105014769737770) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415253) (lf 882782499758440460) (lf 68727329415253) (lf 68727329415253)) (node (lf 3277173) (lf 990910672257384536) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 864793387331960856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076821) (lf 122604942049292) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 891794094777729044) (lf 8121147479) (lf 8121147479))) (node (node (lf 13758472331) (lf 1080959579020197934) (lf 13758472331) (lf 13758472331)) (node (lf 1581237) (lf 837768492375031860) (lf 1581237) (lf 1581237)) (node (lf 67626072694859) (lf 1004418177033715754) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023647) (lf 11945787428) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 109964249694280) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 981886979388637242) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 972854491231649800) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 9002857878166480322602) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 131954482577520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 1117004865827668044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 8117513256112264724548) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 107212048072720) (lf 4630585349) (lf 4630585349)) (node (lf 32439284441139) (lf 1117002666804314136) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 122605478920212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 97866467393556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 878304194132918326) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393259) (lf 7600977391653600460852) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817037) (lf 1004421476776607804) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018097) (lf 1098986069003108388) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573015638421454868) (lf 1008918479804039244) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1026930679425286276) (lf 918839885421969472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 118753161674760) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 9002857882564526833714) (lf 3506487) (lf 3506487))) (node (node (lf 6509830169) (lf 7896017190651223769104) (lf 6509830169) (lf 6509830169)) (node (lf 121509793800333) (lf 9150666037728258162766) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 76972793561100) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 9002956972751445442630) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 112161125400600) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 136347495596056) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603545) (lf 105015977410596) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615675) (lf 115458653700116) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 918836589504331834) (lf 1204243) (lf 1204243)) (node (lf 68723839311925) (lf 1080962874132299828) (lf 68723839311925) (lf 68723839311925)) (node (lf 123160135155916) (lf 14966931530) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260681) (lf 990910671452045348) (lf 3260681) (lf 3260681))) (node (node (lf 14698373275) (lf 113262784905294) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 1008911877969543232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 972880879511109640) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 1098976173398753330) (lf 3178821) (lf 3178821))) (node (node (lf 6778429477) (lf 918813494458548240) (lf 6778429477) (lf 6778429477)) (node (lf 1071978770998051014) (lf 981902374833176662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 801717706465624076) (lf 16846332147) (lf 16846332147)) (node (lf 3342697) (lf 120960775323736) (lf 3342697) (lf 3342697)))) (node (node (node (lf 5033517067) (lf 810743601377476654) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675319574676) (lf 8855247898978539700270) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426767385) (lf 122607492284454) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056831) (lf 103358119854116) (lf 1056831) (lf 1056831))) (node (node (lf 7748434236364146507923) (lf 107215269298240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 864791189650931766) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 16376127604) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490073) (lf 13288128550) (lf 3490073) (lf 3490073))) (node (node (lf 14832607373) (lf 1117010368419266646) (lf 14832607373) (lf 14832607373)) (node (lf 118760746303684) (lf 9150548940839411433544) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 14764703752) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 134153036005436) (lf 3260747) (lf 3260747))) (node (node (lf 1053937981793255562) (lf 95663149137944) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 122604941836296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306045013) (lf 8117477196528920117260) (lf 66528306045013) (lf 66528306045013)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 10939760707) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 927847081589604376) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045637) (lf 1004406080392364044) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 990873288056274964) (lf 16712130803) (lf 16712130803))) (node (node (lf 918813498284261508) (lf 107214061666350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136352328237236) (lf 7379562419573154644020) (lf 136352328237236) (lf 136352328237236)) (node (lf 104576584825608357357961242) (lf 1004411580500721714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 882808885621522468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 1008916280780783688) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 8265123232001670463546) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 801722100888010760) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 108863060230186) (lf 3440943) (lf 3440943))) (node (node (lf 1564833) (lf 819734300642705424) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 9002677717688710758412) (lf 7584210991) (lf 7584210991)) (node (lf 3211609) (lf 972885278631592004) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 1116982327450206224) (lf 2483200005) (lf 2483200005)) (node (lf 133603213615283) (lf 981896874993221656) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 909832138022010900) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259417176) (lf 7231970434992514236436) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1187857) (lf 100066497560630) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 8265060178308352278580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 1004418178778546244) (lf 68725718605901) (lf 68725718605901)) (node (lf 17248821441) (lf 1098987168514752548) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 112163273277516) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 981890277923520576) (lf 56630151028807) (lf 56630151028807)) (node (lf 827429) (lf 118753161691144) (lf 827429) (lf 827429)) (node (lf 3440955) (lf 7969885250431186681906) (lf 3440955) (lf 3440955))) (node (node (lf 1319057) (lf 810727106085814288) (lf 1319057) (lf 1319057)) (node (lf 120960038027404) (lf 1080981565829988436) (lf 120960038027404) (lf 120960038027404)) (node (lf 8657969257) (lf 846753699786440716) (lf 8657969257) (lf 8657969257)) (node (lf 3514795) (lf 115462277578826) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 117658683621400) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299797) (lf 1117010363385823256) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 108858027065380) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 134150351650836) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 107214866645050) (lf 5570207763) (lf 5570207763)) (node (lf 12685107381) (lf 8855401024664405458996) (lf 12685107381) (lf 12685107381)) (node (lf 778327) (lf 1099000918181838922) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 134148204068900) (lf 3375377) (lf 3375377))) (node (node (lf 12684845197) (lf 123156241842260) (lf 12684845197) (lf 12684845197)) (node (lf 1646665) (lf 918844280784126024) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 13153894408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293509) (lf 7969876248729490063420) (lf 3293509) (lf 3293509))) (node (node (lf 10846928735012479320070) (lf 927820696397660176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 9150666042126304673878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7969840193544191967244) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 134155183489116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 864786791604420654) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930391) (lf 122609103093798) (lf 136904298930391) (lf 136904298930391)) (node (lf 909407) (lf 134148203528228) (lf 909407) (lf 909407))) (node (node (lf 46732801155093) (lf 1008911880586788928) (lf 46732801155093) (lf 46732801155093)) (node (lf 11806492703664705601568) (lf 1008906378532257846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005191840) (lf 990910678095855704) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490079) (lf 14764703782) (lf 3490079) (lf 3490079))) (node (node (lf 990895282853200012) (lf 1080983770423492698) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14497161412) (lf 8855446071655795523656) (lf 14497161412) (lf 14497161412)) (node (lf 15772246187) (lf 990907372917112840) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 108864805060676) (lf 3457359) (lf 3457359))) (node (node (lf 2885984269) (lf 918833285130780696) (lf 2885984269) (lf 2885984269)) (node (lf 51133264076883) (lf 14965587976) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389300) (lf 9396092940) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p24765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0e3e185108e031f3428846ff8f9614420cbc6ff032d1bf637e81968df71c040cb46f98df6065a367c6f9032d003e367800e8d9b1b3400746c78d8e003a361c6c3001d435e024876285570ba415542ad85d20ab224fc4dd093d10c626f8430886b137c21a443389be10ca21bc4df086d0f2627083c8879b13841e6438d86220e321c4c31107110fb618983ec89e3136c27844ed89b613b2277c4db09dd43260e990c8a18b06f4862450389c6140a19cc315067142e60e990b8a12706ec849505d8d6a417283ac31920e942162f29084a0cf0c64833503f861a40fa82cc2e920b141be18c906ea09f0c3c827503d808e40f281ac3152069089617a822487bf13a41ef41f383a607ca0fbc1d303ed07d60e981f49fef0c647fb4335862a0cd2254c4e509510cc618a8330873b0c641ce439786320e5a1cac3190729183e0ea860e87b313a41ec43d789d20f5a1eec4e907b90a2e179828a87eb0c6c1fa42c585e20b1215fc2f1057d0af617882bc83f3074c0fc424383aa090a123c1d5048d0ff618d83fc87ef0c6c1fb435b862e0d6a226c4e70899112e273844a8893139c224424b83aa092a122c1d5048909260ea824883f7074c0fd435d862e0d721acc31706b10d5618b835486af0c5c1ab439986320e621cdc31907350fee18d83fa888b139c222444789ce111a27fc4e309fd12c627284b0895b139425644ab89ca12aa257c4e5095d400e18c900289fb138c27e44fb89c613ea280c4e30a0142d618d90b4a14b074c852503989ce40e282ac1d520a94356024901aa1a704dc868c7b90deb1ff437a50cf80820c92866c51f0c0d432e25e8ad88f331efc3cc47338ffa1cca716c601064a1d7c3f84e279c4e38b2864c21d010207da863c6ef0fe102ce05b80b300590c961868324a18b136c35a84f09de316a42e14e2b9c56100c20e84191c9538ae7158411081a3932715ce61084a3e521fcc31b07f1389e7138e2b084a3bc2713c411081a389a7cbc4111f2d430e35684df21820f8c3d187a5101e202c3da87932132061c21a50bb837a42ea860c1470cb60f8c24f44f589b613d22d5c46f08ce115452d45a98b5616a429750bf8f721fee3fe87faa17b39bc7d2840f1fd50fe62f283f89deb139c3148351089538b67168f05081e3bd21fcc0f507f142ee26d86b509e2417c80550b9863215fc2974339808e0ce2160c2f1058142de27384e3090d42d627284e707e908e60e88238a1670c6c07583f8a1630c6c1fc50af80ce42b63ea86d98f661b62855c0a5043542a628881e30da21f32161c2f10585429e0a6817ea14b15fc04381f8a1471a8c2fa86708a071aec2814fb99f723e7c1b48f829f730dbc1b18fb89bef11dc5b94ded88c611742308b809bcb37946fb83a11bd942861b78537064937de1d28de59bee0eac6f2509f8a7a0c9a3afc7b30ebd1bbe3d986ee9b171d84378c7470de135fe6bf8d8b081a359284ec51d0a3e199a84dc68f0d220d2c1eb509988ce13c284bc6bf0a0142562cf82ed014a086217fc6a705ce06f416c82fe85fb1aa417e509389b61ac42795091862e13a4273835ca1171afc845508f826a1074082472790061c9a846c58d0b1e2e82845c4e3038e140a844c0b101a9421e29d853d1f25421607a83fc85070bac14150838daa1d62840c45108ba28ea82ec2e720b941fe01b8322a0fb0c5c02b80bb06b941ee0e781d11e1941e6228845d14b141de7c683ab1fad41d603f8396a0e7139c808802d029206c238dc80f0e3541c60cf81af01a941be03f8398a0d341bc8348f84a0df0e841d68df4a0db357c835c3a11add41a61d483a11bcd0f6e27480bb07b5419e03f839aa0cb0eac1d78de6a0c737f41d68f8ea0c3136c0de905d09e6417e3a887bd8f7e1ef282ec1bd0601416e02280e70059416632d81470555415e27282f10cca1a7a82ac5e501ea091a0c1c5d50a5e18843054181830206640c1505384b2109406e8106a0a314e40ec504f8aaa01541a3504d80ca412e38286d5900a1b52824c0bf00c9411e33484230c05411615a81b0a0871d6c3eec7f50fb9410633586028d971b2c3f786028ee31dc44018756a07f15040208425064d40f6295851706730edc19c503b8822037c08350398c5a04a422450378e121bb63ef86eca06b011c19a50338dee1efc3ff503189c6140a817c3190afe021c1cc40e781ce03940d850218ad21c3e810870e87b716dc1ed502d9d0a080c751502b89d216dc1ef502984063a2a199c3150665409e02c802c8e2b13a41ed46d18da21c523b4c7b30ed1409634085c1101a203c3f0502390061dc23b1c31506711b163628762a043200c3e7501b862a406a38bc8030e2d407e3b287728f131b2c3c447d18aa20d12364c6c90fa140762b485090bf91d963648764866f0c5419b4711900a1c4280dc54706714066355863aa02f200c38750158aa615a2809c7bb0dc71f9c37150118246049c016500f824a0484016500d814a0332805c2e705fd183e13480e9048d182630785170c114026234846708a2297a803c2cf160d40160cd81a302fd400e0a5814f073540061d68f5a9fff06740d2817e9ffb0d841b7836b1ad537466e88da704ae378a7fdc93507c624ca7fcc68b0d0605341604ff7808e3fda6c7c0391ff200c401a8d8e9ff300e468e803b1a0900e60198039007e341a7fbc3b30671) (q (ReplayFast.packedGroup 6 0x42345f38593173d37de231846f177937b66f68a6b1466117c52d4ded9bda37dc5ed5175a2ea295c2328a36a2fb45f48bf51838c2e45ec3ff87bd0f3213d40c38434a2fb11cc8be5181825211328bfd17f16ee11d4518517f88b6117451b517d88e2116452f517b8c2e18ea8bcc14902f13e266f283a9075a3e22077c0f301de06c28bbc47308d22dba8bac47108ce28ba8b9c14d05be05e28b8c1b522df0b5c17e516d85e205340d8516b829a0b0a8b4c1bf013602bc06a4393829e0e4c257516780c2451a8b2c4c308d242ea561c1f70b622b0a8b1c5b701760f7287ac11f21e943de16581e721ed45860b380e6a2bf0124087515d855a457480550c1837a079c165865b028e4304156915d8e7a1d2a577caef0645456e0de90c0a2b3404c0654737823e18740cb8737050544fe89f80ca825f06ec26d80cd0dbe1b8c36787bb025e13d28a2d14502a6090a8abc05103c54556030813aa28b41548a28244a2a715f40fc51458bc612b23bfc3cb0efe1eea82cc23720b1445626181b72229449e0748242a24704a4225511588d241fe278907f0ce1444e18d8319095544460a6817ca1eb187414150e58b3a1b7c372877b0fd24512871c38f0d061a1c25781a50e29432e37a86f8a15706942574af38d921f12577c56915d71b243ac4ad98386449a0f2c0ab03ca44d2566c6f50e9a0c02561c57f0e2926f64de90e304622bba554c14f09a205fa54dc5150a4a182a53cc2071d9526f64de8af315b22aa40dc86a905b22a6c04590fb21f229e40538acd07b62b0c57581c32156140435d9112a1572bcc56c8aa9137a06e416c86a91536022c87c80a7159a43ec53c83db1586432c5754ac3a156131425c90f515852a6e5798ad915520b644de81b9222a43946ee8aeb011e2a6c5614ad983822bcc56c8aeb0d7e1404865c4d522452b6686589bd15b244428a8c68f0b85432e1178aee95cb070c26a91269537070c88a84d502fe429c0a78a9b15ca0b348658f72a29f029c065514da2120c928a5c7910f6a13d28a4c7bd09e541ce04c9072829705240a5802ca28f045409d5145879a0d942e05143829e05fa89fc6e30df91df63d2877ca1a313d4868813c8e4b151c30546e7814a1e0c3738725227d2b660dd914115b2424a8a0c0a50f6a1eec38d86e3227f425410280caa27b1aa416690f8a277189434f5139870644de2d383ca8bbf177c34f51358b4e0862872c2d921c944ce2b491318d921c12897c5cb0f8544b63a887bd09e944ae3468448a253029406551278d761402892c31f1f09446e2a38336a22b4454118911522361aec0e1850109aa2bcc891c593158544863f7874aa23f06e404790f8a23726f4575911b15e544760f382aca237446c55481bb058e439288dc22f222943a60a790e8a23306fc04d9088a22f06f4855511595e6444e2c68aeea223089c53c510f8376018423984f521a204ea886c3810795442e0238332a2131c343b0510780c211cc067901309e9128632d83830941441605583cca207199425851018dc6032a850c59d214143fe05383cd06d2170287ec517048d43ee05290f9a016430c0654dcb8412372a87bc1470cb60ab287ac38f15c916be2d785c2a1e7045c09d50f18386135428050ef829e12ba876c1a501a943ae32a84a0a1d30e3c25750e7838a1402872cad92155438e2c68af2a1c30e3c1ed50df871e43760ab8665095d436e1a583d8a1b31acc80550c38dca1d42860c6b5201542ae35a900b20be13ca850c0a70795427e3f285c08def1bdc3a8509982ee140284bc5a70435423e3c4875ca0ff1fbc3db5065813605ea831c7c90f69418636686fea0a7065c3e64e2d8a8238b256cc4c315b141462d685c2a08f0d2c225501d814e0332806c0f50bca092240bc5352039205630b90c2902700cc84748118d5a4262407c53b208d202e173906090134194831480589ba4302401c03721411ff617690aa8feb138c84b42fd85ce0bf23f3c30d213d1f46186907e8f7f0c3c3e847b3839641423d4c04120a50c06173830084330bb410c41ed839e07b23aac1b9201913ce26d84f2868f0c3c1a3428585d60a120f1c1cd03c507860e681e083bf07340ef421b85da086a10bc2ed042d0e2e188838a85030bac14042a985d20aa20ecc1cb03b108ee0e8823a85f70b9c17d42f985ce0be2191c30d06450c861868320864f0c3419343eb86260faa1a1c30f06850d16187834486930c3c1a443e786260f9a1f4c31307d1128626e84a0879713841e5449d89ba127237dc7550df51d4e3aa87528e8b1d543a247398eaa1ce2392c7550e491b9e3aa86e6832f1efc0cb47818f7e1e023a3c7bf0f511b963df86e48def1efc37b400f8e8e003a386c7470e191b6e3a386da8e571d1c39546cd8f661b323d8c7b30f611b763d986dc8f171ecc3c547e58fce1f923bfc7e70efd1db63f3876c8e431f9c390478f8ffa1e3a3cac7fd0f291fbe40588088f4b202c3d2473d90161cf238cc80b0e311f2640787c88d9f203c36747a3901e1e8a3c8c80f0f211dee407877a8e77203c39d472f901e1cba3efc7df0fdd1ebe3ef87ae8f431f7c3d047ad8fea1eb23bac7f50ee91e7e402879e8f87200c3e146c390061b0a3c2c8030f091a0640b8680901b204434047cd902a1a023e5c8130d011f2640686808a231f2428847c78f8e14423e2c7c50a21) (ReplayFast.packedGroup 6 0x48be28a8762a45b0abc171508589ce1394842522b85160a7a914c0e9021d431e8638602a44f176c3065135815644d2912c51521ad488e27384e50972130c5dd4bd789ce13945e184b517ad488623d879f0eb1487e06f85c920c14876359859d0372427e84f8300a4371acc17d509fa13e1d3a56ec46315b9485e27384e523f147ee2ec90b4a3f303ac1fb51f78c92121a842c31b210947d613081d8a3df19940ab82c2a3db136c26185f3102242fc31d4aeb95d6159a876c19921d9473e29a91cea30301540f050a98e7a0aaa68ed0a904ae096468e50a99a3e09846964ea18a4a07e26d2c6b70c9a1a542e146d586060b8a197c4830a050cb62bf839a805f011c0248547065e0cb401786d51b4a10447004e0d853612326d2c6d508224602688cedf041238323c6c48d0f1a1adc34f491389ae12c60a784b08f1b12343118484805f333401786d58daa365a374c55300a2078236ac2091c31160e12b8e36805f14542988513005e005400980112386160c69a85c901be0c4c0e5826104121b541f583ed0856123c1ad839b1a22344c2a885710a221bb481d46d584c247bc3c645838a2e14c428986d50b0647ec28a85310a263a5c12c91f50dd11fce2a8836900a60d12374c7f10b921ba22c1c5130a6247ec2e480df0a2e0c4c3f9824d04be091c1248da50f1a1f5c1f5842b06b63a842a883690ace244c5af85830e013a8675082af1d0708147414da584f21b4437582051cee0abc73947f38fe647d43f847f38a2614c48fd85c90a2a1ba68e786010c62485c2e480df07d60fb4215848f06b60e6c2448ec31d760ea41b48b5e8dab172418986d50dd247dc18985c90dd236942e480df0f1a1fcc1f590410856369c1ad82671b560da45574da58626172437491f88dd7154c8ab46e9849a098412f82470492369c13c82af1b42368c0e6855300a215cc85446d58daa09641308da48dab172406f921b020a1ba437586ed0f0a1b5438483eb0f6610ac1ad91ed1b55486e09a921b23ee36ca90dc5c901be486c1b4921d07d610ac1ad8df2a43b1e3438687b31b5d486e2e480df155e0a6c244842b07d6485e3c691f98de240ea8e1d1811c011b1e38886c6a30308247674d019db208247034ccd9bfe08247664cc987d618042158cc38c62122264ec2091a3132361d68322989318b48c04c3d807600d46874c2d8e221c12610c5450086076260dc6af2016304e907863a83bb318c0ee8c13187a30b46318c491986308460d8c4d1999306e2118c1a989347e464e80dd04aa308464691f9193a037412a82f5189130b661091f9193a30f406e825505ea30b46468c4994ea09c46248ccc991b470c64682f11892333413881e7152d312601f8543206d30b661e8417183705dc6644c1383ba318c8fc8c49182630b460d4cff84e2182260dd1f91836037412a8545008640da618c6cf0e9130b620d8425185a30c4626c2712421312690b8cff189205dc6254c49883e104c6268c4905e60bbc90c4cff85e60bbc210841b084a05dc6808cff243309c48e05217a386324c65192170a8a010c90c8c4301ba40da90cc25704aa313290bc2f105de485c12682e2a42f0bc417a8271152e079c53a5037a06e041a90ac0e30ba60fb20eeccb1040e318a0edcc81039a0bc417a81dd03b61c04361856f00da07ea909c13500cd48463248608a41f1d4c400520d853e18c42b4520b847648263958700a40f1abc18052058a2a1494302520389220fb289ec1b9227947e68fc8c62a4031b0c37451f998b647e28ffc0150046027a8fec01b013d47e665d91f10086472462191f923f633828fcd1f919ed47ee13091f6a3f30bc417985db04d609128fbc1d90e1647d6377903aa08310442e49040a3e30bc417991f0a3a7474c3f951f380a2019a8f8c269224d47be38687b2a3db0da48f151eb80ca42b42b351df86fa0cda8dac69d0d1646d2612cc1923be30928f4c5510acd479e0ec91090645332e29281fa98df00dc192908300c9316e63785390a6e316a637cccb0a8a31ba8f2c11722f640ce8198136a3c7014c03351e180220074087514da29a07628efc2f105ea47762bf808703f546ae8d5880ea3b72bcc2b45131a262159a8eac53504b24752899c53922661eca8ecc4e10156065a8ebc7650d8d47562e591ce9a07150c68151d38e1a07628e8c631091915d603b85750719473e31b841d0c0147362a38338a397176430251c985e20bcc8e3c0f50bca092a8e2c0470ec5470e17882f5237946b68d681d8a383192414f51bf8bb218328dec07d03e546ee318829e868f0da42a88053068d46e601f91b7820a40de81b81d8a36b170c8d9c2f505de08ca8d8c439216546be075810ea35b18048d5c7df0e1146a62e58600a2ff118c8bf51a785d2195c3e451a58e5e1d228d1c6b321f306e487c51a18ea61a021f9c51f06b20fcc22645df8bc6177a89bc0ab226d1dfe0dd80a70efe13d28cfc09b037e05fa8cec0672097412c0ec5027836203bc813519b82ae1994256507f8d4e41fa868c1b700c243428ccc0ad015e00b28cbc6b909f5465686183008feb071c3fa51938c560a2a8c8c6a7097213ca8c7c4b7231b0e0c7e1518b838a40c28c4c783230f1d4c82e514f8376453a8c2c1bb09e945fe08b861708694236399873ea0b708d42f4827697cf01f40e9905a850b045430c8284973f))) (q (q (ReplayFast.packedGroup 6 0x488e2e5921781ba08ea575caeb0645038e18980e2a3cb118c8f2473789be1cda8c1c45b2305441e0d99106a40714ec92a504184be4102898c6a32261434623990d0a22b1a9c88a51678366459a84cc1c3213143ee0dc90fa902b116c40a4bdb8b562f6a63ec1bb18f9315622d8c54a3eb00f491a4c2b881630aa5ebd22317ad476617691d8a2ef11d48bb5139815644e2250c147094144a60dc91289023136c4084c3d808630f21c9c4d307252aa60e18aa8a1d3134c8744803861a200a77bc5510aa63bda8f6c1d503a6477e17191b7829a0b128d6c537249d31de2088c76a2b30db420d8324a29b128c1cd51238c5a448a8a5c5db04d6182a898c46723d943fe30c8282a18f134456c5091829e12b2842c1c309f93db632e8f6ca06f01641ab50098346066c0bd4f6d829e0fbc26984ac87e7007409183f29ec315dc1ce4f5b80ae06c27abc0a707913d0e2328b83179e11b4536446588ca2dc42348a3888cb11942398a589ab7356c71c824f1c39356e12d82511d31326e0df80af036132666ad8c9919360da47c84c999932357a6adcf431932356a7a1cc9b1efd39c61b08eb88b07160c729c25504c23d322c1c5831cbd38d671a825704aa394a71ace3504c23d0a64fcc9f1eae098471d4c9f84ae09547384c9b86de0d8c7d84c999af20d846b44c8b84d2099c0be4c798bbe0922430c1b5026d217e42f88610a5d1eb622d8c788f0f13343d68786990f321c1d583a11ed9321e7b083a51eb52f6e8048a6b2012115c5ed4265846e0992642c59d014e1d443a786e50f021f9487f80cc98ff396c76582611fbd133e2d8852e8333133c1c790e30a0206640ce84af0d1e1c5263ec0a522b2424a405c6b510150f36053859d079913fe0e386bf09fd31ee03e81f898f31ab48bd4c77807e09848634c7599be48cc64c4c558d5a06dc8a5917e98a7098412c8c54986f151c8e24c2b81be480a60bc0df01ba329a5ffc5db0c0d2fb601f903695a3493461547918f221fda3cdc79b18aa096c64d479b84aa094462c45bf86f212122afc42319f5153e3f987690e1515361ba848a8a1b44c40ec450b807e47d21ffc4110c0104162a98bff020a154c1ff8c77235a154c1ff8c77020a49346238c1718a6093c93743ff820a154c2a783ff186e322a1ffc54f020a176c1ff825b18a50ffe2a98551210a32142a780df0a9a04d40198105049a142c286854b18fa424493883ff18f2013400e86d3182e1b0c124806f055e31d21ffc553210a321406f854d026a00cc1ff8105049a142c286854b212249c463c804d003a1b4c36d86c304921d84157880318ea31ec03b925718fd153e2a9924d188e305c074804524a604122a6c1050aa62b44645854d249a311c60b8c5304ba49ba2a6c55315a2322c643855f18f60dbc01b81050a0a109412c83250ec21bc463b9085190a153406f81008a9b154c5688c8b020a096463b9085190a321c2af8c7b06de00dc2828425064a1d5c3c2850901f60fb409985510aa6321c2af8c7b15a2322c082842501f6327c5f6812d09b2153c284836f006e141419287570f0a096463b9085190a0fac21b879b0df61e543ac86c90a9a126c3e586350b7e15b264fc36f006e141419287570a16143402786c3014631ba568c55324be321a2afc55f0a962b44082824d0aa2154c8a68c8b0c92151c30585db193e46b612a8c52a29b041461bc26118a5157e0828553249a311c60b8c5324be322c12e8171196904162a885530a960414643855f18f631f4568c4e709d20dd41aa455f8aa630dc2af8425081e2b44645455f8aa60414643855f1916192485b8c868abf30dc0208c530a0a157a61bc553020a321c2828c4718a6485c92f8043190a322c206855fa29a1414284855f2359041661b8553020a322c31b844f0d2e1a2432683ff14ad30de34b844f0d12041432683ff247104162a9810515a347ec642410587fe138c2738c37020a2b5422e8ad0820b49cc629855317fe0dc42a383ff089e14142a5803503b21c2c37786d900ce49c40048105188e01248ef4105807e041261bc3ff0aa614141398c53186e00fc06f91b7026a2ffa939cc7b07fe141493a8c528eb71d6c644c7dd0b290ffe2a98c89191647ec1ff8c85080231ea644c553080610749398c8487ff154c8fd8c8507fe493464491cd182d49d6021836b229949ce90b8c46a4e3139c274835521220d7c0268066a4df05c463c526d84d248a2935d0170da549a60749267808a043a932c0432299498e02885690e1e0782930c07d03ed497e32490b6a4bb1b6c3b5519d806a01448ce4adda4ba2b74503525d88b611d4502525b89ca13a403f839ca4b3011c19b525789ca13a41d9907495e72bcc2b345d3826e1bdc80540e381c6174c90552558cd217f2929c24d021d49461128232a49f0dbc3e8524d8412319a925c5530acd314e2a98c52a18b06f435a830120be431261bc553186d492627184e70909491e3348b9898ff154c63f4ce5a42e339263dc55318f5491607482489913154c644524384ea4842920c491242948fe3fd87caa47348fc27184e724722f0291fc4e309ce37da91ec0550aaa0d12863c5c9218e40ea91dc5170ec548e622e8bcc9bef11d46fb5237822e06dc22e86a721a613c2365c6cb0eb948d61d18326a46713942749231810e15fc1ce439589ca13a41cb83950026) (ReplayFast.packedGroup 6 0x4aa452a934188a22972954c4692551372e9a082011b954d069a08daea47314e41b480531c593d7e102820b1d0134266848205041234aa6abcf5f1aad418620284171fd5398e20e84150806398a6c0c41f080e3602769c0512471387e02a90609a533b4c70f84111db934961d08ec09a434d346908d25081a34a29a6d34d084a103c6c0534d9ace10446b0534b881e3b529a4c5cb0c054d1e2e486029d5f3abc70a84111d6d2dce22a8b7294672dcc22b8a328b6316c4833930aa57b4af46a253459aaa3dd41b78f5c9a1334241008d06a68708249a0c2051d094cfe0288e2ca09b0144826533d80a214e4716504d8a7e38b601a904d03b117fe02084251c5917962e485fe81eb179407a4ebf8a7e076251bcebf146d43de39d90f6a677079c3da871b22691d0687b81e70e821c8489a5339836a4cca6f0cde104123a9a99bcddd04123a8a99acdfb1e4e07fc764463d8d5e18f4180530781de0fda8bbc1e7226945d62b185c0946f28dc9838b6f08ae2dda535ce63081a393a235d17522ee28cc529846b14d54cce3598300a66344b482e4bc19782117452b532f8aa644ca2d5cdf70b56293e5278a52a65b066c0d580d486ef0c5c18a8376a547155c951532b898a13ca929c6ad08b6494c3d647318e6243fa994c2e90c3208dc34087390e8a483e87f907f83160aaa7c4c5f308ce130c83f4de59bca0ebc7c4463da41e18f2854c05503c51cc685487309deb3bd4297532786961132992c6f10fad4c663579318a647483c8bd532184b6397a98fc1bd09e903d607a83faa63b070c8185177a2ea45dc23b846f16d54c6e1b091e8a6331a8c5ab53178d5e402a98acf4d049e3b3a989cea31e62095c7bb4bdf97be4c549898a68a62b11d42318bd8a627116c52e531188720de2987c55706b94c362ed8246a61702c41ec4b538d5a1abc5a95309815e016a7d6cd751f5a0da47ec4f799f42095c79d4f5f9ebe0dac1b88d509ebf3d8c1b68d589aaf3de47af836f1aad4c1e237846316d128de5178a3108aa28da75fcebf08c211dc2368bc09d7f3afc52b845314bd4c166ba8f8d06de3f62981d1231bd947962ab8354824b02bc092805a8b73144c2dc517d8d5e06d48f24deda2fa37b2822c0e9208916e628a85b8a08b4664295824680f701ec03c81b08d371a7434d92f322724112980c05706b14bfe2bc81f6a5fb08dc87a52fb810606c2527c45b149d45de8bb8bcd08da2e0297cc36f1a2d4bde0e981d511f64a4446951158cae0b4c88a52f582220a2a406c5f50d5a20323f1c7e30c794bce2bc81f4a5e31e643a852ef822e185c96ec46f25b94bb62c6858f158908fe16f823f247d4a1608a861925094bae3c08750a5d3007c1ac43ef87de179a94ec51f0a4a16e22d9c4e10942196c2d95033822a186481946f9a53a1be2973d1710bea304a972c1d101c54b8e241918aa5c306dc89852cd8af24982406d2cd09e116ce3d2880c899f16cc26752df8d4617cc31d5121a242402a96ec0ff0bf240ca96dc5631d654b6618d831708894b5e2ae87c298ab097c76d467384b23a62320c469022e31548bd841124e918f632086730c794b560a783faa5a70b3432b92d18be619c2967c2af25194b363dc87b70ff61fbc31d8679214544e604081f697472e8c2fc8ac489df06dc260842509dd1df6250877d22714b2e0db811509dd4b262fd89bca58f0b6417e52c581be2fb2961c14f09a612ba819d0330c754b0635684f4a57f11f428144efa1a613ba95ecf2b06de3c6a95cc44f224538d664f8e1706d204f208fc11f0869327e64f8e3525723b7a946c5831d9e386412c8e96a4bb014c1a3925d00c904f609e928ca57734546ff836f1bcd4ae612c82611d3546063b49180a56f34e412b8d4ca56b1a9c26184f0a5674acc5c2846d17a14ace23b846f16d939c67668e711d594ac608a90fea55f12bc254815321614ab616a92789f731bdc43044378c2e10da71acc9f1c41385e71a8e169b0b3ee46c2504b9a6a3ab41b78ecc80c7412c03152ab8aa244ca954c45d177d4a9e0218326a54b039c09552a3869616e2865d0cb026d4a8603e8d449e430d8c790501388e64612063c1bb08e213d480980c6a30315548c0529f833640c278fcf1b1e3e0d8c6a24d1d86ce3ec209ecd1d1a5209546a74139827a061c09c529d8e6643fa5efcbe514de11745ef4ebf88be11ac5274e95876e0cca70bcebf1c2e096474a529b85ba31ea94ccb950b1a2e6294bc58d166d4a562c6858f16c94a4e1f18c54a34318648d05289a51229bc5e8846917c94a460ab82c4a51f154c374870f8e1e159a946cd1d1a75469635781b523494a2e55390bb15d14a269448a6908ce2952944c47508de2f2a7fec619226136166c28ffd1ac545d68bb9174a50f06dc23a8619022a1ab427a87b9250b1bd439987fb21fe04dc12c863aa5071a8c2fa863aa503186408a9052a4ff1ab40db847509e949f61578c7aa4f70e843e847698e261da482743cb87520f2a879c46321e549e60de9270a34b0a148d2900aa4ef0ad40fc5275a1a613d2939c33d086d49c635a912d22b549be85680649d8b03bc1fe4eb38c3218fa755cec51d660e947554ec587420eac7625255806e019484187d0a4a742fc27a523f829a0b026edd23f0c7d1f8e3fd87e29bb3376c1d08dd8a49f01f404f5239a4d6019291ac1bf02f1)) (q (ReplayFast.packedGroup 6 0x524085817ca06717cc2379032a737442c0c3817a8f23185c8bf87910c754e661668f889d3b3a7412e8e3c9d3b3a7471182531c213a76128825f1d394e5e7c98e159cbe103c7ea472d9c2a1cb29cac1c502054e4e7358e1d04ae38e29c8c17321094e3e35c931ca71b3ac4768840f1c392f662348bd8a717048c9ac538994560b4450b4e4f9ca21054727538783ee07cc9c2c57d05814e0e2ac862306b94e061ae851d07394d663118448a58302c405683988477172c11d4fb58a6e154c5754a219f6a2882932c54524c900be199802f06613ade0dd92c08e5b1cb475b508d894603d282cc2d1046e416484690f4a65342b42b453258af612941cd52fb810e15fc0fb52a58bba0fea79bc5470c19391e25183fa9c63095c12e82611c6138f671e825504b63cda71ece47049e38f2064d0c301913c860f980b51e414a0e28a85250c192a7654e82cb1555483e06b83faa3a71d443c0859d014e443405387510dca032c04583bea277139c89d51578bbe092a87fc1290c5a0a2a3f2c0e7021d18fe160865f0c1906260df817c819f01949359156819303240c480ce89371aac3a6874f0ff61f9424d863e9f8314dc1b78c6e9f77144c28f860c82330b4408c4fb594b208bc79ec58d14a9387e0f9808125f52e8e23984f4959b45048c245e1a6b217845d1485981ea312242bc85910ae00b24d5c139134306d4566473fa54a06c239ec68d08991cb670a8f3d04aa3942363cfc1075237ea31cc58f0b262f4a132c2651f0513fe289835a89f7074c1124471829605e20f0c6c703c10fb680b81de839f06d40dc89aa80df073c03786c285fb073470f42818a86474c9a342659f7610347da4263933e268411b899c8327037c20881858b920fb208cc2370cae17d4907872d04c6046439f8201055104662fa86570d4608dc90788070ce212cc30c87f70c7214cc39682652506105c2278263007e1cf40c282fd0e660a0495890ff0aa6064c08c93290b7a11c427d8b41045e29a227dc4ff09f628a2238c41708e204049928566830b08dc0c2520f8e5e1cec907505fa30a417c999537f829e070c268817c8f4b12f44024793814a44fa0aac7a50f25054e0aa8152a6fb170c35b8604a6f7071427e53798ff64b7a9bbc76320d14dd60ab86650581411e3118481208d4dce2a3833082a7054c0165371837e42229b7c3d707b21a540d5844ca1570f5c1ec868f2155440e0ab91028cbb1974330852ea6db02c41ee536b80920cda9b4c22f167d2f5621c84a3229a14941fa4bad8c6e2eb25d8c4e109ba137c26d8bd506962ec29adc38926b613229b3c6b70b854d96311864ca6c701fc04f536184c2369a264c4dd09b613229afc4dd09be17241f3508f89ba137c20685c9211e1f9a264c6690991423e84783e68713138426e857107114d7684784dd09be037c1f4535ba0461eaa77ac31506523bd227dc6bb09f54bce35d9050a3bb014c1a151538ae20e3237cc03100c9036606d80d901ba1be2790d2f323ba1c5278ec4771d650cb6043832c9c67005c012809e9c2b385413082571c653c661b78f209a873c6478e83691a8537566da82571ba93a4e15b91529c2b385412c8e92a593177c12248b5a59225bc4cd85f911694b262f0896b0bea229a2f0c5f3259117762f085dd0d3d4d665cc8ab90bea2e5a2eac5d70baa1a7a991c6af26460c02331d0670cc615fc161535783720b64805535582160434059535383720b2c80550978156425a998c6b5037a4cc2310c6210c3e14ba9a8c301031e1d3437a9154a2cf06e45669166a32b06e48ca534f8c2e118c31f534d8c460d2c82381ab07b946568ca80cca633045c30b86af06021d3437a87950ff621848bf84110c7510de08b8463086d476623e834b06f945560d991548def1bdc99951858d62461233ec34b22c5126e33e85c080d7169c17684dd0e9a1d443a4879523b21f2424d843480d3188c225400180d6000403452e985be45aa971c6b9090613ea939c35523ca44b62ac869e9fdb101c20f8fec8fc7158c3f1912ca417144c19b517580ae0d5a583c2d105ae2c1a8aec4d515ca1fd411951598372402a642c1b90d663214805512d8d5645d27f5c4bd07c63faa370c7fb0dc144168ca80caa00f0c6418a83b8952f401c16a82cb152d401e8038aa2a1b3135484245238a464ba283fd07f153e0b6455a507f85aa0b6c597445f8c2e117c9394ea7814e468a0c6c65703191cc61018ea6830f01241994185830e0614398473d8e9a1d24399873b20fe0a0a156c6af037a4174238912c831b0b2c0f386b30b3e0ab410c8189031a4572156c71d0e361cf43a482ad030a4362084c5c30465040e35c9030800704240018102a0873fcc1b48fbaa08300cc8ac4c778a8631da813c53b2081205625a88149ebf1ab498c4b538d562d4a6e3c5a722090fce31283f29b4f00d43d94bdb8d724b8a11fc65f047d0e4e330839296ef0c5c8134b7383a2482a5b7cb6f16e62e042288b76979b1ab42784bc18b2a410c1904a4f97b6293c5e08bcc949f37dc5274b7396de119c5b94b6f96d62dbc22d8b6892eb25d44bf83e312d1368e6d3820b0406081c6d14da79ebe369c1008dc69ebf08247af52a9a5522f2a8f3c5450086479a6f4c4111bd14d2e9a6934b1c454d3620684251c3535ce1998331002a145c01790b11fa63eac1b48d72a553) (ReplayFast.packedGroup 6 0x3f541bb896b0bde17ec246831506360d7c72b85ff1f1521be1bb898b119a256407c92cb10dd264e18a831913263b0e0b983bc932725ac18a89930822103c7c9499392d60c544a9437793260ddc572893a92a739242068e5e924f0c6c72b4377932638c44a9831906363b0c1bb89271f7d3b0e4c98e3112a60c5418c8f85124f0e0c9d9898086ef264c4b5831f124e0ddc23e897707c6431c4c049939326266a662c40d1c01264e662893b0b16264a662cec3073e3312761d0071276264c2c5899a88bf06dc93a433d8f6a1dec3dc879508be0cf40c783c89ac70c5c18d86171ac53a6616e882e9cd73c3c12b8f2e959b06ec5664e3d85ae456a71cc52b0a32149c29083170636185c30c885f1892213a6c2c2d912b242ec25984b92226246a6bec3170636185c30c93c09ae30b7c888494589be13744b8485186320c6c42848bd862e0c6c45e8c49128935ae30c92b1047618ea47ec3170636045c08a88fc8f5b1ab44ac8317063618ec3d68d638c3223f2447c317063621ec624888e9a7f25640274cc18d52465244ac59d0b3e25341ef889492b325646608d3f10aa114c42e4d3f88ae118448b4cc1889e0dda4acccc112b2113c29585190a4e148442f846d06ee2462662c4d512753306660844f27760c5c18d844725b221bc0cd8685198a40c44c54cc588d24e92660ccc108ea119c42e4cc19982219c23789609983113c96c8685062e0c6c94f844698df167c4a849118caa1aa433848d583521a7a45cc2091d49220e9d7888c905f053415e4819a7724612132c315062e0c6c13283611fca10347f943e584ba096c7354055821e2402027c315062e3614027828f06ee22e4027805505360a5c493882d10aa18640da86af022a0c043a686f50ff6218431d8425122d015618a8d63062e3e0c029831b1f2a3304662804f049a0ddc147829b052e3ac445c8927105a21547cf8ef3006a045430c86af036a48e43d983010e061d3436290170f0a1bd43fd87bf068e1ba4430863b014e01ac98c80d90309013e1bb8315114a013c7588055062e0c6c6248919052a0a4c493882d10aa1abc0da92ef122d015618a88a50a5600ac1238f3b04ae0f947d0404f86ee2294295802b062a0c6418d804f1d863b4402a88b9048e3a6411b88d509223b5c40c8ea502ea4e3448b48199d32094c1f28eda80ab0ddc027831b1da20154206891680ab0c6c7688d3f1c79013e1bb88a5009e08ac1178231110620b441782d5103201542d38e3112212066117882d046220bc0dc82f880ab029441687510e921b9438d821903fe44a2027c377114a249402783df275e08a448882d5105e0824753404f86ee249402a8317063620646248919114a1514441859f1ad620bc116882d10aa0b5435981b5022e0be42e9874901fe1c6c6378051009e086a6b5c3771106249405f823310aa06cc566908b123d2066295802b0032091c40c810f06363d3c71c8d3f881e245a40cc52b0056091c452851904aa20643069392903322e4452823711aa093c12b831906360f947bd8fcd1fce12440ba8ff087cb14ac28c860c80ab0ddc452852b0056146469b8055048e352c12b860d1b0d015669b85451f0e0ddc45280551a96095c12a8e3c80ab0ddc18b831b1892246418c8d711afa35ac40c852b00560c2c1248d3f0542015446a83e507c60c943ab86c50d860e1c91e4f87806e010c69b4e3d862e0c6c624829505262464493882d22fa2152715c53d24f524362cf859d110e0f7c4974909862a0c6418d8f87081a3f22483c5552151240618a831b1c563e84735840f1fcd23f64688c4912f123e618b831506f123de17582ed10f523be117882c91db0c5c18c930a905b20b448648818376032a416c82d11da240425984b9276d20b647689010d4e4ebc44088f7105a02940dd84f30f761b8c477808b019523de47b88ef862a0c641de88ee91ef026c477c59311dd23b647688f389aa401a476c8ef120e23dc47793b311fa070c295851906320c6c71888f3070623b495f832f11f2242430283e30be63f2a483c58b120d38c618b8319205523b647783150632449447648639c6238f2428c8632206214246ac31906362354881891aa7870c5c18d8115022e4f064638c4912e54efe62488baa77b4ef44c586b113254ef635586ad13113f0e1d08fc2a75f089c9d74dd59baa382a9ddc62325b14ee63dd86e3229d4ede88988fca76b082c8a753af84564eba9d9c4d122254ec62418376a75f241c2c6890ca75b188c23f92d8a757134c88943df8b6e0c5c18c80bb07bd4ea60d1819b02f94e9e18b8315193140a61039028a227053c8895005898e12ec4c24de5a00a0c5418c83bb062a0c646f28930a05716b41eb5005a00a06948158961029e257418a831706320f644a1918f077224c2815d005029a237c815809b12624e9c3fa88f6a74f0c5418c82cb190d40ae802808b029a237c0d288370fea23dc8158ad912de25a416691a2a0570c5c18c80a5014e40aa9d2c47508ba4e944b5862312b14e96227845d25b225629d1c235047a4ac44605005a7464014013831500320c641dc809ea74725bc802809b0b2624c291bc4b910154016889895d200a06040bf80f90382070c42e88f712c225bc25c8317063648dc4ac8447089e43129d0c8c118922562815c943205622329cfc22b03ed4e7612e8e988293)))) (q (q (ReplayFast.packedGroup 6 0xe8c2504383930a0e0c4ab404f854616cc1bb802106360c640279103054614ac28c83150c0a23ac2f983a11f25148630c863a809f13bc0108e31009e216c1c18850809f0ddc2778e310a420a8c027859707064a4c45e459792b20c5c18d88c5189217ba290c97d07062532027c3770c3213bc2dd82a30042256418a831706361ab4276928725961ee407e87330ff6013c6b58eb30c7612343948535082210941af86c923d23e02277c2a300420ddc18c831b0b1e239c881897f0a424ef44c4859712ea12ec4ac8315062e0c6418d936f12a20e0c7c284ed217e0c5c18d8c49119618644ac886b022a13bc31d459786ee0a8c2c7865b0a56146430285968cb717cc4cb459786363f52290c31b063200842c788e722060a8c1bb852b0a3214844ba8605132e17cc7ea45218b1e165c29089508b2f163c18d83190042239c881897f0546256429585190706165c4ba865b121218147e6465b87060c5418c847d224a24922cbc31b06323efa290c31706320c6c9b743a387463e4a250c315063624ea151c59312dd00862508593004107ee053911e80430ddc25086a30cae14ac28c860505d2256418b831b00424ecc0fd8931126a17cc26e82a3189224cc30b8feb07c61e947f3874709ee24043e689390777165c2e142a383f624c4250802106ee25649d989351176186425e84dd0d46195c17492df0fee1fe43e487ef121a4b4c477893883f723cc010c4a10042444c0fd896112fa12f440341fb8042444c250837712b214840fd8de512ba12e432d88c102321e9c45382e1105907ee8898377094214ac28c8605054200ac0138527062a0c6418d85f30986205485e865b275e092c0fd8f551e5e0a8c7be81710775148688984a10a56146430282a106ee009c2938931126a23342f98815275e07ec44381e71e5d00862508377062e0c6c2908931126e1d14624886f00411d164ac85ef890e013a010c02b0042009c00c92e110ad1486259837709421a8c32b82e912b2148444c896109b61d12290c4b309a614841bb84a10be6201c2f791151c7117be25985ef09b61a8c32b82e912b21df43e645ef902a4ebc18b8319063620749b785ef18de222240ec8ef102b195c0de9398900f12841bb85f30cae14ac28c860505d20c5c6be897d09ba051c40390eb103a2624718894d102a0f147d948158d46195c1748959102920766be86a312b2225440ad3790f95201e2f986a30cae1e8c40382d30ce1148632d84a106ee256440a852112e635f44be88c70c83047c0aa87a48a4312841bb88150be614ac28c85270a42190488a885e902b25141bb84a10d46195c17489591029196e1bb84a10d46195c1748959062e0c6c62489450cb6205644c89610e8b1d144a1877d0f9a169c44693af0f4f0b3485d477d8f7a13b23a2c95907be23b4718888d106e25a48c2859f20c5196e18b831b189225141bb84a10d46195c29585190c0a0ba418c85f30cb625cc6be897d0f4a0f8c3a38fcb1f6e1f341e28895129a38c44c4465b89420ddc2f983170636312413c86a30cae19044b8814705a63e2433881bd100e4ebc39d911d111d19064a284a106ee0b4c40a86170be61a8c32b8f890ce206ec0de880710724ebc8d388ed1122169c4a444a186ee0c5c18d896f094231244bc8641127e23cc4c7881527562612320c31706361284624897906ee25bc2d98641130a20141f187a70f2a45fc43a464192de16cc18b831b094231244bc84df0cb60ddc6b182e912b24ecc3be898f12ae1ab427687b90f6a1fec3e485a7113e4ebc43a81bd0d5a19022d9c4b322264012250c96f0e8a263c9d9896b127e40143a2898f276626141bb82e912de196c468881d12ae25ac49f83830386358c4ac8315063212843d38795023e25e42d98997257e449449645b385d21aac2d9496b8e8a23cc4c7481d89ba358c4ac831706320c6c1ef8e31113e265c4b586ab0f9a1e6408f936f12f11d163a2865b06ee358c4b782e9062e0c6426d86ad103a261425a89770f6a1f242cb898107ae255a4c0c5a7113e0b2c9d7481d86ee1ab427584db11a2196c6b1896f103a0ba44ac830b22261df4259895709da1ee43da87fb0f9216742d085a51d66013c3d6848d0bee17b41af8af28e8b196c1bb8d6305d225643a293b32226263c25984db0d5a1df44ab84ed0f6a1f043e487530b4e262c44f477d86320c6c258868f062e0f5a3a2c96f06ee26144c0898f0e8a12cc25d9007127d1d164c287450d561abc4cb93af15ca38c444f893f0efa255a3a2c993113e25ac0a384dd0cb6358c17486810e8a44724c9cd6307be4ebc4ab89930e92402c4cdc1b510e9264e26e865b05d21e8c3e484a10b3a24fc57289969303261426e865b06ee358c4b782e90d5a12d44bb87b50f821f244c087531317456c9d7498192d6227a4bbc811036e21d232dc3190636193c32d84b1130925ae2d3859f12ae38c44cb489986ee0c5c18d88989277379c6628df892031aac18b831b121a1f3430b8619277e24ca2d9c59d0b651cf639e8486919b12d425b8930823f0f8c08f48998c2e18649d0486f8c3222ea2f7c59d0b4e22621bbc99b06ee164c49d437786ee134c8898377a00e0ddc4b5898112b214ac28c831b0c0a266c2f7897707c6121c7e745ff862a0c6c7c584251fa917be18b831b18920ddc4c5896b096a25644c9886f1202) (q (ReplayFast.packedGroup 6 0x10d4481899512ca23244c882fb0c3217cc6094435886a468c47844359d4e0fae2c6890a87bf20cc41e8829108620fc413882509c21674173921b0cae46821e3d0f106ed0f160ea81d3057a0afc0d2868f09f50e8e053913c870707540e986850d0e0a2c0d58224804b14a401283990a360e0a1c2c2cd22b10e0e00b937686ef055c11483619c660cf21a0c0bb0b6e13ea0aac15510090cfe30e864082af055c19f88850b1e225a19fc33d02ae08c4719433d83a6372a0abc89d067a055c43f833f1126222c8b28848867f2274572858d112d0cf60ab887f05b222720abc29310f20a7444d815710fa0a5c43b81191139055e0ea81d31d31038e0ab80e2864306dc23484f4863711d4406431984820b1218bc01921da02640a543158c32045437a87330ff604dc958863b01f2416a185c2c1057a15f493040c78b3a031a17ec0190d6e3bc2151c47725b50996283875a83cb154c29c8568823f1a54343864c81c707540e986650589031e359909e80ab01546a883691ec501561b183611ab1009e8768178804306d437b8860803334fc0138019018e00844ac829d052a0a6c4168823109a228435981b320be459c45784831149009e00c802112b2009c2938315062e08b4416822903ee0a5414d80e3109a22843a681b5022a1bd409d805506f2229202ac315062e39c4100805481c7031c35982fb26660b644cd402b8a820c9200cc0190056219c4ac92ad105a031c9d7884b159a08b4410402b8032038c06389590d664ab416a81b52786174c07f8960803300849d88d3f003200ac126810f274e215448b80ff00420c5418d8e570c92254a071c82d053a0082063d3a711f224b447c80c7123e24946c288ee818f00ac47c8019018e229401093ad12322154087891701fe249c1f193b31235031e14d80208157187408f4055862a0c5c78c8d42809f0b7c0df809b214d008602a8021131e013c1904021818e0ddc2f9852b0a3218141c18571018e0084015831500320c5c18d8f931f663f548438f03081e07342aa8e5f021e09a412680e31e99015618b831b0156312402a8959018e0cf4275852b0a3218140278315090e3e8476d826523cd038632986510f8902ae4ac8377018e0cfc26182a30f721fec01080ab068222da055c95906ee031c19f84c305461ee43fd834106360c64881895906ee031c19f84c305461edc3f7833d0d5a231432a867101560b649d740ab8a561464302833d06ee1ab419f80c712b2130c15186550f6a1dec3dc878f0f7a1f0407084e106160c5c18d88f710f6169c05591371b8e1f341c383850c22185c3098615118611344278111036e1bec24c8143084e10a4782853d00820bf202ac95906ee031c19f84c305461f043a987b50e361ee43fd80e1004214ac015824d1c7a4ebc4168055048e0d0443d88b703ca3a621a0c61925bd015612684eb062e0c6c62480c70a5614643028959005600642438054867f0cf4063802106ee256418c831b11d6440c4c284b505461ee43fd87ac867b0ddc35680e109c2031c0108959062a0c5c18c831b0be617e42fb85ed116a23ac6b19103130a12d415187b90f7a1e541d18385067a2344175833f081a125c7bf83c50f990cfe18d804f127e031c29585190c0a0ddc7e885ff09dd0cf618d831911d6440c4c2895906160c5c624823d12f20f8c7d584351e8a0d0408d8b7281c30384063852b0a32181418a831906360cf419f8f931faa101c2078fdf1d86254a19fc0e1018e0ddc4ac85f312ae263c1ef88ed1c62227c4238acd132d0cf6063852b0a321814027802106ee0c6418d88d9127e24dc88185f30986135c7ef40e1809e0c5c18c831b01c24dbc49784d50b2d0386063804f06ee03842f9832191e624fa070c0c70a561464302804f062a0c6c7c98fd5080e3f7c25084d51ff5031e010837706320c6c44c88df12de440c351895d09ba19542d980c712860f7c718888d12d2167c812856301c1031e06380e191f2245a063c0e106320c5c0638fa906c635ba063c0e106ee25bc351831b0632008446f910312ba1954063804f12620c5c1908fab092213547d743218b660c6c18c802111be440c4ae84dd11320ddc4ac83c506c2376a070c37712de1a8c18d83190042237c881895d0caa16cc26e88990a5614643028315062e03841c28f7f078a1f2c39988f9122e0cfc42e8f93062a0c6c7c5896f0042237c40d83770bea17c445a80e327463ce2070c31506323e12063c319062a031c7c280c712b20ddc4b7831b0632008446f910312ba258425c82a30f6a1e8c8758655093a038426e86a3113216cc3e485a50b42206c027830b078e17c42f587c30dfe1d5c3c58321067a0faa1e3c52b0a3218141c140c792c225641bb896f06360c6401088df2206257425c82a309ba1a8c3da8655113216cc3e485a7111a16942d0852b0a32181418b83c5078e17bc7d983770d46013c40d830b0be217ac3e1875706420c9c8fa8037018e08a441b45ef862a0c5c7bf45b385ce0bb44414597809e401c49744a1809e008418c831b094113be4ac84d5131e21d44bb81b711fa434a250c4d322062362151c6ad09d9013e02782a30a56146418c83a30c0a3f1a1d1c31506320c6c7c2840d1f7d0e0e18c8fc6809f013c9d9804f09de38c415183770a56146430283830be60e8c56c8315063605cc9cb43a3862a) (ReplayFast.packedGroup 6 0x1254248821b04120814295421b8376055c05286b109b6167c176914f227e1b7c872842f0e361f2410d827f0ad50e9e1e382bf028625541e690a1004a06ec0ab80a50d62167c1d387230fd2425410d85c10aa614cc1f585750eee1dcc56691410f5e1b241b284f3099a119c2b443eb874a0ea463e43a782ae25540dd80a50dca032c06686b10f7a13cc8c290a1079a01c41d3836707d6114426687ab2046454a1f5c0a50b3e0fac3f0871b212a086c2ba901f209d0fae2cf85c122a6407c1a343c79086050e2c682be804b050c15f80250b1a2632012c2bf106a38cc012858d12790afe0a1822f078d050e41b8119058e050c41d8829222e13bc421414389f6242c4c6895502ae046416386b521f6456c3a886e50eaa00c43a4871b0f02445c93c85a7226e371c89a9097074e01c40a184930e39050e1b3805306220464163915b0ea61ad40dd84db02ae029417681c90d0210b4827876b0ece003c3ba8575028612d415f83eb117d13ee08c82c702ae13ec47f894b0d5243ec8ac87490e36081489a44fb82ae046416386a709f649e48ad911721f61d443a484c5098612e437287810e361d5401889410e3b44dc6e39135212e0d9c2ba87790ee61b6c3b291e308ba413a27dc1bb02ae23c427d88d301c623ec8c886718f6a1eec38d86e3226a08148a744fb8d4e06ec27d933b02ad0f1e41b8157129e261c08c82c7132a1a9c1e3890305ba0b8447288b10cae079c89a871d0fde19c44b243c7930e265408c82c7078d20de0e988371c66372a41bc157041e457241ac6bf21e12096269814f104920ce02c8f5a905b052c0bd48278d064542412c1bf20c9208e8c387c090433aa412c8e90817302e4016481d831e04ea40dc1bb1f11205604c92348ed303fc22b81171f720be204ac09501a915b602491ae8ad71da448345058ada14142b5480d8066484a2abc55722591e4623783e30f2105560aa80aa8cbb0b6c8514019803219720a9c01902a511c600c8470900f0064839414b8032052a310c0190c41201600c9354899f006426747fd803246623fcc01917cd16a600c85a8830700640c147cd8032403a3d6c019202100b600c802c8a5f006429747a795ba26f23d2c6b720a119c62fd84c30ce11e2e10082091b751df66d082051ce51d6e2a892e48e8f22b425c88aa8e8b069c46a4737890e0df2394c1b906010e1635483848e3f0b1c74e46ff836e2e8a37dc1bd20bd1a6e240934c8c83087c3204319a3da04620a8c1510631196e35a931e839f06f40e7465180fa3a4a059c019041e055c059464f85d64a022d8c5b126d919062bc869a8c23075482245ff8d524b9a2fbc36924b917d635492d28be30bac39b45ef8d5a460a2d9c41d20c116963578eb28b2f074c76681ff1e5515560ab895b11ea43044af452b87f63a1a294c2970465149e1278e24857f136c0ab82ed03aa1ad48ad87510e92065c15f87c88943055c10782328233055c0e984a10a56155429385290232235c26388dc8233055c08c85270a521554250820f266e026c1198ae511c6130c46e45558a4e128429481190aaa234c2c6859311ca235c572911711c51556250815703a614ae0f38f10894314a408c81d503a60b6441784a08a5304640ea81d3121614a4165882f11d114a608c890b0a520a3c14d88cf10e226640da86af262e1d3418a846f12d914a60ab852d03aa146c0e988b30a4e23a40f38f0b1d0208dc12b88cf1e2e0a54303452783aa074c41744358c9e195432b92f687d71d2438d875105da02940dc87fd04fe065a1e2c1c309aa0dde35c850086830e946b242bf8c224bd215ec8e90972238208cc22d05260af408c822f0b1a232208cc2bd052e0a742c68119045e22c208cc1d503a608bc4c881191d32239215ec8430526233c117899510e206cc14e899902ae029415e834111d10af635581570b3e0bb40ea81d301c60afc15e89830c9e04fc26e9280868321c414e899902ae079c84a871f0e664ac411b829711650cf60e0914284fb0e041e4415782ae09f4114822b054f20f42c6884284fb09f40ab822b044e0fac481427d84fa055c153833d078a06ec1a0911722b649c422783770b1a25521e2c2cb054d0cf615082f70a4e08ac21a833c802f00a400b810e854f09f40ab82a70a520b1c1e2822b11c914a60ab827d054e149c19ec0a70d6a43e4045833c8a4f0d04115894e854f06ec1a082a7222e456c938844f06ee236c0718947097225521bbc7510f0212cc7538c8523a60f341d7833b06fa243a153c1d30406081c742427d86ee055c1a0894b0456261c113822911fe20ec13e82c705960f14471427d83a64d0c753427b854e09ec13e90528a333b2c283c2011e5113ee1ef84f289df130c41a449d906a126623392b4892f1aa49ab43df898623d21e3d117098625921bbc15704520dda1c1c1b926650dde24b81d5078e1a0c0e981570d0e08940d282c5033a02841c186b90d7e1a841bb822b0682126404584d502fa03e41ef84350942127416588268943242c16988d2893b06e418091d30596236a21ac903059623921efc3df086a240c4ca896510d223244c881b92065126624b83c703a6055c343822506ee13547ff449783aa0f1c34181d302ae1a1c11281a5058a067405083830d721afc350837704560d0426a9085089e0b8c24b826f02f5125e163808b07be))) (q (q (ReplayFast.packedGroup 6 0x16ac99442bd99f60af41f5442d806a47ca1f5cc5904c20aaa15ec11b19de097412f82bc878f008c0fc42a7854e09441278387823633bc15ecc47249a05cc60a42a7846a0e1c3cd838704aa037407c823519ea0a9c62691fb19060af4635840517fa00cc0288371026a203436b86ed02010e1e155838587d6311a155cc3b023633bc9268173183d08fe6638371180d06168a9800b030907262a18257269106a62e580c48343138c2738a4e823b30842a29109254d046e08d8cd7023a117c08d849d039212cc0d481a1085a05ec1cf923324b6495c29290b5047e319c15580df0402325a155c0410a8a4a9c3b086f1020e09841008c74847f333c65f8c5d0cd231da08ec11b093a12cc0d481a1085a05ec8fd811d0816108466d9257197d047625981a9034210b40bd823f023610bc0e4809b011613a4155838518ce04741009283168e496c94d8c90870b138c5e742ab896606a40d0842d02f608fc08d842f058e138c941925b18c213bc1008ad5192249f41e3411b98ce127421784e309ca046c15584c3097a2b8c07f8a628557127408d842f09c60aac57680ff14d90aae08d84b5093a10bc2728ae701fe1394533411b8236128408d849d085e072425981a9034210b40bd809b011608fc16384e309d2124c24a8bcf023a0e1416e8adb175e27a458e825505561d0c372914e870b139c2748b3d16722a8c4e4826104aa06ec05385f124a62bdc14a8b44823b0b1c8ad87510dca2ebc8a789e88237127401f81cb062210bc0e484b303520684216817b013608fc27184e709b2139427484ef13c62b545d48bc5177a0e1c24a84f516820e1408b811d0236480408044f589ce138c5de84e5178a0b7458c905905262bfa277c1c9096606a40d0842d02f6026c045823f058e139427484b90d4e2e9c4f080a70b1a2f1c87c9368894313945e4449d885a311a217c23f04e210ba21ac03f226510be2168c47085e00cc01f8bfc885f33ec22f824d047e10d437787f104ce10bc4074435849a041c133843488bf10b42af8c46886b139c27280d707ee305a217c5c50b92172c85a8ca6885b08fc1f5c17115a10f7e0098023021d0e1617380a7092e06e46184361836a0e1211fc1a9096606840bf817d039202741f58bd7196a022c8cf84e509d208fc26184b508a22ecc1ef81bb014e0d84217842d09e910be35686b517c60a645a843618d2206a42728ae7059e10bc590423f835212cc0d0817f02fa072404e83eb17ae32d48cf8691047e12e44f4836115b60b3c58e842fa4520b021b0c4e9175e029c0dd8360885b1eec371888086c306a452c811720f206840be80f90d2213646458361058219dc58e8147219508fe34881a909ca2f2416d82d905a62b4c59f823f162d0fae65a842f07d612cc0d081a902fa1a4427182db05b20b4c21a8491097a10b456a8b1924664ba221ac69109c606a42728ae3169a2c7c11fc28d047e183c160442f896606840d48ce502f910b627181a9096606840be8caf0cda0b6c66f827315a90fae27184e709ca2f745f083e3179d0f7e4f084c313d90f1e6578ca102e20954620439593ba12e44ec41c98392138c27282ff85fe0e545cd43bba10228f42348b8e872b2e8425e8b9285ff0bfc26184b517390d8608b845e85ff2e6425c8b90857b32a412a8c6c854f0a9c6278c3504ae30e2153cc5319560954639427f8db2203210bc0511905083600891fc839307241d28cd6839313942749075072a0eac1d78c22837b0ccc19880110a260d620a1c4d5232d0506262880a81c71a9c88740cd819a27dc23a8a90819b119c23489fa818b150420f83ab0cd21b2c3f34025819a210c066827f1166033408c802503720b844854025819a046401282df11d10096066827f02ae0294012811903ce038c0a281470282260c170890b0942031436f86e30e361d3c10c867526a5031608c82e11216055c0f3881f014a0b1c0e490c7131a456c3a4874b0e361c6410b8143018a083401a8051078d050e045808f028624f2071c15703ce02940e981bd192a055c176819701c60a3c46741bd82ae079c08c82c70e461d0c10c867b2239038e08a8870819b033415380e30b2620c20a1c38f09a60efa071c0e315ca20ea071c22f1052009417f87510f7a038c3d2883e81c706f424e40cd84fe0464066822f05c2163445840cd86c209fc01284a1085a0eec08c80cd01c60b7c3a340cd896604641638157019a23fc471814303721aa480590e30e9243dc4bd40cd819a0f7c26183eb0aaa0af21f5c4b30a5a00a41c7814f21d210bc25543df923a130c48a40cd82320b8c1ef86a903720464163900b0ea21b943de8157014a43ec06680610b2e0a6c1b888651d6e21b21efc3df11fd0eee250842d06c209fc01283bb09a6438c1f5442fa13642c21ddc15702320b1c21783bb114610d447f88fb05be1a9c4698147223a45243a1442f8d520464163815703a64d0c87d442d95ca0d821e3c6cd0e163afa13fc27f049a10b435e83c6885b09fc1f5d05100490f1e3418318877706cc42943a7a02e1b24375827924190e1608b85d2857f43fc14f427f82ae083c08c821b860608ca0a1c15703ce02941c287490e360eec10c402582ae0afc01283c7028606ec3734143857e050c1e3895521420f341d3848f004a0f1c0dd82bf0d62055c296802903a62b348a084f30926) (ReplayFast.packedGroup 6 0x1e4635787908fd31a8c8194471823211c23e3c1b50fd1148e29187c68057010401545218d5e148204ac0ad012923560238e9490d7128c1d885150736008c28b83fa83c307340f0463f829a18fa3f4c4552631036617580d885471acc15144358aa610d220cc39f0fd1104e20984188c5721ac3158e4e90d73e747d084231c99106620c886a91a704747c648d196ae2ccc2638b40909f102c4278f9a919f03c40d848cd82321ff2465cd5b1c863a9412a8f3291930aec13b48c78f5a1122462c4c3166d230e1d683a11a25213685e884d1f2e1702295c0ef0a55230626284c1168d22fe6bb8f8f06de3f72376c6ed070d02160428396917b024c04c802c85670acc13384e48d131a2417148bb8676371a45bc10b021a00b245ac1bf01360352459d19f013643b2458c6af05f5217e0af84328aaf155c42f48afa1da0efc97d82c48ed306d43b448ab8a6a1e6a453c3691a69054e0a984aa89f7052c27d431782320c5c0be48a5a68a412c0fe92bc9143026c42ed0ed10b921965288a5309722962429d0ed20e242244324629889e0df4429455b8c52156a44fc2f103611cc639882070e62080478a4063806a018a44ec68b0d3a170a44dc20125791c3e2a9870f0dd522264448201040e3b8244cd02d0402081c78848978a3a0d7244ac20104123732449c8931a56080c69748938402081c6a047318e623a32448cdb3040e377a447cdaf111b081c6ee488b8a2a0cda444ce73040639da443c53d083e19a45e048859d9204d470c48839a8a080469a48818b963b3a43ec87d1bb121fe6db82051d1921f61d4900090f734dc1048d1690f32d8488b8b24847b04a4316823d051521de26c845f04ed21d612082e28553079c1544871810649da23ac47515a9189e313828a90df020c0fc486d89b2182a435c62b1cdd21a616f91bc900f024c40348638afa218a332c6652521219e14382469053006c4144865820a0d72431c2b703e90c6e0db831a90bf04141ad462f8a2618ba3adc5330eb521760df817a90b71a34159828a90af4abc1fa48558c4e0e1a429c44f260521465ab8b371676463c5a8484f88421702426c5c1084a42f2376d13b0c5214ba339d3930dda19cc76d4217842e288459e845d1681156e1a8855a842f085c23484571691206e0dd881b0cf244c2425d26b00cd21260db89a287df00641f74847881e1094702484389c620fe07790b0907b36546cf840d1b3118ae20d841d082e3e921acc55706b1189e31586270a5d20ee30c8a0e907315ec1c3483788de4b7a419c6430c8e0e1a418cd371db20dbc758472d8e5a04f41b78c9e9053008c095482384ae374a410c29f103f191432583868f8f1eb481b405580aa1f1c7ac47f99c0e4be46f547f186f211041bf47e9a05e41a2185c07d061607ca3f3c1a5033a05f23f2c16d02c206c23f0c5090acd1f1e7b4836f1aa51eae212826124c91d1e3a38f768f4714dc575479b80a2154c8f5478d80f6027a24fc0e9005910ce06980d1036110c63dc87b50f2a1e8c21884330cf2062c24f47898a8e46fa3bcc53f0a6636da3bbc7ad08991dce0a984ac87fb00741fe476581da04aa285c5430a15111e3d684468e8f0984720474584c23dea3a1cdfb04123b2236fc6df040208246e4473f8af60e72253c4a70e891c8e1038ec88e3b3b2c3378ea28e33006425745118b9230aa0c2c53b0ae20c4424885c90f8e14443ba878903091bb69c9826104aa3d4a373ce591d9209547a346df9d0636aa36bce8b040a36d2090c12101ed1b2e23993308d3f1ff406a4697904649fa348d1ef01e91a260df842c8cef218c4108e128ceb0abc80645f18a8a4a9a2efc0b3044917761b792648bab14d480a45418a82433a015c4250f52362c01545d382b206c2091c4490246043a2e0c5c10ba6399420f8e4a8ba7101c2048e508b8329ac7374597810606c22b5c1c1029a0b740bc455fa52a2d8c2c98b8687330e641cb857b0959041608288328aaf04142ab4555820a4b22295c105254913ee082873e89eb04143f244ef820a387a274c10522ad139e082930689cb041463c407b820a01ea271c1050bb9136608285d489430414939449d820a326a249c1050f19117e08285de88a304145bb442f820a4582216c10522d90fae08287f881df041407740e7820a039a1c3c1050d3d06c608281b0870b1a8c96842ab820a17747624217944e114451141a1820a20cc1ac411b8d7211fc9b2410598ce303401a81a1023633d408290b724920d7c3189132834333ac60681a1053618c410b811b0d121a5c67a864d020a47ec15e8c6b070e04d420282aa857b00d489942ab8236280a153ca3308a211a4518423f96d62da422e8a2e842f0dc467a411b8556046c6778175188e085c67d826118cd085e63382ab189a33d410b82bd047e0dac1b78c0e842f33d429c82ab023633bc0ba8c4d054e09342a3860d0bb632a410b8c02857b320c67a8385057a0aac626853907d608245fb8c2f026a4104841842c87d708246114385823633bc0bb82aa857b0e14155c11b19de0aac6028bfd04b62fe40b9924d17ed0aae15582bd023633bc1f5842f249a311c92f8173185d10be15e84e309ce096c8fb8cb687d70af427184e723ee31b2155ccf505560e1c07c8533042d0aae67a8539042e03e410382aa842f33d41b88217020a138c2738c47101a)) (q (ReplayFast.packedGroup 6 0x23144684849837621224edce5b1e923e3c0158fde81ef009407b802c93b32f3c25f8bc48afb01142be49c9873212aa22ecae108ba2bb24a5c37507b10b26164894a937339647ec899d1d910e561ca89eb1392276a1cac9b90729272625f89ee9373131425b89ec92ab255456a8aed098e2afa4aac9551572130c56249558982131456d495392aa254a4dbc0df08162fb24cec53917d9253e36c800900cd0b2616884690591238e4a788e315da12f45714965896e13145e444bb898212ec2638be081ef052c07b48df893a08320c2c3a50309104e22784128af3020c46f42b38d060aca111c5790445127e0ea849e910f0094118896484f70ba413d4317837e0c5a0c2c40903090ace34782b28b370eac44345998b32166c3e1494f929e2b524afc909078d234e4af88d28e331c6428b90b291fb389c47e933f1a410f761a783dc8113068c0d580889337366c70584111c05266648d8232932f24241c342cf85aa0b3c16d8b0e878f0f1c1c348f591ea246a376c6ed0465088e1119138929b0884119486590ca253456a4935808a47fc0874475926a11d4501499588223dba123c685048d25464a88d7e8e8b03b412143e58e8a0f9462a8e1c888b4a8c222499389064e3a4c8ce291c3239744c8932e930b39047b88d55026a26124c8ce591cbe18dc72e4847908e092a4c2c7471d4635547bb89851dd51d1672187451d4926264c484230812395a4c7cf711eea18dc7bb498d9c323b1c2088ece931726247e884111cb5262672f8fd508163f7a4c3ce671fe210447f14719a3f2053c38c49858a8646724c1d0431b0d048e3128122894f3f5c7ed84091f9d10ee21e843b094d0f7605a83dc930338fc1308f648f232af455d89ff0f222a824b0c9611379234e4698ec8860b0c14360497f9c9239741b78d2292fb02044bdc0570179213614f884d12ed2406480825b049e38da23ac475137913ee08684fa92f31ab431d4719a16647e428f871884a710e41fc425184a2094c72f4977857e121a313ca9b0c4e0a7a4bac1a5033a05e24b9c3df021e1f34074828a92e34c144b8836b06e2357a4b8cf9106da35e2164d38905920b5c50d466d84a2386205cc66d050102d605a80b892df3f847c9836f1af525b63a3924502d11bb683e822482d31bb4989415d82d205740d8408981121eb24b5c637265d25a65018aa30d2e2b524b0c45508de28124afcfd71fb6107c7c645e3a24e183c2f1916a92bb1f34145495b89364ce24acc48308fe0d5a4abd2f1086d25567f68f9908123e9a4a9cff51f4610347f449519b0235842048d66929f2b6c25c8ad2929b2b4c25b8ab892972c1c5a382c91639238e25a84c315cd21964718abd096a2afa168c86505a20b5c1648b2292932a8c4058ad4928f40e4527486590ca2a920aaca0d142e28940aa8a22928b3f447ef840d1f1d231626088c49287053c255494188123e2a348c2690d221702471c4c109762b8a43bcd3b04a634b23c9c2ed0f250a9e1fa929d054d211e94e88768ddb238c98a46998d321bb4129939c8ddb3d4c1278eda8d333dec79982571d49091e34686950d321bb2078c0f1048d1a4634891c68e8f1d1c47f8ecf04be38622bdc57b20dd15f60b2878c89d30b3493c43c78afa0aec1e384e8907b20f44238de91be1138e028855309c514be1c98f6d0a5d24fe2c986028b2f02042cb493d840238ba49dcc890e0d1fe63fc893b1a320dac687493b86da0dc46f749399e3e0804738493785b24592333c2bb0ccd1e8e9ba84d684cb0c8c13287a29233246451582d3142d138e8578566854f138c1fa423f854e08fa49ac9bd08ce11bc50346678afa199a499c2750c110156103805483ff07fc735493186a6016a497ce87040a36c2496cd751d92413477e44a7894e06c2493cda7185a1ba2492c48f241d246e2db891a923f3b241008f269207240c10382011e25247669b83691d75246e05d822492330b641658a1a922f36e41028e8e922b1634539490fa52e2cd2486c0ed0495114e2298a52921701f4484c21f25fd240e74482031d49116622c8473140909260768248899f133c1eb48f3a6660c045a98be490cb2a641668aec8c5723cc4324413882618aa479c45d11e512961e183bd094a1cfa45ccf4b04aa3b32168cb0905a22d5a448c8b91121240679882551c8123fe12e93208e8f1d1c75148fda6963aba286c5390aa6143247dcf791d6123e620b84151cbd22e610588b8911f223c104820b1d4522061d48ec08e3f220474b42b7856e0b8a158c287056206c233bc71f0ced23de2db930e91eb0cb41ed434d869a0e4429748f3978612e45dd48d78346235a478c16f02c606c2477c6b911aa1402467c1710231193634c868b0c9921660b5815f0361213e28990cc909b216424344e584924a7427240ed81da233a2e0c84d0b82108c42748ed8d721822475c45d1511115e22b92a891d326e44ce845d136d227e5748a0908ba2b7a41ccab126622a7a295d14d0a4a391a253c4a70a55091698685db01e303c4076889f048915de2bb883891cf2b548628aa291cb15dc2bd881e87ef128c1fb48e384a6097474b48e18afa15e4419485585e6215246fc2b91996092a464c57d1d2623240fc445788ae4d04534445788ae2f6246ec68d0d06193246dc68f07b9236646c825b049e38ea46ccf3504aa391246bc19b02f1) (ReplayFast.packedGroup 6 0x6348438677024a04640498099013608c405f8189143612cc15588a514a20dfc1bc844f08a20d3a155c23117b6229452840f18e8a03c40a6865f14360b0a0c6c18d03ab0c2c0a691bc831b19dc0df8125031a0464068809b012602640ea81a302c2052c0a7805b10ca0ccc1ba834120520b420eac82f0cee06fc092818d023208c404d8093013210cc0c487ad03aa041415583750572240a168c2311ee20ae6976889e855713fc19a41d5896608c446a837d089e0b4411892ed251506365ed88ee824b046406882310136024c04c81bf053e1f3421987e5085a052c0a791bd024a0754155900d049217042928a9714ce0632155c1bf0cee43fc14586850d2a439c15588650f4e170447341d583aa48ec12441d58cee43fc145868521ce1e9c2a6890282570344114822d0126026404d81bf009a08c4344817708960a542dc841303aa415407687ad0b8204ac1bc8c990571104e22585b902ee034434480930132026c11885b103a6218c966926115861eb4410851d271e25c41bf84130cc116e60688099013606fc2dc85b1247603c22dcd22f24c116c617182c7013646dc332868321324a342bcc8651545112e0688689058e024c04c829f0f9a04a414383190d06426443e435393023a7a1a7c8fd11cd03be6aa83711ee901360778267009a026c013434186a629aa026c0ef04ce075414b829b051e08c4026822908961b040df802701a203b445e834106fa04141a7814d108d0d062bc8340804f06fc0134579837e0754068903501da145c45e824b085a049c02c8ded121d112e14780ef04ce01340e2937b23161a149bf80f508960df401381d501a2026404987e501da231c095444b86820ccc88590ed1029112644b908d08910e6e225834192e22af2026c0ef04ce0a5c14d828f045201340df8027037e0754068809901da22f4246848706a629b2026c267038a009c133937f038a08c40ea824d017e034404c809301da22f402685b1020a15e40b0814d0496149428b839b0ec6421c348818d1d5622949328e2d068116c60ea81c501da22f4026809926fe08c412680bf261216c453693a909ee12241af83790ec618bc29885b9078e281c4498e2d13d9281e05f8a0689df082456840ef81de08a404d932d037e45cc2778dca8bef10ac2fb4ad19b5e345499f8dc09317218c3208386931326244c54abd8462157a513cfad125926e655e83a91b5e34548268dc0889706f42258a37121f08c47d6855e81df03bc114890e8c5f40f43178338921f09dc0df817722e6372c99684ee900f4bec6e540ef921e08a414d828f144e217413b80ef100e0dfc24387f110bd04ae02c812a900f03bc06980d104ee09341ba80470ec6146c0af81050126201c45e8451149e035c25389b881df0d7c9bd847d06ea03ba0c6cb9916622e54542818d162921a631c929881df034c068823104ee21644ed886900b204ac07785c10c72491c5074a27944e217255fcdfd04123b2a513c277121e442c118829b144e3834558c9710abd289e9bd815f0866285e2208488921f08a414b8ab106f2217413b824d01a2034c434837d089e08c405f8a27107e2e7c50793310cd2243c2c78b5a907f02fc513804706fa0d7c873847d0d0e1d8c9b685150a2e41bc41f8abd074a283c50b9246957b3be4760904d1add2ac6558885c95770da46f94ab1a21608c4552cc990abd2a8e1188aa1a5da29ca46bc8d709de235c2164083850e020a54cd0ff0252020e04181b0923b247436f887f1532342254fce17027a327c71a8a998aa2014c03285332651104e20982b88bef1b7c43f85f71a1129ce553911715d129b6049880714d71eb49844897815e02c444b92c085a30b4499892ed154d299e0c49003190d22ae01988aa94c7121c988848c8ccf10f441f445f88be199c1c343fd87fa0d720f1c55303c5294e937856894a32acc2c78aac919b05d4466815c947b0abc3a2487da51a21f2519c86f044928c689c938509dd0db61b6836b1a7128be87f919306b9278648e8b6f2669230e6928eac86af230c4f0435586ae0d54008920a8eb73b3475c8ec70eb63a5a513cfdd1aee3ebc91c8eca94374984185852501e1285e507851908123b1c1008f24941f3cb41008ece940f3a8c7ba8d5524723d9a456c54726d522a61058d2e85732d7c2c78b6c8107020c15c8ea1049121de43b824f04ba353a451d0ad000121f645188ad115249e243ccd5710fa21e2502cd3106e23ad24f5c225123647924c1c9831bde0eac7044983875e0eb47d1466186aa4a3464c8838894b0ef425292fb05850d9e1b38660923b21fc68483690dbd22a64de88a908b622b22fec5350bf91b5e299853b1dbd0d9e4f58a0706ce2812330c9830cc21b5c76c4661923a095c6a583691e7d12a68cd90a503f219842544a07a56e3632502cebd1f7a095c7a049eb86ca0dc448e8d4704ae35b236bc2571ea107fe6ea81ff0dad22561058db690ff225443f491d923a0dc41b28d3292033b341008f2a8bfb18dc2fe48499af634d41308d228cdb240474b866d1d45073e0e788489397073c4f581b3139527fe97d8da293f708046e745598ab20d724f6c2031d0927ae0e78849144d20ee30b883a8f2706cc3c94341868235724f0cd5d0752343a468c16d0f1923167818e7904c238a2460c8d11182231459849dd9b5e38041308d96918b))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac3154555802e25ca2a6c24d12d9152e2a3886c87bb00441ee43ef8a3e0fba2a0d0ad1019147635586a5171113fe76688a71d7113be4cd84ef1cbe102c70244ef8812108c6cc44e59a521394711840b1da9139620484231c350ff621c83fc896f035c06f90b11fa5129601a803f1a450c662088318893b127435686af165112765c086b5165911462d989868897014c8eb83468893345455d8dfe87530ea47e243ef8c4a0fba216c91b22ea27aa1d3c757074e1d6220ccc6302e2081c65842d3a0421baa083c041020e362c193417998f621bc0bc42cf859e2a7416982d915290b160a692e905890f5e5c68bb3096e2ed2111c3d704460f62162c2450589104e5498bcf17a62b344f443ff9902318c678933d18110f2e10482071b7d0e6e12b896a872f17241ff434f8a8e49621a0c4250a810cd62a98539006a01442b487d504661b6482443198066098414042d182e61fd2161c0b521b50ae621f8556855731ec438817a854f199c0d841ff853612220d2c6492295021683a808502f506467768e7704ae3b920c5c1a5029a28ca097d05523364512071c0610d4e038c868818f0316064409741c586760df20dec11708c245520cec1b508c64c8a0c6c1b300c211dc3579351232906263a886e50f020f2c065415196fe431459541219d26265a06ac6230eed02c67c283a51f1d02be1d58fc2815b0e1c1448554809b09649114027938627444fa91a51361001600280af024a08a402682950536009c87688b5015a04ac2f1860f0a4a4322057c02702ea0014092804d053608b41718229223222d48b483c3077e02b42b68049093e466c39f88ae800b06fc11480af000a013414a829b045a0494876817f096603541bf9395016103560df80d5015a43b432586451b46257c9c340af800a08c4057837f156102be0138171037e08a4996804d0c9619144c58dca800b06fc02682950536009c0248125265a43b406a82290c22048402682950536009c02481bf024a035430880ad21da08a411682e3000a2374162922f03ed0016026829b004e15b40df812501aa02b49b890ed02ea27241cc82c7052a01243088229265a02bc1168631017e192c322939b131615e443f8d0903fe0dd448e86df000a00d401885511b7224bc0c28dac824b009c026829b037e03440739266816302c483f820b0ff102c64ff8878815f2f6c0c3404d845a02c40268027046208a4057829f07be478488c932d21da05440c4817509a61b0409280e9093e139402484a4824b0a7c87f8977145e293c34c812483130a7c0a883c3077e012497d922921fe25dc527933482a3135487883c30d0a1a0c024831912e502be01380b1015d04ae9c38da28163026c026c04d0162223a090ca311b4502c602690ed265a1274058802702ea4cb41168229053e06fc06a80ad024220242f091c28243012424f828b0d1a477c91281f681e3167c3f140b1809a009c057c26f265a43b40df817f02160434466404d816202bc08c8027008a0564049822d009a10ca067c66b050102c601380af023201140ac80b101a2034c21980e7012622f43d68105090e293c1be890e8163009c0ac8269049a02bc08c8045038a08a406884330616039c9c88093117a05cc3d68105091220fc1bc40af82e2009a026c7cd053d012e72e8fe104c23b32013c0f1004e03c4114822d009a012c14a80af0162201c1de40b185c604ac057885d09aa012c259932d0d1206746c780bf01620d7c06783751b1e25248e1892d083a2642067c63106fa191432580ce81631a240ce82c7046229cc6e5858d10c619047a1881f0e8502be025885d265a1a2405880af058e04840a882e3025704ac946415189662a8c118939517b625645524121809618c442e932d0d1202c40578d8f024205440c49383037a0dd446e928d20aa1124489418985c6363c05f8a9f055e24720a8c631017e4e545ed895906660cc454f801521f9048625982c7154618c49968689016202bc0ce80bf272a1ae43228959019f262c48e404b90ba4cb434480b1015e067417190ed04620a7c42d8319019e209426a830502421a7c025832b02a212341ac928d22460abc4f041218482048487f82a682a30a7c9968125145e0d64120832b0d3d049623a80bf109a289a067c2e3265a0a7c42d83190d1202c4057819d019e012c34f824102a228bc20c837919324a3455640cf85c64cb414f8689016202bc09280cf145e04ae1578dca819f0a7c06782e31b1e02fc095837d12ee121c15785f6825718a413c8d8f017e12347d68188819f0b8c996827910ba1a24058819d1b1e02fc268928d055e03d409581bd06be0dd481c88530a9623144248051019d04ae13c8d8f017e3124095835f03132314424805100ca1b4c80b89070dd63ec2095c489146e4cd2092c23110ba12cc1638aa104620a7c42e932d0d1202c405684d1072e049414480f5031206f41ba903902561b1c4b0863883134cb434480b1015a0e5c05f8c49025606241af89b8831312241cd4125a65a1a2405880ad04620b8c42d82a1015e02fc8ef828b21fe28bc0fb8685054e15bc28a833106be0492095c9bd0bc21e4455c4125999a14cc277875a81e3026c0df804d046202fc116822901a204ac092829501e219dc0c69087031205340a791bd114a29441bf8bdb0902113c43284e7069d06260df80d101e2) (q (ReplayFast.packedGroup 6 0x20a158c00d0561124e0068a9888c3003451e445f801a199a229c00d08bd0f1e00683c68877003421d415d801a0572219c00d0fc910be006878c883300342a54249801a0922076c00d01d90ffe00688f087fb003447243c3801a23821dcc00d10b10e5e0068576870f003442f4359801a208219ac00d06b10bd6006883285e7003440f42f1801a237a177c00d0865068600681a0820b003408242e5801a13d2169c00d09cd01ee006807a855b003426c42a9801a1282153c00d092509ee006842e81cf00340734223801a0e1a0d8c00d0361085611f821508da11845de421588a6296a109c00d108508461b88d1c83ff254c4b7895106de25044a241f5801a0a9a0f5c00d02b222dc0b2810483d30df492c41dd86ea0ee20cfc421033d076e0da9146831306e42ce80a703120e0a0d7c00d23c202f427a41ada2c64bec11141a787664d8a0cfc41f1cbd00160068004832b065410582091d5106566dc82071bc50516476850081fb012402283c281b3172420880df199102a60d986f722a902462a982d280cf1c243ef8396801b318c0ee800d0a8e06b43358336801b33dc6788c09033e318c3448035034e019c1b4800d012202a412b8c4323e2328a054cc810aa6076438187090e0a1f7c3648565015207746218cd119c215b421c81fe815332040e683130b9217942c087c2812332042a9868926c21c14364856520e20ffa006c00d0c6a019c2b1863106d2318c64080510d12197c0d681dd0d3a06bc17982f505de227404882ad053e27e4534824d00c61ca43a887811b8e292419986610e2902462b182ef1451003631a819f00ce158c3188c63034e113c01a8c810d12197c0d681dd05e60bbc030829f049a076438190170dd61ba408a800d009a02440f3888b05e20bd40fa409185e20bbc5858231138901364d08860801b320401a81d90e06405c37486eb0e4e1c3431a80510aa604cc06c85cb01ba01340548311001a0244108821304f502460ec870b0dba30940d681dd06660e7c04840a9990207343e186c303b6168c0f58659028a02a45f7864e81b304cc640803503b21c0c80b86eb0dd21c243ef86330c6a01442a982ef25621cd439787330e421d24180833503d203f42f682a90cfe085406c8bec81fb32040e682e50f86168c10c819501521f2c361865301fa180a0f4cc81039a084c15481e90f850cd6482823110550aa617285c70b921f2c5fa91c917e1019e63181a7089e00d464080510d12019c34881d884f732045f9827a80cf0bcc177824d04c2095c12e91bb05de32040288553006a06b417882f505a615a419a87d50b761b643cd928f00ce06cc08a81370de61bd4397873b0e9a0a0c17c867905522c120d3cc810aa60bcc1778ce70c9a0dc431b82bd049a0a7a0cfc3fd181206b40ee84190cbe1a4c345819f034e235434f84af0d4a312c3348b7d16e2140425a8b828d4b32040288c630d1209849b086919c5a1c1405f86c924960ffe2dd91b287fb318c344865f07fa339c1b88c0887fb06b40ee84191902154c0e688d50d3e0ffc6258c1119ba4d841b483110ae21c0c1fe87c30b9233f21ffc2f105ea1a448de83fe8d231a7c1b486908d3f06b40ee83b306651a4633484191902154c1fe869119b20c6461f4691990207340c28ce087fb1a4c0d381dd035a2354257869d035e0cdc66887150a26145c1fe46898a72340a32fc89d0cbd19ae0ee804700260bc417a8209040207cc60c466183ba1a2c0cf83b10a0107fe0d681fe8cbf077402390712365190613085e287ff080460041ad86be06b412691b5017e0ffa0d6c1ad05e206bc17791b50d120b3c65843a987620ea231cc61912f107760ee8bfb041218e21a0c53715dd077631c8c5b1902014465d803703ba0bcc1778cf106de197c05f864100ca18c436d8761053e093413782711c5a30cc1a08c708cbf32ec62d81dd19e2197c17a821a8cbf32041b780370b7616cc047879a8c83014401b85370aa60dbc52941dd83ba082c1048c5683bb318c0ee8419040e30720fac1f5192518e6613841903b918be2ec91b0805300a400e810b105918ae240837c8c530f4c1df4247848e231a313c0510c5218dc313462986e22032313d0ad0ba90fde21c83f68c4b116c5e64107884a03741d681068c47128c19646119e960dbc6a443f787ee008c5ea45b386de3ed2228c4510b66108c2058fe682c3058421988d08bef0cb49ba90a48ba7014401b836f0f36163c92a45b992ea235a295c93d1c3112962528e19006634d225bc8a91a0d0ea643587630026005429543498a7e1e143f585d286731c0c38486c50fbe0d24284880e80ef0ea47e283a11f2216e47668fc5239a3f842fb8fd911aa40f419c835f06ea145403b81731cb901de6bc8fb100a600d40e583110a161c0c36286111e5601dc36184b70856413c78046118a161c243ef8cf102ee3dd48138fd3219215f22fbc5b9239a3f84766853f073e442c1af81731cba012c20e8d79026a178e01f850b2372253c38545d38b264d1a2dccfc5074a3f722bec16d0cce1f920c9c2610a76172420881930f0a1fac49f43a9875237fa296c53726350f7620c857c803f007c1ee44c1898225921f7c52d07dd0fae20c83ea8b63272c0e7c4eb039d0ace34982b28b3f059420c85d2854b2ffc313427b854a09ea132c53304c915e682e88f28aaf) (ReplayFast.packedGroup 6 0x13ea217c14f01a2034c04981f52122236c4e4438794f23dca1adc867251900be1c3816b085d00461ba910b005e0cc4289833300220d6c21c84db1bf1021e04384a90659136e1048ec68997155414f41a7808e069a174c2eb05ce0ba457a427f9076284c30e8a5e801346e4385800904fd0e4e0e0839289930abc63d807d0a4a07cc0b5824888f717ec72f403d807a00dc0218d0688f33f3c7ed84111cb105560aa8a208837130c51d440f8afa082c73b44078a6a190201fc637007e098428591330e1214243ef91ce88030adc17a4019895a3eec00c43f7956a163455943f593aa055c59743f186f6151c2f2436d86da28121f5cd07040e34321f4c53f0a1619a449d43e784ce19d21dacf771ede3a8c058c03f0a161c2c3778261207502be05780b0874f176c136860a817b088405e894c83e708740f943a3889e251a1c4c1f91b4502f62d680bc869308c401285a880a7014c3c9434380a644fa193c0530df9065e02981968587014c34041fd80a61f220c9c553074d035e895877280af230493c8bcf17262ea44f18b19011e0e8a029c19319a6015c06b8cbd0692014c02381a386ea446a02bcc0b00ae33a46328cf306de07f462281a319c610e41fc8ca504aa479c932839f084233b41fb834319a907f66058cf306de319402b8ce90692014c31783b502e6338c2038cec8347103c9ae880281af33a402bccf300ae035c09a8c0a81af015c06b841b0082137c26d836b24420c9a06bccbd00ae0d2402984df09b647342a3804719da105c161835f181604d423d879d0ec63fdc811839f0712335202bcc4500ae05941a4405780ae0d2402980d7012e435465e40d781ae0d24022817102b205cc08c81eb235e32f41a480530a8e22b47fb814509562ec206bc19319a5015e06b8c450692015c0b281a280af0d2402985d921660f9c01280eb008a064c03c802d00ae334a0d1c34903fa068c2cf41fd8692014c2ec90b3032606c4093844307d6317c0b88c8f03fa32b21f3c0eb008a233c0ac8165117a1ff409381b0868738ac3b8859681af31146798c0b06d614dc01b8343064a1d5c3c283b50692014c26e84df18d20fa413980d724cd0ed629b8037064a1d64364875d0f5e1d5c3c2834909ba137c26d8ce307ce14240b881730ace163c265820719710d0e2008ce28327302c6798193197a0d0c36287cf0eae46b42c7852c8327064c161c0530a8e49641a4419386be0d2402380530a8e302c0c9901b1fee1d9c1cf82c319a90d263198c28867313440a781c302f50c9e1b5853706490b0e3ba83888327138426f91dc80a718cc67c8c2900a6064c1618cbd084a16e2161ccf90c6630a40298193008e0edc1998c6519e60b0c3298c448587138420e8ce906ea302c669854f26c1064e0298633185233e41938cbd0586338c1db84dd0c9a31940c985b88587014c3198c29064e32f41db804709c2137426f84db07521d8c199851b06722ea45e28bbd07e20b0a19cc327197a014c3198c29076e011c679833319f2138426f8339174a11f408d8bad19d10ce681e83b7008e0ccc8ec83f4864f014c67c853b0c6630a426e8c6500860ce46718349064e1d5c811859719aa0ed430143498672338c1cf83a119aa188c1008c948673010c26e935f211e064c1a48c4504ba193a029ccf919da197c0298cbd075613243d7875d0b45014e676865f19f219a43198c2909c2137c0238653188a19841998c6504c233cc23c8ce906ea302c669936100a60ce2330c39f07664d6c66a4479981618dc26f84db06e211e43d0879f0fa61fb440b46538c66194c614465f99f218cc6148423188a194e63282070c9f05c4659464d89c2137c26d802f17162e4c8ec8b8e8c670824632460389462e422dcc1731889168e2f88c6486c700f429e8c8c8687138426f805306c60d0a2cbc3a107110fd626883f482c305847774495a5da2b042c98af0882b19a420a81c88727053416e817c865f0e0c97583cc82af06e488240cd841e16d2034c06914fe0a7406640698b6a26cc4fb81b3019a16e417c874d0dea01a40ab8a81037a2a2423f832f150a070c2818596865f03340a1c47f0285055e03480cd03860f141978a93150a162c547406980d229d414d80cc80d301a454641318b5a1a6a034c9f70b6a26cc0d985b905f21d443de865b11d616d44d989f7036616e417c87510f7a1b2c540865b101609343c086e50e92033403487a50b4501a6066848109661ad426d82e70b6a26cc4fb81b3150e029c8a7901d223e022c0988a850d9e0e4c0ab806915160cec24a8f568727066c0d5900901fa0b920abc393019a16d44d9815709023db403490471dea0cec54383c107023d5a2f2c1e906f5033630185e51526180c0668a8d0d7643c42c98a848c07180c2da82328c072a3c4fb8633151a180c54846338d7e163c8788a848c070a5c1498a75250e29f22f2c22f14fd171e01683f10ee516d611485b48b730b6454945b58462168e547858d1525165e2c78a8e819b0334998457d87963682056c2af015913d685283be88a313d42288e631cbd15de7108565841236722a5c5b5044913ee63d925089eb11444c38e5f081239820b0c3ad1b810036006816089cf00342be44d9801a243225ac00d09f512be00685968573003415c4121801a0482250c00d0b7104960068124815b00340564083801a))) (q (q (ReplayFast.packedGroup 6 0x59402282e5035647849c8811902e6111c06b860901a2089c0d7834b08d602f634c88e31fad024e022926d02e2056411580d480f30df42358902803b05cc0b28045017a00741188ad9090e192c3d285af0212025c14d81ae803b02f40498487003a0f7c0228125013e43c434286bf099500760498125017a121c0b981650fea1404343801d00f201f4928401d808a49b40b8816502e602f404984870a023fe434386850d421fd413981250912113c08c8159011603e445b801d12ba051400683b3024e08cc40281b10222051c48c815514e226c45268ea71455055613f815505f61d343fd81dd25be3cf20eeca4b14de3a9c4d741559442289425e8154828f0ba4026814705220bbc2f981dd1eee19bc76e42ef969e2d2c57c833f16190a462c68b42828f2d444e88b3b161e051c0d980a7068507761038f76828b024c05e8171023207ac1bc8488824b02f4243817302ca04941398004824b05140024093824a034409281710232024c0b98159233e003432580bd02ca011421781eb0a0216fa092c0bd024a042404b864b008a05c40b9816521e212141fe81dd05360b94292851502320e440d7821d11310496022817102ca0a6c09288988213011449a809f07ba0a4441440bd82e2046402280bd0f5a03ae03e8898817b056402280bd02ca06c407580b302e249b406ac30b113102f60ac82ef02ca06c40b88119017a1134342869501aa201414b810881ab056417782f1008a059403d8171023202f406a848d24da25dc11381af06f2069c9b740bd82b20bbc1ee816500f60bc40b8811902e610fc0f580bd06120d6c246837503ba0d2c1a88397073a14bc908854886b70a7405ec04502b20bbc936817102ca04141da882f00f604640f5810f03620bc42278977017a1204324835b26ce08ca1adc91b07e60684289854d26d6229441c42f182e6011423f926d05e21fd415f42f188fa05cc1788093012e2b640b987f506b50bc60b8811902b2059402287ad116e06c417782f1016e2b94294435b895205cc0b2804507ba493c0d5848d06b61402254c29b1269116e90282768897116c8bd90bf0c49049e38c8942818b166c28780c48053049c4984015802a00a215cc0370b6507ce34682b88047004c0114081810207ca00fc1b5262d007600e801e87df145c1f742c9849a0b22155c30f089505e61558178888b1a54222443b85ee15e215cc6850571084e21d821286db0db4418441b8e2a1a3c87742a98d4e4caa054c0611982063c054411b948e046c2c68a42823708bc08d8a41143a41743a887bd143a046c52086b5046226940dc84f30836291a08dca1d0236291411889a50372431c56c8a3b147e291c25982d90be60f6208dc993145a209c08d89710552326208dc6bb0b86209c9b9811f023635cc154c6b708fe4bcc15443eb87d6082425b4023804601f42ef41a58a8e0692241c33b079a2932238c1c309aa429a22fc1b9036628a201dc03100750f561ea82ad0c1900ee01d8d34807b00f461e8d31006236a2217c1bf05c9101e2a385db0691006e009801b07be11c2191c36f006e14f438990170ebe1f3c191858f24950fee36987570df2023c19143d98d52448448843d7838613540be43b5823201f40ac8165093e00b4185821d01cd0e461c884ce872b19a42118ada80cf019c28543879bc2081c44a432784da489a18bc135083a0dc4203430586e2189a10cc3270e420862158c30323bd0a9e0ad81670361092e14b8ad6849329bc5c2806113e107d68d5850a829303a4134915e8217209c2d692f3054d03ce04987cd077103b61588248819f2b5c5538a090f8e2b7a066c64b0609015e07992d4801b011c80d801100ae12a488580ed001a033c0cd81ab2752435c06680e70a2a145c1fd90670356493c9d4926d0336046414b829b051e042c10684b4821706ac1ec808b089e11f483d838703ea0522067c4a900ae011c80d801101da00348e280cd0a2a145c14b829b051e419c927844f019e0fec08583dd04ed05267b78f771eea3dac77b8184821749b41258d7122d6070c39e40cf8116042c0a487e704ee070c1ec80f51312129406783b5070e07d61ca866f10a20f5c99880a717d23d7c0ab4057808e406c0028047005e06ac181817702d605c480d8011034e0f648e280cd0a62145428b82df08be015c56c85010d0e13ea02bc24d06060b1c227898900ae3b2c72d92c51fa1033602380cd02ca499c17280e501a20f72092d0c905c9033607691c50a2e003402380cd024a0fec011801d062e027a092c0ed238a1454833910b001a03343f3894b0e8e262455c8ad3158e04948c640cd81da471428a8517001a011c0af816b005e06ac0fa80cc86b71a1c92840cd805e2624066800523fe0d6c28c812595a62ae425f8ada819b493c0669260801b011c0068047221603b480d903d024a135c273924f02ee05cc3a3847d090610bc2958a0f0bc212c42c98ada896326341038994885f10cc0b9817704ee0a1c1068764819f1d1c72f8e191c82033c72b40ed808e406c092842f008e03b4006c1ab001905b618486c081db069c217817702e6011c80d903d02da493c8f7843301da139c26d84b081db09dc07682870495136e2a68827092912a6023901b000910be0a780470022471428a85170a3610bc0d3809f041a43740a990ef00f21a3c41381f50382) (ReplayFast.packedGroup 6 0x6fc2ea91db0fa615c43ef8ec1240617f47658587076201aa0dfc1bd00320dc469a41bd8032005c0b88dcb010203a401a8371073608246e940e981fa3452040c0e9055e059c04080830485005e00b8171238500660b88ccc802f435413a856d0a8e0124227815b02ea4a0c8af801707be05c48428019048e09ec527860d0bae0bd41df83d31ec106b60d681bd1d9205c41048dfa837b011492191c2835b0434137856d009205240e88175021e011413d81bd1d2e3b3473c8daf1d8e3b2c2a983af081219a40c28ec1037e123c6e581ad246106fe3c39214835b0f440d641bd808a15b40de82091bf106f655f85e9081219a410481e9050200d468a41ab88ba282a0bfd367080e36920a0c6bd1212170a086cead02fe043478d8ead028209340d58f5d09923ce412a81711c9106ae756825b008a39220a0c1ab02ee043478d8ead1f22357c6d381ab0e121f7c7c781711c9205047c9880f0b963ce413384c88283043478d8ead1f22357c6d38703202e05041e192048283043478d814124c106de458874d0ff614820d5cead040e3d720bfc2091bcd050610781aa821b0804756410784b2041a07ec2091a6903ae8e3938b0485038e1178e5c81c314e415e85090c01035607f847a816b087c1e3409f91324984447409b9a6a082410092a11a290256023809e80d30f7c090401594aa02d456b829b002a02545a1806916da026c4f240b5802a02545a1806916da27945e986a922e21d343a886f50f7a06f48098bbf179603ac04dc18d17a1025604d8a5517a601a45b6801501c62792034ca5500d22f2c05a86b9012a2d0c5e8801500d22f2c5e989e503660d7c4b18967092e1d343a986f50f2a1fec43490d908fa2efc070805d21e502d60348bcb21e221a204ac09b00d302d404a8bab002a27941138069053a2f44338927e816b00544f280951756029c2758b430d6a02d403586971016055c9988bd10966022c2278457231206dc1bd833b04fa0f0205ac14117a5025643480b5168613ac06a8ad705320b8494482270129035605a8b4309d6089c06a82dd012a0a7494440d580d202d45a18bd305b62c6c79081e706063c4205acbd3016a48dc5e340b589d6134c86f81c51636115c274409b979620d44344095853a2f4c353801513ca06ec5e880950966134c2788bc70f6e19543f7865d049502565e88a5509d62f4c00a829715ae0b6c18d809301a900565e980150b2601aa00ac22d0029013e07e91ae802b06fc04d804f029e134c0bf88250b6a29545a181b5110e2f4c96387490e36025458d82e322ee00540868bab016a0e3c20d40958ea21e0426985b521be43745d58381226d013e13f809b037e2f1c5a185b5012a42240278bab0e822c6a13fcb43096613545e58bd3024b0b6488b404f813621741df80fd073a1cfc2bf804f024a22ca0e2c34b071e42aa0dbca55036e07142a38bd3097213145e3806b1eda0a6c30641c5853a2d0c5e9829b15ae45bc3a887810f7a00144f288dd023e0aa48c8806b178e1a6c9618bab0702029c0e283c881c31aa4173934f086e067430b853523d215442f587cf0d921b143e180e10f7e1684161422f9d9a3f840588fd2842f3bf47ec86e91ae907ae7818ecf1fc2249c6bd41d18396074474b41e99c02208c6d741dd82921d1a0e0cec91a6a38647678ecd060a39e20d5cf911dde1ba46af416d8c9605b20bec5530681035e16f80d68263139410484ee80f701ec1be4119a3163134002406b90d208bc115806900d62e2c979811b166205f45af8b9302324cc409883ba80d708c44eb8b31037205f45af811b0356264c0e18503257e431c5cb844f171e2e443579207022e185c03541ab82362cc40be8b5f1726046499883bb231222ec315417d90d208bc598823113ae046c0d98061045601a43aa86e30e9e4b1c5cc41739aaa3dd41b88f70801314fc09a80091d7d05961818dd082b306d44ab920682ab187c2f3415388ce2dc20a3cb2f044e2b3454141458b3a1ac43bf4127922e08244fd4125a3be48a4450411996622e5c34b8b92821303a48af4103822a169429081db050a22ac43040eb838611fc08140d7a14e01146b840d59796104c25c8bc6817b245453740b98606024e0e0814f067a01140be407f80fa048203dc00d06f101e67ed8ec904ba3dc2022c079053a01e40b2804505360b940b8807b1f7600748d7810f27164e4403f907d07e222b44b8823f20fe3dc203fc07902ca011414d82e501a2024c119407b800a05c403c829b02ca0114172926d02d200748d7810f27160284049939102e6022c05c889f11d2085c359815680f300749c88171023205cc0b280bd01aa01fc03e807b0e32110c03c40d5808a02f48d78297003a4e440b280bd02e204640ac8045235e09cc0f5837d08d63eb424e81730116001406a87ad036202847b88fd70cde0fd206ac0bd02e2046402291af04e607ac00e939106fa11ac12681732166145c0f4907711a502f6022926d003a4e440b88173017a035414f83a30c121a644de84a712d10356139801d02e2046406a80d703d60df206bc17101d503569c8846b049a05c40b980b99d923dc46ba8fd71fb6129c7e78035017102f614b8171008a47841ef926d003a4e4408c817301aa293c05e815326ea429448140bd803a4e44022926d07be0354527817102e6182405e40d582e2)) (q (ReplayFast.packedGroup 6 0x242c9b3853f046216ec0bb81a71fba01dc7e2857107d23f840708547239626dc7e94041999a0066115806f1b96010403780190086080444c810d0a6605c40bb852b0a320eac21085f1060609c47718d45257a064a021c01900de01042998231004a0c748e685471132080428c80171c5e010c4db8f250bb20bf48e54043863a226400b8041040238bc2a3824d04aa3c34908817f074d006600c806f008216ec0608043094a0314061810c818b010c02082310b76069c1008e2f1e5a3ca47918571074a0fa2021c1bf0082010c2dd80c384023cb479483ab0cd20992060c06f02ee226200cc06f04620d7c06081a711aa0d7c18e8019008214cc2dd852b141e098428587070fba141c33481f50a1e08042ca83a51e45030644d804080df01bc485936724c2481403791bd24c2242c9b3823100fa011406080c30a2a4bec02084a51d7e1c2c3af80c5012a04344bf896f06de41ac81f40c5873e0314086897f207e25ba062c35f24b1030e037807d237a498448593670a2a15bc97d80450182010429982310b76129475f850d0e061c2c3828ef91c5234f43c2875f0d9238ac2b3810d0a1202541db839f1dfe0fa46158f0323963bea060c24d15364b3c3a3406f808201b6104803880a708447d64041846201041158d3500a601b4086806f06be13fc1b88ec9002203041df80c302160d544be844107fd030e0208dca81830104115880680df014c03680171c32043402080391a6a00c411585330b76030410a888102920ea43e78ec70626037c97d8e85037a01ba060c05300da005c70c8041007234d4018822b0a6616ec0a487cf0fae408c1028e8525f639e476081cd00a21e6c387928f09c60c4403885710716003c06180c1022a169c06d821880db010469a80390b760eb40624053911e010602080451c31010669a80f900da05040868041061a04cc04585330b7639e40e680510f361c3c947924b09c60ae408a820f00a61f5446192fb01b61b3403a8e8482830edc8e6800d0381031615c8e7880db04cc765806d021a10840208533064a1d6436485bb029101b676580c50a8e01b42ec834926f901b67658231034e3b041d28571018a04cc29985bb1d8e102c0bd85950e3a01b43e7814880db124481187850aea0e349208e8500da3a5c0a0826d245905ee3ec87db0f0a1b243f08c2a818b04cc29982310b763b3c062810d034e05ec76040c59d9e03e4020859b018a15cc1268747251a1324742417b8cd215c41d285950fb61b240a4d24b1cf104ce2998827046216ec1af84ff1a6a412c1b78371034e00647648ec11c32004446a834f0ae20e7c7658ecf0cd216543ec87850a223b1c21c92590a2e215a084c41d0011038611f8fe11eea101c2a39367074d03661048e7880730364001831d0072372c97d9069077a046a06cc20f000634546ff8dc1007b0c8c37440399b5e223401c8003063a4aec01e80d88073000c18e92bb1a2a223c1388dff1b5e151401c8631060637040c9829f235a09e42c7870e81b338046d780031b2e27742129264807303646fd8daf0006345401b831d1bfe4aec01c8d97032e38044ee84250bb900e66ff8003063a00e201ec03d1b95036668a81351b2e000c6ff836b063a345401b8039911e05d46e0880902f9000e01c8dfb01c2365c00181351a29000e0708d9701b238046d7850b0e161bbc4ee80391bf6107400140d99b5e223c6f3854701c2365c01c8dfb064e374c06e825502f610146fc85d904e21832033c273242100e60cb8daf1bce37fc01c8067049a04244ee40679bfe036401cce0100ce07a401c8d9701c3005c44740d99c0237fc0338de7007205246cb406786be00646cb850b0e061e1413085430e121f7c06c8df900ce038421c844881c3142c38487df04c2150c1fc8dd3198646a2033c35f0032365c28587030f0a379c13085430e121f7c06c8df90396108c6fe83a91bea0c442b88449087237041fc8553225e374a01cce01007210440d48df88073380401c87b30e0a1b2438186c50a7203846f992ab23d2345403385390bc648e41a387f3026645fc05391010f2d0386700803f1bf6379c01c87b30e121f7c38187850a7203e41ba80e101b22abc6fc825304ed038601f8dfb1bce0dd419d80390f661c243ef87030f0a14e406c8df9087234545b483030bc603840ac8b268353379c01c87b30e0614e40e584231bfa0ea46fa83110ae237042a984350bda1f0a0cbc64919fe223a0bdc99d1bfd00f600b831d007a03e4700826f010205ec6e981e9035237f20bdc1751b2d04fe04580c102f604fc0cb421985da08620d7c3df035d092e0dc849721864072108c2111ad20d946bc424792860b7c84e423f91723972033c5350b920c4c0e5826126c20c6403387030b024b5a117c36f021908566d783af1d95079e0f78120831709c40024057887a06c402b8525031507467208891026a0faa0e2c78b0ef906fe00b8090837b014473c41ad8b8a181200ec24d242100660868017111e007400c4091808a223a00cc8ad00920cdc298851700323554751898f1dd63dd40b98091006a09e4997860f02d100660248333115a1c8c00c829b0ada0f14087926d271605a411f84590429006602483330e4643642354017821a06b400b8e7902e208246e0401784de00642998553039a15b400b8637037a3b1c18984030b92) (ReplayFast.packedGroup 6 0x276c057809a810f0ee42a587f106b900be2db823101760f6c1098086804706841bf81a10032086c0f4820d060605dc022816b008e02540fe802f0166008c347807b11ee110c0948249131221a20d0d10b0032157c0868177008a32644b8897f209622fc0b5815f03e607fc00c821b03d208341818177019a01fc118842d03420cd421c82b30af6250c308824704aa21920ffc0190436057c0bb816b0a020ddc27e8687001a008c12980bb043a157c64c842d087233fc1cc81ff04b302bc0354253803205ac0bb84fd001a0ddc1dc8a171549092613882c505c5026e0cf806a8003000404d41af800206ba04ac00101290916000897a834f00040d3423d80021bb211cc0010491009601285c684670004209421b8002086a013c001004d08c60008998845b00042d841cf8002073a07bc00101ed02260128088845300943b94219804a0a9210ac02506990836000820c8423009442a41fd8002493a0fbc00104c5052e012814a83d300048ff41e5804a18820c1c0250305078e01287cc83b300943d641d5800208ca0e9c001135906f60008844835b000442041a9800226fa016c0250059065e00089c6831700044da417f8002277a0bec001136105ee00089d482a300044f441498002279a0a1c0011399050600089ba827f00044f141338002269a08ec001133d046600089c2821700044fa40fd800227c2079c001138103c600089f281cf00044d140e18002273a06fc00113dd036e00089d081ab00044d4402580020092068c28f156902fe25d84c113b1027e2c68062813708cc1c991bc80df17cc30b84551835018e00c806316fe026c595905d0ea21ef435a8015064228d2031c06f00c60b1c00a8303165628d45c3809f15661da45ba81430b262d8a04fc29b00df01bc5c38063060628d49598b85002a2acc2fc892112462cac0da85ff0c7a185430985330b122bca04dc30300c501be031827104ce2e1400a8b870be63d341378e5f01ba0b1c0378b2b11621d343fd824d1242248c51a92b3106e06dc30a86130b121644904823880df0b84031cb87146a01bc00a806316fe11a4261829702a1018e031809f1655018e00a806316c6131c51a806f036a1aa4180874d0e961fbc04d8b8525661f1c18a85f516ea2bec11e8b1080c701bc031829b1709018e51a809f165606d435483010e961fbc03781c309aa035c58882cd0cae00542f9838500c612f4022937f16f5027e14b806e81370a6c037cab3002a28d4037809b16562e1c06a8045036a00542fd82d722ca018c5bf409b802a2acc51a80ff170e0a7411689d3036600545c287e905262bea037ca3500de2cac14e860880df005455980ff01363904022806e81370b5c5c3406f836a17a400a82f90ea21ef40318b7f0d6a0c82031c01515522dec5c384bd07b100ee07c812d027d001621f85588003027c0008d35007618c405f80051d9a192473c85331d9201442a9837114a500ee0318001007602fc69a8ecd045a39e42c6809f01a201bc13c809a81a300ec2b18b5c813f000469a803101a1026e1168229000a0a7c0c5826b013e223a031c03b0b1a018c0008ecd0a6639e40028d35017e174c086854710e606b404d4063800200ec05f80051a6a3b3473c85330b1e174c031810d0136151c18991cb1d8d034601c80450949018e000803b26721d343998e790e923b342de8d35000a1acc17380631d8e034437587130ebe46b408685472395034608a861b03fa1744141409b800208a404d8d351cf201447668553039a14cc00282f70e021b4439581e304f20a7c126818b04e609ac7518e191d2e0b2c90b409b8ae215cc76092fb1d09018e2e685cf03f9000604d80d1000201b4002818b00c6036c069c2071ee903461af809b00c702fc000824d209a062c1038eea800300140008f011af2014403680451cba17a4252853f007602fc06880d301be076482680630e0604d480b822d1fb219248e089bd04f203c40ef40df9cba096c11f80e71ee9000604d806d01a6034402284a50a7e02fc0708e2901be03cc0ec870b0db2000409a92111df903ce12d82551dd63b9c073c5db01da0912070c05100da011425280bf01be01bc03282790db61f5c0f2822d2375037e036835f01b70dbc1a7810c818b039c8af409b9a6a026c060c2071aa9026e116800504e203041148005053e026c44183c303ed030e04c8d54818308a400280e9052a03044414099840e34d2037ced30dd500ee116822900de0a6c14a8005238200ec48f8ec907860824930803880770014114806f017e02641e1926100723334074803b01b214cc1b8879a813301bc31880bf1132372c480888302e20dc42958505026a228a037c22d0452001404c806f031609ac04fc1d5113101be04c8005045201bc04f83a70182030c08c86830561030e1188229000a026414f809f018201bc1d390ff17be25dc48f40c19536498204fc00504522a6c04f4099800a01bc4478dcb265a09c40e982a480df08a428a806f25f6498401c8ccd000a03f42a380d9021a41a415c406f9b9608a428a809f01a2146c0c5829f013203ca025c1351c81010e74d82091bad010670a840d084a395a00cc01900822404766890b040e4d9c7ba81711cba010c086806f1fc2012c212822b023a4bec03b406f80fa09c454d939e808700640208ecd040e3dd40b88e5d1202)))) (q (q (ReplayFast.packedGroup 6 0x445c05f89bd004a09b42c681aa804b0a54259807f05c6026c06381ef056e087c10e84010ab600a447190dd07de009485c895506561522063c2e30cca238a05fc63108e902ee05f86ff141502c62618321141501fe259812f11c501ee109858d15d9019e11380ac80b70b749ba400d8dd20144425400180f6000403384a48003000400680c1001a000403f807b069e0d7c02381a30bd2113c04581a50cda14fc75f87030e161c1436286d90d92034c02d82071ecd016e8f1923903664aac3f9834723d2029c30b90190dc2032a006cc4d00f5000603f807b189a01ec006804703463ae41db834f06be3a8c32482031d0a00043f393a9041e39e402d9181029610ac1eb873680ff019c03dc31d037e01ec76782071eee086c10781eb141e0934264928c80f7011400683b3076e011c03d85191d96396c03e8001043a081c7b980b10ca205ac1dc8fd121de0764169407b801a0ecc1db804700f614ac72a8e1900fa000410e81cb040e38a4720865102d60ee487781d905a6395c0c2855301c501ee006839f076e02ec29f807b08460984285870b0f6219a403f85c517da2494266407b8846142c38487df0162081c100866900fe3dbc79281c90b8a05ac000821d1e8a01ec13384608177108c00683b3073e3b0433480bb1d8e14442488786817700341d983b701760b1c12f8899072a01f4464827721de03d205dc00d0cd2108c1d983b7089e022c05d87f5044e08ca05dc151002a026c5a383db1d4e2eba04fc09f03f902be0f183b88147172c03f40a18d62441a032c26700ca48b435f80cc807700542c6803a813f06a45768819159d021e0be858d03a5017e04f800e80bb29642c680148077054400a8b47243a2eba007ca39001e113c05f8b8321b20992007c05d1626003c05f8b8300760a5c181814d010e017c16883d716ca198c885906c80bf02fc5c18087038e15ac8538471030e2d9400d8357065a4c948b5405d80760a5c5b88ab50076003c07f81390de61cbc1498ab50542003c05f8b8315fa08dc97e92b116f22e2423f80eb1a9500ee007817b00c62cbc359838313561d3437a81db15fa2dc407f80d0801f003c5978297156a05ec0d9806305260a7457e8b890a3a186408a92dd16e1003e00782f70043083c04d400f815e2cbc0078b8900420a6c55a402180c61acc14a8afd022a013407f8b70801f05ec03180af165e0e0c3a8874d0d662a0c02e805f036602fc5c1892b1252256c2ae81c30146031c55a907f250a2bf401081570142063c3b5804d01f6003a010c0bf1706070c03186b305ce05ec0d9808f16ca135401d802106c202ec089891a8143018c359817b02ae3a9c0508b67068a246c0ac811389262de2063c17b00c602bc59783830e9a1ccc359805d00be24ac089804d022e078414280c6822f037495880c681470234051815682270454063c28f15f902fe05f829d165e119499840bf9712054c0bd806317123adc3e0875320ba051a038c1b506021d3437a881d232900860da8301004202fc0bd4021836a0c043a4871b0ea21e04372874d0e661e54173818d125624a45b380a7203a0cbc06390a102ae017c02e833b0ac215742b88205007601c489a811723022de4155828502262bf495c8020822f118c08b819d22fe487c010401983aa03fc00a4001803200020b6c01902d9005600c8014817b006405e42838032117a067c019019d033600c80cc8473006411c428180320fda13fc019092908ce00c82328437006410d4231803208c213ec019088909d600c843a84db006444f42658032157a0e9c01903a5098e00c8a1884b3006453b425380322b2a128c019176d092600c8a48848f0064537423d803229a20a1c0190285050600c814084770064504422b80322b7a112c01916b1084e00c8ae8841b006452e41ff8032284207ec01901f903ce00c80f283fb006457841f5803229920f9c019145107a600c8ac083ab006453841bd80322d6a0d8c019160506b600c8bea83430dc42a980510a8215a2020c10d14c601020cbc3a11f8d062e1278f4c82ff21dc6aa41698512114a02ac0551ce104ee2fc82511e9904de15a81b08233224c1b88902820f0fac1b88890820736f412a8d9081e3346c1048d3a81db041401640df84120db205fc56308ee126a057c227150502b600c8aa70b1a2aaa04dc01903a90256356844a812702fc17f408789a2024a042c03707f5020e29d810680ff09840fa407b84ce03b2032c267015900ce04182248007000c885810c805f2b243e38ac6804f175c306402382d249a43a3401f860605f408581ad037a046401180db058e009c00f874d0f062004017803308de0542019c73325621bd408a81b50d5e200430c82eb026e04ec9428eb30c76040c06e80510066154c29a85cb00ca1b4c39385990f8608ec32c82c2805f007c3a686f5022a06d435782a308ee3c74078813b06d249e406f92f3045605fc6e3818a8047042c16387530046036c00f817c80470464085873902fa4ac417082dd035208dc0cb400580463134011800d0342006410d81e9041a0c0c0af8177008a05ac002847d00f6140447b8683005e0fe4858851f0a4a08f40bc82df251a1252017c4ad0b8223d40428258800b008c00c80cd001a06841af8019043607a4106830302ee01140b5807b005e0014086807f010e088411182b30af6) (q (ReplayFast.packedGroup 6 0x26c10e804902b60b8c0b3827b03de03b2016c011053600b402c4069805e48b4031405980be01bc027402d805a018c008817110f63424325864500d100b601780630022017c035804f00de02040b8809b043e100410e800305c60adc13d82a703de0bcc1b38d0100b20dbc016804911f501be008802f00c6026c10f8401000648b415b82f30ce501ae14d801080c7223c045801100be01ac0b9829d0536000c16a82db271e018a035c88f0032026c000801100be1924325864505360a5445280b50006011433b4063945606f406d80a116ad010609e8c9f06e219ca008c05f0082030c0088063005e0b1c02f806b00de03f4112824b035901be2c68b5d190a042a035c2510b1a2ee2020c04104710046017809b22c60044031c2390082017a008c01100be25c418e833b005e017c031846b00dd018e00880e921b20012008c02f0136016c10e833b00be113c035831d002200042448441087e01bc031812109ee13e409b84f480df08b41b9876f0eda1d4c3dd8275044a03848c28b5480d71224017805b00be10e4220843f091a113c04d821f19fe018c749812100ca1a8427b828b12a22c0452b8b4522ce0522031c1c3095d016e02f804f9202220c6e5836f06e20434000891e8083163405e8061021500be181805f0122089c1818307005e013c8de80410e61013e2508da2808346f44528001023100be00c856a805321fc0e280258136083c2a9926280330c0c14e82970c12008c001400f80320754012823d001e04940f9400f853a0754012823d010e06ec00a8247001e000c1468ffd03fd0096012811b106a009408d801903aa0054043828303e64b1c16c87510e961e043f7802903ea19541c283c5048d00a616c811b09aa005404381990492029c1e282470bea0e14131867b221a437200cc1d5002a009408d84c3047a0f140ea8015097a07d425980b9002a091c043802502360754261823d097a07d40cc82490d46029c25981f305b243e40458aa9067209bc1718019233500962c7859303a9006626a804e801f17e42338019005200941f0802f0082083437d800e808317e401283e10bdd00be2f781328053006423386ad0bf209343188029026604748bd87ff0fee0a7c3cc872f015643d406a823500b607da014c4670bf2010401787b90ff618e2012c63109d60064243802501f2119c126860908f10066014806301ea0934806808700821ee43c783e10c62182401280f908ce17e400c83930966134c0378426803318c42fc8467004a09343048029010e01043dc806301ea1e3c1f08071084e130c035801880e303e40cf806f09a63f7a037c11b1fbe128c0cb40638bf2119c04380410f721fec31c802f0f821d4c0dd8631049a182401280f90d5a04ec40d900b052628aa014c631049a182401280f908ce1ab427585f9005200bc31c87ff0f7a01040be84c309d9010623381bb230a12640ea402f83fe163450a4029989240e424683750081009623385f9004a00bc0e788110f721ed43e0878f0ff61dec3a984290c720f84031802902fa38f4073402989d618c40148e3d141a07cc3168129189240e419d848d079a4c9c50f402983aa00a450a406b8df628aa031c63108ce13ac24385f9049a18247ed402f810e17e42338025037620443dc87fb0c7200bc0ff878f08520f8412686310c12397c1ef84eb1fbe01ac113806280d700bc0dd80250bf202541064063a07218b40948c49091a05749938244805f16342fc8467004a06ec40887b90f1e10a41f087fb0c721ed43bd863109d62854014809514c100a681c862d0252312424693270905009623384c302fa075437d8a2b159a089c4fe400f8526288a001c025000602b441a827e80070094001800f132600a44de91d905ee16340674029804a000c0078993137a47645058ae10f8e2b6a007c025005206e4031802f03fa2b3c3599159001e2b1426a91d2805f01bc129802f0b162ada017c06f004a280403589bd0006436423e802e80df163403589bd00c600940018029037201c40f490d908fa0054037822a80e3018c35481fb005101ae01289930005018e03182d9159d018e012802903720b640fe8a0b001e2b1426a91d32671003e0fe81890051000e00789bd00060f14012400380e200a40318ac515b60c7c047800280c701c40148063140601ac0308497011e0322031c0630b1601c40148063023611b4054407180c62ad4038858b155901c6012800f078a26f2007c02900e2003c0c68a0a80e31634031c06304760054236802900c207f43548070805301fc0a0402580f600a401280ad013e07f449b8014813f00a411d4025805208ec14e89bd00f6089c014814104b202940dd927f0f761b8c065808b004a223a033c001021900a62c6807b00520a040d481bb0d62282c05d910708e64504105927900ce29ea014c58d00f606a40dd809f2126450453d87c10ea61eec3718adb141611a40148ae701622b3c33e916315c20cec1f18430816306a49da915b00cd00a62c681a925da0094014807a813f163456d81a925da01ec0dd86b1004a238c50580b108d2450453d8029a1c22b3c04f814501160e04269814f00520602012c303004901fe2c681a8805312ac2b683c0804b0b1c03d80ad22b61d443de865b058e01ec056915b0ea21ef435a91170162009450186ff155d009603d80ad058e) (ReplayFast.packedGroup 6 0x2c009801f1eea05fc0c8869906e200dc0ca4015801609740c5401380260c7400b40138006160c005c00b007601140198051000601643a3400b860600cc005805100b1002e00580330076000402380512452004600188ff07ca35547ba8e41009603bc01a82611dda0084006400b8076002c019803b02ee004402884c90462011404d82c70002011c0458003063a41540978451002a004c0188c7f053e047c2ef938b0aad00ee01d85db00a2016a01dc0550606014401d85db00b73cdc01940598a8e489a01dc03b00ab014400181dd006500ee028804d003a0d7c29f922d0075014e78386e91b0d0146019826700a20a5c04d826904d6003c1af8001040e2612028c267049a09a414b8d8f01363afc1078703202e0e1c1f586e90795012e0258d54806700cc00f837f001d013e1bf801c809b001c00e40439c820954772403d91f2002201dcd09024e4cd443f8637005100e60ca83eb0afa22443bc8387006f18dc01240338032026a018cec91fb601e413080171cb100ae0449358803f001c00c801d801e026a008c01104ce0c0c005829e80230f14002400b850e099c00286d50436090404e80b30771001e003800b0022007c033801c803f313436b401d800e04340038011003a002c00c809b041e0d7c1ba8c4d199a03a42a981cd00a21ba494787130e22161436c80391b963ae400b91c30df200c41878e19011a1f1490f871f07ce3b1a00ec0d91b410046036800700cd002e0038067111d001e00f80190136083c0278011000e3dd401e8e76800f0044027853d0032026c107835f000e014401e800b043e007415b805306b236dc13c83ed01090076138826f04ce3b7c710802b1d35002e00c809b041e013c1af8011000e00f4028853d046221fc0b880051c420e7c3e88757202e077c13c92191dbe109401d40078a7a026c1078e7d003a05c40028e0f073e1f443ab87610e2e1bc40198e73000e09c41338e7f005639d2003c5730116314401b82e302ee0a8473d81ed0842001c005807500e63f0408081b3025a0d0a019c1711c1e026c485865100ca39d40158e7f04e2014a00ecda1038a0d8c3b086f1003a09c413782671cfe383c3d48e74803b026c10f821d05c60adc91681f105e60d6473a801d1c1e020c67f8e7e803b0bcc18e844f01f224cc0ba82a70a9239fc73d8111042219a420f86a100ba01345a34011809e006400f809b041e0d7c1048201003a00cc008803d1b76087c021824d056e48b41798dbd0206095c4998dc48087006404d820f007a0c741af816123cd004618e809b041e21fc021800323ce49940088271073e01dc4c186231079010e04d887f043e093415b922d05e6010c12a82570aee24cc68840339eea00f4019401d809e006400f809b041e0d7c02a8f75007a22240228e410f563bb400e800323ce09ac1cf83a10bee3ba202ac04f0a7a006404d835f000a0e7c8f387d1049a014c02a8193120101561008ee2809f007c1af8d551a6a01b40b88005073e013c8f34053800a027404b890b0ca208740578358809f007c6aa824d1106348c264802f84aa352200fc01f00020064163809b041e043404c8069040e016200fc2c7111d00661818019111d004e09f8b411d4e2ea2008c00304de01541c3400f801e00443a18011199a017c008837101d10046007805f12e2003c02f81a707b6013c02980470022087403e85230771004602f800f12e2017c0078011069e004a008c00f00be0044009c107070d0046007805f02e6003c10380450381003e017800f002218c40028097013a004c02d83b88027003c002809d012e004c13381710002017c10e80b71272246c2168523087203da009c227002218c414f800f0002017c017800302e2004c39684c9127201ac2208005013a0ee443a80b28027003c0178005002218c4113829f0026087403e809d015d004e11380110c620a7c017800f0002017c48d893900d604a442793010771003e666800f00be08bc074400f9b9600bc113800f04ce48b2007c02f189a470c0178013001e000c02f80110ac617e400a400f80be00442b18631189a089c163844f051e003c0308635002a17cc0d881bd22ce007a030c0f100c2050c0db80f280af38441048d92802700bc6268dcb043a01bc11380110c621234244802f04de31346e5821f043a0b7c0e18057214a01c400981f90a2a0cc41ed84d5026200ea038c1c3066e0ccc28a84d502f101be0018c9f02ce0312017c05f005e229401780011b4501ae02f842d127101a67ba82071d99018e1f58d8f001a0f2c207405b83b21222017c02f111d015601986e9202e1c0c6d38ea280670f2c73b402f805e0154019868d051248fa019c21d044e00bc02a828f00b6000c022821f002218c403180330c1219da031c28f033613e4915905702d1016e10f80110c62122c15f862d057605b41114055802218c402a848c80b300f473c4055802218c410e8227053e00bc02f80110c62122400080550882070c21980d6805f089c03e821d008a004431881f90a4a016414f802f08b6070c26c405980fa07e42928515044e0004022828f000600443188607059e3dd46aa835306de017a017d1d1002100b60f381f103c90046016802f0136018c008829b00b6087c200402d805a113c01780630022017c14d800300b601a4020836702e2016406f87f880b3))) (q (q (ReplayFast.packedGroup 5 0x52008c0010006093400880490ada49b486a91e1021e0394009801511ba005c0ba8ea30d321e8c1644017800208a40498eca802b000414f83a31d91004e9c7931d0d0a48aa008c001002200243188ec91c3239e469a8ecd0a660682004c001053e07040048ec8802300049c786090381003e1268219001b0934011400b80020702004c7890745000e0018297009a000c14b800301360024137800b001e0114139826f06be082c01c40098012026c000800f06be083c2528d351d9a003473c400b80023a8a004c001110a34d2000c0110002004c14b804e80030054060801501a601b4022820700da00547208011001609dc8e6824d006a00041b88009082e3dca000c0011ee100560088297001609bc1388015000205dc04d820f002e007c6938d4d1b1a028c6c4401f9af6002c691850b0e121f7c00f91d51a91007e0058d4b0146360a00bc011049a00d475f870b0e121bbc3ef80171fc20044126800b003e008440980dd1e9500860058f5101463fba00fc00b1c7639a420a8e6c802f004412680351d7e1c0c80b86e9006a004412680171cbe014c78483710079005e38190170dd238a418b8216802b005464e801104de09c41268d8f1d7e1c243ef8015002608240058d1b1a0a342c8ea8d16802b004c0088271049a09bc6c78ebf0e06405c14b809b003a0824107835f002a159468081091a2100563748dc31b8a00fc6c8401380220a5c02640118032004c00b8011008a0004001800b1196236400a80290a720dc401a809b004a083c318800d009611bc23182bf05aa2cf2008c017000605c40108011002e473404d81710002000c0058035003e00b400e803103ae00bc019823e805f00bc0014033841e00340128df70c620afa018d2e30c1100b60058371047d007e00586e6802f007c1f58011002e007c01688ad06be01243c480031122026c1c381d71b460f2c012821f0c62106439288ed024616aa016c0030016232c46c801506e2026c107806303a204d412780568053002c014825b0a4d00a60058042803f00442a3800b003e4354024802702ea457c94180e502ce09ec0c1802905ea48aa014c629044206ba00fc0030042007c00885470006026c0eb8cff0c62191c014802d05c500be0058ee704aa38a200fc00300220d7c456801f0043002c0178d22803f00441af88ad0006002c11f835f06e2002c00888ad002e1b9c0014017a422004200ac00b1aaa096c1278d1e8023000c005801500220c0c33b804504120592008c0110027007c02740118006004c0008017008a004200bc0010a7e002c7298171027a327c72f86730082095c31b80251c49004e00180150a7e) (ReplayFast.packedGroup 3 0x489c01381210561000600085e5008a093414f81e3001e05ac0af8105145e0e9c0e0400580120dfc0028003049a30dc011400986fe000c126801121b20cac194800906fa00542b6926d23c2043c072938b00263eec323860d06ba0ab41e783d502ba0efa009c001049a15b4195810f271647840a583df0652436446e8155002e05d40094017877e424410a9380802b0df40088003049a436400483290656002c94187890c8e489c30685d7055a00541d8801f002e09f410f802a803f000412692271d46232c31f82c8802f058c0b7810511ee026a00ac3bf030242441e792310561004e751869905820b22004c0090ada)) (q (ReplayFast.packedGroup 2 0x9340228547244e19b2004c00500020c0c0068002800b0dfc000830300060934183801b000a4a0c2a392270c7e0e22002c303049a0c1c00d800523c2012424f814b044e04aa002c24d0ad645e433b8293048500060038003001200141bf809b013a025c86c8045049a0ca41d983db0002002c3238643003e) (ReplayFast.packedGroup 0 0x320074003800300020c0c002800906fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24765 : (runProg 6 (evenMask 217) (s24765,get4 s24765 0) p24765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h54 h76 h78 h84 h86 h88 h92 h104 h106 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R Z4971 u76 76),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z2138,(R Z5970 u68 68),Z2138,Z2138⟩,⟨Z2989,(R (R Z7021 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),Z4328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1363 u28 28),(R Z5466 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2276,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2276,Z2276⟩,⟨(R u63 Z3247 63),(R Z7191 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z481 u14 14),Z4540,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5636 u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2504 u104 104),Z6698,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3467,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z722 78),Z4704,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u54 Z2755 54),(R Z6873 u68 68),(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3686,Z7735,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3976 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1165 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4372,Z300,Z300⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨Z2319,Z6420,Z2319,Z2319⟩,⟨Z3264,(R Z7239 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),Z4577,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1733,(R Z5701 u126 126),Z1733,Z1733⟩,⟨(R u113 Z2532 113),(R Z6738 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R Z7458 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z746 79),(R Z4739 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u54 Z1930 54),(R Z5813 u126 126),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u63 Z2820 63),(R (R Z6901 u82 82) u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3729,Z7762,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4045 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R Z5025 u76 76),Z1273,Z1273⟩,⟨Z2224,Z6140,Z2224,Z2224⟩,⟨(R Z3097 u28 28),(R (R Z7121 u40 40) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z354,(R Z4444 u106 106),Z354,Z354⟩,⟨Z1496,Z5556,Z1496,Z1496⟩,⟨Z2359,Z6549,Z2359,Z2359⟩,⟨(R Z3316 u126 126),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4622 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1782,(R Z5734 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6782 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3594,(R Z7602 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4835,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z1975 u118 118),(R Z5841 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6925 u40 40) u83 83) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3764,(R (R Z7798 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z159,(R Z4100 u76 76),Z159,Z159⟩,⟨Z1308,(R (R Z5046 u76 76) u126 126),Z1308,Z1308⟩,⟨Z2251,(R Z6204 u82 82),Z2251,Z2251⟩,⟨(R u127 Z3164 127),Z7158,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4494,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u78 Z1538 78),(R Z5576 u126 126),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6630 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3394,(R Z7296 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u78 Z706 78),(R Z4660 u106 106),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨Z2658,(R Z6842 u68 68),Z2658,Z2658⟩,⟨Z3641,Z7693,Z3641,Z3641⟩⟩,⟨⟨(R Z940 u20 20),(R Z4884 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z5865 u126 126),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6989 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z4976 u76 76),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2142,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2142,Z2142⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7031 u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨Z244,Z4340,Z244,Z244⟩,⟨(R u92 Z1371 92),(R Z5488 u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6280 u83 83),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3251 127),(R Z7197 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z485 u14 14),Z4548,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5659,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2515 49),(R Z6716 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,(R Z7394 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),Z4712,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,(R Z5788 u126 126),Z1892,Z1892⟩,⟨(R u54 (R u22 Z2762 22) 54),(R (R Z6878 u68 68) u116 116),(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩,⟨Z3703,Z7744,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2159,(R (R Z6075 u40 40) u104 104),Z2159,Z2159⟩,⟨(R u127 Z3061 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4398,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1469,Z5540,Z1469,Z1469⟩,⟨Z2342,Z6432,Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7247 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4585 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1750,Z5713,Z1750,Z1750⟩,⟨(R u113 Z2536 113),(R Z6747 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3555,(R (R Z7470 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z750 79),(R Z4746 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u54 Z1934 54),(R Z5819 u106 106),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2834 127),(R Z6907 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R (R Z7769 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1286,(R Z5033 u76 76),Z1286,Z1286⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨(R u92 Z3113 92),(R (R Z7130 u40 40) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4458,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1501,Z5560,Z1501,Z1501⟩,⟨Z2369,Z6554,Z2369,Z2369⟩,⟨Z3320,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4632,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1791,Z5739,Z1791,Z1791⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z6811 u40 40) u68 68) u104 104),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3614,(R (R Z7614 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z4852 u106 106),Z811,Z811⟩,⟨(R Z1999 u40 40),(R (R Z5846 u106 106) u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),Z6937,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3771,Z7803,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4110 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 Z1317 92),(R Z5051 u76 76),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2255,(R Z6211 u82 82),Z2255,Z2255⟩,⟨(R u54 Z3194 54),(R Z7164 u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4510 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5581,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6635 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7345 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z710 78),(R Z4664 u106 106),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1828,(R Z5768 u106 106),Z1828,Z1828⟩,⟨(R Z2671 u20 20),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3649,(R Z7702 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u22 Z1027 22),(R (R Z4888 u106 106) u126 126),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2105,(R Z5871 u126 126),Z2105,Z2105⟩,⟨Z2965,Z6995,Z2965,Z2965⟩,⟨Z3831,(R Z7837 u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R Z4988 u76 76),Z1141,Z1141⟩,⟨Z2146,(R Z6014 u68 68),Z2146,Z2146⟩,⟨Z3018,(R Z7040 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z269 u14 14),Z4352,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u92 Z1424 92),(R Z5492 u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2300,Z6320,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7216 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5669,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6722 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R (R Z7437 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z736 15),Z4722,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1900,(R Z5797 u106 106),Z1900,Z1900⟩,⟨(R u54 (R u22 Z2771 22) 54),(R Z6885 u83 83),(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩,⟨Z3716,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4014,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5015 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2210,Z6098,Z2210,Z2210⟩,⟨Z3071,Z7096,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z335 79),Z4410,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1479,Z5547,Z1479,Z1479⟩,⟨Z2347,(R (R Z6506 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z7252 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z574,(R Z4596 u106 106),Z574,Z574⟩,⟨(R Z1759 u106 106),(R Z5718 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,(R (R Z6754 u68 68) u82 82),Z2541,Z2541⟩,⟨Z3574,(R (R Z7581 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4750 u76 76) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,Z5828,Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6911 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3747,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4076 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1294,(R (R Z5037 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2243,(R (R Z6169 u82 82) u83 83),Z2243,Z2243⟩,⟨(R u63 Z3125 63),Z7136,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4468 u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1507,(R Z5566 u106 106),Z1507,Z1507⟩,⟨(R u78 Z2378 78),(R (R Z6574 u40 40) u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3328,(R Z7278 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z656 79),Z4640,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,(R Z5746 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2597 49),(R Z6829 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R Z7624 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4858 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R Z5850 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2930 49),Z6960,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3794,(R (R Z7819 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4118 u76 76) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1327 92),(R (R Z5055 u76 76) u126 126),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2259,(R Z6230 u82 82),Z2259,Z2259⟩,⟨Z3200,(R Z7171 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4522,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5585 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2477,Z2477⟩,⟨Z3420,(R Z7356 u83 83),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z714 78),Z4676,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1838,(R (R Z5773 u106 106) u126 126),Z1838,Z1838⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6858 u68 68),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3661,(R (R Z7713 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z1064,Z4901,Z1064,Z1064⟩,⟨Z2122,Z5903,Z2122,Z2122⟩,⟨Z2976,Z7000,Z2976,Z2976⟩,⟨Z3848,Z7845,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z4999 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,Z6042,Z2150,Z2150⟩,⟨(R u63 Z3025 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u78 Z284 78),Z4360,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u92 Z1433 92),Z5528,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2313,Z6348,Z2313,Z2313⟩,⟨(R u127 Z3259 127),(R Z7222 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4568,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3528,Z7444,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z742 79),(R Z4730 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R (R Z5801 u106 106) u126 126),Z1920,Z1920⟩,⟨(R u63 Z2808 63),Z6895,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,(R Z7756 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4032,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R (R Z5020 u76 76) u126 126),Z1259,Z1259⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨(R Z3093 u28 28),Z7102,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z344 79),Z4432,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,(R Z5552 u106 106),Z1490,Z1490⟩,⟨Z2351,Z6519,Z2351,Z2351⟩,⟨(R u127 Z3296 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4612,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1763 u106 106),(R Z5725 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3579,(R (R Z7590 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z766 15),Z4822,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5837 u126 126),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2855,(R Z6916 u82 82),Z2855,Z2855⟩,⟨Z3760,(R Z7788 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4088 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1298,Z1298⟩,⟨Z2247,(R Z6192 u82 82),Z2247,Z2247⟩,⟨(R u63 Z3139 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4480,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u22 Z1515 22),(R Z5570 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2401,Z6606,Z2401,Z2401⟩,⟨Z3357,(R (R Z7284 u82 82) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z702 78),(R Z4652 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1814,Z5750,Z1814,Z1814⟩,⟨(R u113 Z2634 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z7688,Z3633,Z3633⟩⟩,⟨⟨(R Z888 u20 20),Z4871,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2025 u104 104),Z5857,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6982,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3810,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨Z2263,(R Z6252 u83 83),Z2263,Z2263⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R (R Z1627 u24 24) u28 28),Z5606,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2499,(R (R Z6651 u40 40) u104 104),Z2499,Z2499⟩,⟨Z3460,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z718 78),(R Z4692 u126 126),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5778 u126 126),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7724 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z1074 u86 86),(R Z4963 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5960 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,(R (R Z7016 u40 40) u104 104),Z2981,Z2981⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R (R Z4972 u76 76) u106 106),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z2139,(R Z5980 u68 68),Z2139,Z2139⟩,⟨Z2990,Z7023,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z237 65),Z4332,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1364 u28 28),(R Z5472 u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2285,Z2285⟩,⟨(R u127 Z3248 127),(R Z7193 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z482 u14 14),Z4542,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5651 u126 126),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R Z2505 u104 104),(R Z6706 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3488,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z723 78),(R Z4706 u126 126),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1873,(R Z5785 u126 126),Z1873,Z1873⟩,⟨(R u54 Z2756 54),(R Z6874 u68 68),(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3688,Z7736,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1171,(R Z5006 u76 76),Z1171,Z1171⟩,⟨Z2155,Z6064,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z7052 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4378,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1452,(R Z5535 u106 106),Z1452,Z1452⟩,⟨Z2326,(R (R Z6422 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4579,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1735,(R Z5704 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7461 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R Z4740 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z5816 u126 126),Z1931,Z1931⟩,⟨(R u63 Z2821 63),(R Z6902 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3733,(R Z7763 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1282,(R Z5026 u76 76),Z1282,Z1282⟩,⟨Z2230,(R (R Z6142 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u92 Z3101 92),Z7123,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z364,Z4448,Z364,Z364⟩,⟨Z1497,Z5557,Z1497,Z1497⟩,⟨Z2360,Z6550,Z2360,Z2360⟩,⟨Z3317,(R Z7267 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z631 15),(R Z4624 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1787,(R Z5735 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R Z6783 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,Z7604,Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4837 u126 126),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5842 u106 106) u126 126),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6927 u83 83),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3765,(R (R Z7799 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4104 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1310 u28 28),(R Z5047 u76 76),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2252,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4498,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5577,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z707 78),(R Z4661 u106 106),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1822,Z5758,Z1822,Z1822⟩,⟨Z2664,(R Z6843 u68 68),Z2664,Z2664⟩,⟨Z3642,(R Z7694 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z941 u20 20),(R Z4885 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2084,(R Z5868 u126 126),Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6991,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,Z7833,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R (R Z4978 u76 76) u126 126),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z2143,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2143,Z2143⟩,⟨(R Z3015 u106 106),Z7033,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨(R Z1393 u83 83),(R Z5489 u106 106),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R Z2293 u76 76),(R Z6292 u83 83),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3252 127),(R Z7198 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4550 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1659,Z5660,Z1659,Z1659⟩,⟨(R u49 Z2516 49),(R Z6718 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3495,Z7412,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,(R Z5789 u106 106),Z1894,Z1894⟩,⟨(R u54 Z2767 54),(R Z6880 u68 68),(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3704,(R (R Z7748 u40 40) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5011 u76 76) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2189,(R (R Z6076 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7062 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4402,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R Z5541 u126 126),Z1470,Z1470⟩,⟨Z2343,Z6448,Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7249 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4587 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨(R u113 Z2537 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z751 79),(R Z4747 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u54 Z1941 54),(R Z5820 u106 106),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u127 Z2837 127),(R Z6908 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3742,(R (R Z7776 u40 40) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4064 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1287,(R Z5034 u76 76),Z1287,Z1287⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨(R u92 Z3116 92),Z7131,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4460,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u22 Z1502 22),Z5563,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2370 u14 14),(R Z6558 u116 116),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3324,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4634,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1796,Z5741,Z1796,Z1796⟩,⟨Z2594,(R Z6813 u68 68),Z2594,Z2594⟩,⟨Z3615,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5847 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,Z7807,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4112 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u92 Z1318 92),(R Z5052 u76 76),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2256,(R Z6212 u82 82),Z2256,Z2256⟩,⟨(R u54 Z3195 54),Z7166,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4512 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5582,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R (R Z6636 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3413,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z711 78),(R Z4668 u106 106),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1832,(R Z5770 u106 106),Z1832,Z1832⟩,⟨(R Z2672 u20 20),(R Z6851 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3651,(R (R Z7705 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z1038,Z4894,Z1038,Z1038⟩,⟨Z2107,(R Z5872 u126 126),Z2107,Z2107⟩,⟨Z2966,Z6996,Z2966,Z2966⟩,⟨Z3842,Z7839,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R Z4989 u76 76),Z1142,Z1142⟩,⟨Z2147,Z6030,Z2147,Z2147⟩,⟨(R u63 Z3019 63),(R Z7042 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u78 Z275 78),Z4354,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5493 u106 106) u126 126),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2303,(R (R Z6322 u40 40) u104 104),Z2303,Z2303⟩,⟨(R u127 Z3256 127),(R Z7217 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4561 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5671 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6723 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),Z4724,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1905,(R Z5798 u106 106),Z1905,Z1905⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6888,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,⟨Z3718,(R (R Z7753 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5017 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2211,(R Z6102 u82 82),Z2211,Z2211⟩,⟨Z3073,Z7097,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1480,Z5548,Z1480,Z1480⟩,⟨Z2348,(R (R Z6507 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z7253 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z576,Z4600,Z576,Z576⟩,⟨(R Z1760 u106 106),Z5721,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R (R Z6755 u68 68) u82 82),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3575,Z7583,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),(R Z4806 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1957,(R Z5831 u126 126),Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R Z6912 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,(R (R Z7781 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4078 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1295,(R (R Z5038 u76 76) u106 106),Z1295,Z1295⟩,⟨Z2244,(R (R Z6172 u82 82) u83 83),Z2244,Z2244⟩,⟨(R u63 Z3126 63),Z7144,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4470,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u22 Z1509 22),(R Z5567 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u78 Z2383 78),(R (R Z6575 u40 40) u104 104),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3351,(R Z7279 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z657 79),Z4644,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,Z5747,Z1800,Z1800⟩,⟨(R u49 Z2598 49),(R Z6830 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4865,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2019,(R (R Z5851 u106 106) u126 126),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3797,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4119 u76 76) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1330 92),(R (R Z5056 u76 76) u126 126),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2260,(R Z6232 u82 82),Z2260,Z2260⟩,⟨(R u63 Z3233 63),(R (R Z7173 u82 82) u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5586 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2478 u40 40),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3432,(R Z7357 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z715 78),Z4680,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1840 u40 40),Z5775,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3663,(R (R Z7714 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4902 u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,(R (R Z5927 u40 40) u104 104),Z2125,Z2125⟩,⟨Z2977,(R (R Z7002 u40 40) u104 104),Z2977,Z2977⟩,⟨Z3849,(R Z7847 u116 116),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3946 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R (R Z5001 u76 76) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u63 Z3031 63),(R Z7047 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u78 Z288 78),Z4362,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5530,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2314,Z6408,Z2314,Z2314⟩,⟨(R u127 Z3260 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4572,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6730 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R (R Z7446 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z4732 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,Z5807,Z1922,Z1922⟩,⟨(R u63 Z2811 63),Z6897,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3724,Z7758,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1260,(R (R Z5022 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2218,Z6128,Z2218,Z2218⟩,⟨(R Z3094 u28 28),(R Z7104 u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z346 79),Z4436,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1491,Z5553,Z1491,Z1491⟩,⟨Z2353,(R (R Z6542 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u127 Z3298 127),(R Z7260 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4616,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1765,(R Z5731 u126 126),Z1765,Z1765⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R Z6763 u68 68) u82 82),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3589,Z7592,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),Z4823,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),(R Z5838 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,(R Z6917 u83 83),Z2859,Z2859⟩,⟨Z3761,Z7790,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4092 u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1305,(R Z5043 u76 76),Z1305,Z1305⟩,⟨Z2248,(R Z6194 u82 82),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4482,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1518 22),(R (R Z5571 u106 106) u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7286 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z703 78),(R Z4654 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1815,(R Z5751 u126 126),Z1815,Z1815⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6839 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3635,Z7689,Z3635,Z3635⟩⟩,⟨⟨Z934,Z4872,Z934,Z934⟩,⟨(R Z2027 u104 104),Z5858,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6984,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3811,(R (R Z7826 u40 40) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4320,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R Z5430 u126 126),Z1355,Z1355⟩,⟨Z2264,(R Z6256 u83 83),Z2264,Z2264⟩,⟨(R u63 Z3238 63),(R (R Z7184 u82 82) u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z462,Z4534,Z462,Z462⟩,⟨(R (R Z1628 u24 24) u28 28),Z5614,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2501 u104 104),(R (R Z6652 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3463,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u78 Z719 78),Z4694,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5780,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2743 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7726,Z3680,Z3680⟩⟩,⟨⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R (R Z5962 u68 68) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,(R (R Z7017 u40 40) u104 104),Z2984,Z2984⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z4973 u76 76),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2140,(R Z5988 u68 68),Z2140,Z2140⟩,⟨(R (R Z3012 u106 106) u126 126),Z7026,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z4334,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1366 u28 28),(R Z5474 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6272 u83 83),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3249 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z483,Z4543,Z483,Z483⟩,⟨(R u92 Z1645 92),Z5653,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2509 49),(R Z6713 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z7387 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R Z4708 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z5786,Z1885,Z1885⟩,⟨(R u54 (R u22 Z2757 22) 54),(R (R Z6875 u68 68) u116 116),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩,⟨Z3697,(R (R Z7741 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1181 u83 83),(R Z5007 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z7055 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4384,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,Z5538,Z1464,Z1464⟩,⟨Z2329,(R (R Z6423 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3266 63),(R Z7243 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4580,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1736,Z5708,Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z6742 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R (R Z7468 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z748 79),(R Z4742 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u54 Z1932 54),(R Z5817 u106 106),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u63 Z2823 63),(R Z6904 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3735,Z7765,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1283,(R Z5027 u76 76),Z1283,Z1283⟩,⟨Z2236,(R (R Z6143 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u92 Z3107 92),(R Z7125 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z374 u24 24),Z4452,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1499,(R Z5558 u126 126),Z1499,Z1499⟩,⟨Z2362,Z6551,Z2362,Z2362⟩,⟨Z3318,(R Z7268 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),Z4628,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1788,(R Z5736 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,(R (R Z7612 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z793 79),Z4838,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,(R Z5843 u106 106),Z1989,Z1989⟩,⟨Z2912,(R Z6931 u83 83),Z2912,Z2912⟩,⟨Z3767,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4106 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1311 u28 28),(R Z5048 u76 76),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2253,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2253,Z2253⟩,⟨(R u127 Z3166 127),Z7162,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z7321 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z708 78),(R Z4662 u106 106),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1826,(R Z5760 u126 126),Z1826,Z1826⟩,⟨(R Z2669 u20 20),(R Z6844 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3644,Z7696,Z3644,Z3644⟩⟩,⟨⟨Z1023,(R Z4886 u106 106),Z1023,Z1023⟩,⟨Z2096,Z5869,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6993,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R Z7834 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4980 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2144,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2144,Z2144⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7035 u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4344 u106 106),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u92 Z1421 92),(R Z5490 u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6310,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4552 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2517 49),(R Z6720 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3496,(R (R Z7416 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4718 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1896,(R Z5795 u126 126),Z1896,Z1896⟩,⟨(R u54 (R u22 Z2768 22) 54),(R (R Z6882 u68 68) u116 116),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,⟨Z3706,(R (R Z7749 u40 40) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4008,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5012 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨(R u127 Z3063 127),(R Z7067 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4406,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,Z5542,Z1471,Z1471⟩,⟨Z2344,Z6499,Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z567,(R Z4588 u126 126),Z567,Z567⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨(R u113 Z2538 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3563,(R (R Z7473 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z752 79),(R Z4748 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u54 Z1943 54),(R Z5821 u106 106),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 Z2840 127),(R Z6909 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3745,(R (R Z7777 u40 40) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,(R Z4068 u76 76),Z88,Z88⟩,⟨Z1288,(R (R Z5035 u76 76) u126 126),Z1288,Z1288⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨(R Z3118 u116 116),Z7132,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4464,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1504,Z5564,Z1504,Z1504⟩,⟨(R Z2373 u14 14),Z6566,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨Z3325,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4636,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1797,Z5743,Z1797,Z1797⟩,⟨(R u49 Z2595 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3616,(R (R Z7617 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4856,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5848 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6943 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3774,Z7811,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z194,(R Z4114 u76 76),Z194,Z194⟩,⟨Z1321,(R (R Z5053 u76 76) u126 126),Z1321,Z1321⟩,⟨Z2257,(R Z6216 u82 82),Z2257,Z2257⟩,⟨Z3196,(R Z7167 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5583 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u40 40),(R (R Z6639 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3417,(R Z7352 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4670 u106 106) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1833,(R Z5771 u106 106),Z1833,Z1833⟩,⟨(R Z2673 u20 20),(R Z6855 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3656,Z7708,Z3656,Z3656⟩⟩,⟨⟨Z1049,(R Z4897 u126 126),Z1049,Z1049⟩,⟨Z2108,(R Z5890 u83 83),Z2108,Z2108⟩,⟨Z2968,Z6997,Z2968,Z2968⟩,⟨Z3843,(R Z7841 u116 116),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z4990 u76 76) u126 126),Z1148,Z1148⟩,⟨Z2148,(R Z6036 u82 82),Z2148,Z2148⟩,⟨(R u63 Z3023 63),(R Z7043 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z277,Z4356,Z277,Z277⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5521,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2304,(R (R Z6323 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3257 127),(R Z7218 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4562 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5673 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z7441 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z739 15),(R Z4726 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1918,(R Z5799 u106 106),Z1918,Z1918⟩,⟨(R u54 Z2774 54),Z6891,(R u54 Z2774 54),(R u54 Z2774 54)⟩,⟨Z3719,Z7754,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z5018 u76 76),Z1235,Z1235⟩,⟨Z2212,(R Z6104 u82 82),Z2212,Z2212⟩,⟨Z3082,Z7098,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),(R Z4420 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,(R Z5550 u126 126),Z1481,Z1481⟩,⟨Z2349,(R (R Z6508 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u63 Z3274 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z580,Z4604,Z580,Z580⟩,⟨Z1761,Z5722,Z1761,Z1761⟩,⟨(R u49 Z2543 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3577,(R Z7585 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z764 15),(R Z4812 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1959,(R Z5834 u126 126),Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R Z6913 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,Z7782,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1296,(R (R Z5039 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2245,(R Z6184 u82 82),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4476,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u22 Z1511 22),(R Z5568 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u78 Z2389 78),(R (R Z6603 u40 40) u104 104),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3352,(R Z7282 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R Z4646 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5748,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,Z7629,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4867 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,Z5853,Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6967,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3799,(R (R Z7822 u40 40) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4120 u76 76) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1333,(R Z5424 u106 106),Z1333,Z1333⟩,⟨Z2261,(R Z6236 u83 83),Z2261,Z2261⟩,⟨(R u63 Z3234 63),(R (R Z7175 u82 82) u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4526 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5587,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2479 u40 40),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3434,(R Z7361 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z716 78),Z4684,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1846,Z5776,Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z1071 u86 86),(R Z4903 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),Z5931,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,(R (R Z7009 u40 40) u104 104),Z2978,Z2978⟩,⟨Z3854,(R Z7850 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3970 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1158 88),(R Z5003 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2152,Z6058,Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R Z7048 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4366 u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5531 u126 126),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨(R u127 Z3261 127),(R Z7226 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4574,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1712,(R (R Z5692 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R Z7450 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z4737 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z5810 u126 126),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6898 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3725,Z7759,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1262,(R Z5023 u76 76),Z1262,Z1262⟩,⟨Z2219,Z6130,Z2219,Z2219⟩,⟨(R Z3095 u28 28),Z7106,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z349,Z4440,Z349,Z349⟩,⟨Z1494,Z5554,Z1494,Z1494⟩,⟨Z2354,(R (R Z6543 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u127 Z3299 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4618 u126 126),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1770,(R Z5732 u106 106),Z1770,Z1770⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3591,Z7596,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z768 15),Z4824,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5839 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u54 Z2860 54),(R Z6919 u83 83),(R u54 Z2860 54),(R u54 Z2860 54)⟩,⟨Z3762,(R Z7795 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4096 u76 76) u106 106),Z146,Z146⟩,⟨Z1306,(R Z5044 u76 76),Z1306,Z1306⟩,⟨Z2249,(R Z6196 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3162 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4486 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u78 Z1529 78),Z5573,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6614,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7289 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z704 78),(R Z4656 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1817,(R Z5752 u126 126),Z1817,Z1817⟩,⟨Z2652,(R Z6840 u68 68),Z2652,Z2652⟩,⟨Z3637,(R (R Z7690 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z935,(R Z4875 u126 126),Z935,Z935⟩,⟨(R Z2028 u104 104),(R Z5859 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4322,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z5436 u106 106),Z1356,Z1356⟩,⟨Z2273,(R Z6260 u83 83),Z2273,Z2273⟩,⟨(R u63 Z3241 63),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z463,Z4536,Z463,Z463⟩,⟨(R Z1629 u28 28),(R Z5616 u126 126),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2502 u104 104),Z6658,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3464,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u78 Z720 78),Z4696,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5782 u126 126),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6869 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,Z7729,Z3682,Z3682⟩⟩,⟨⟨(R u22 Z1081 22),(R (R Z4965 u76 76) u126 126),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2135,(R (R Z5964 u68 68) u82 82),Z2135,Z2135⟩,⟨Z2986,(R (R Z7018 u40 40) u104 104),Z2986,Z2986⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z4975 u76 76),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z2141,(R Z5992 u68 68),Z2141,Z2141⟩,⟨(R Z3013 u126 126),(R Z7028 u116 116),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1370 92),(R Z5481 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6276 u83 83),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),(R Z7196 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4544,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5656 u106 106),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2514 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R Z7391 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z727 15),Z4710,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z5787 u126 126),Z1886,Z1886⟩,⟨(R u54 Z2761 54),(R Z6877 u68 68),(R u54 Z2761 54),(R u54 Z2761 54)⟩,⟨Z3701,Z7743,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4002,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5008 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2157,(R (R Z6074 u40 40) u104 104),Z2157,Z2157⟩,⟨(R u127 Z3057 127),(R Z7058 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4396 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,Z5539,Z1465,Z1465⟩,⟨Z2340,Z6428,Z2340,Z2340⟩,⟨(R u63 Z3267 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4584,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1737,(R Z5710 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R Z7469 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z4745 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,(R Z5818 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R Z6906 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3737,(R Z7767 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4048 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1285,(R (R Z5028 u76 76) u126 126),Z1285,Z1285⟩,⟨Z2237,(R (R Z6144 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u92 Z3110 92),Z7127,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z375 u40 40),Z4456,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1500,(R Z5559 u106 106),Z1500,Z1500⟩,⟨Z2365,Z6552,Z2365,Z2365⟩,⟨Z3319,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),Z4630,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,(R (R Z5737 u106 106) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6809 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R (R Z7613 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z794 79),(R Z4848 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1993,(R Z5844 u106 106),Z1993,Z1993⟩,⟨(R u49 Z2917 49),Z6935,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3769,(R (R Z7802 u40 40) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4108 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 Z1315 92),(R (R Z5050 u76 76) u126 126),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2254,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2254,Z2254⟩,⟨(R Z3175 u126 126),Z7163,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5580 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6634 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z709 78),(R Z4663 u106 106),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1827,(R Z5767 u126 126),Z1827,Z1827⟩,⟨(R Z2670 u20 20),(R Z6847 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3645,(R (R Z7698 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u22 Z1025 22),(R Z4887 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2104,(R Z5870 u126 126),Z2104,Z2104⟩,⟨Z2961,(R (R Z6994 u40 40) u104 104),Z2961,Z2961⟩,⟨Z3830,Z7836,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z4985 u76 76),Z1129,Z1129⟩,⟨Z2145,(R Z6012 u68 68),Z2145,Z2145⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7037 u82 82) u83 83),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u22 Z263 22),Z4348,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5491 u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2295,Z6315,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7201 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4554,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5662 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6721 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,Z7419,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4720 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,(R Z5796 u106 106),Z1899,Z1899⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z6884 u82 82),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,⟨Z3710,(R (R Z7750 u40 40) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z3068,(R (R Z7075 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),Z4408,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1478,(R Z5544 u106 106),Z1478,Z1478⟩,⟨Z2345,Z6504,Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z7251 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z569,Z4592,Z569,Z569⟩,⟨Z1757,(R Z5716 u126 126),Z1757,Z1757⟩,⟨(R u113 Z2540 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,Z7485,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z4749 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u54 Z1944 54),(R (R Z5822 u106 106) u126 126),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u127 Z2841 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3746,(R (R Z7778 u40 40) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4072 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,(R (R Z5036 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3124,Z7133,Z3124,Z3124⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4466 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u22 Z1505 22),(R Z5565 u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2376,Z6568,Z2376,Z2376⟩,⟨Z3327,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4638,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1798,Z5745,Z1798,Z1798⟩,⟨(R u49 Z2596 49),(R Z6817 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3617,Z7618,Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4857,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R (R Z5849 u106 106) u126 126),Z2015,Z2015⟩,⟨(R u49 Z2929 49),Z6945,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3793,(R (R Z7818 u40 40) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4116 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1326 92),(R Z5054 u76 76),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2258,(R (R Z6222 u82 82) u116 116),Z2258,Z2258⟩,⟨(R u54 Z3197 54),Z7169,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5584,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2476 u40 40),(R (R Z6640 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3418,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4672 u106 106) u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1834,(R Z5772 u106 106),Z1834,Z1834⟩,⟨Z2700,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2700,Z2700⟩,⟨Z3660,(R (R Z7712 u40 40) u104 104),Z3660,Z3660⟩⟩,⟨⟨Z1063,(R Z4900 u126 126),Z1063,Z1063⟩,⟨Z2121,Z5895,Z2121,Z2121⟩,⟨Z2971,(R Z6998 u116 116),Z2971,Z2971⟩,⟨Z3847,(R Z7843 u116 116),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1150 u24 24),(R Z4991 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2149,(R Z6040 u83 83),Z2149,Z2149⟩,⟨(R u63 Z3024 63),(R Z7044 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u78 Z282 78),Z4358,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5525 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2312,Z6328,Z2312,Z2312⟩,⟨(R u127 Z3258 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4564 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6726 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,Z7443,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),(R Z4728 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,(R Z5800 u106 106),Z1919,Z1919⟩,⟨Z2806,(R (R Z6894 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3721,Z7755,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4024 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,(R Z5019 u76 76),Z1236,Z1236⟩,⟨Z2214,(R Z6108 u83 83),Z2214,Z2214⟩,⟨Z3085,(R (R Z7100 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),Z4424,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1482,Z5551,Z1482,Z1482⟩,⟨Z2350,Z6516,Z2350,Z2350⟩,⟨(R u127 Z3295 127),(R Z7256 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4608,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1762 u106 106),(R Z5724 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R (R Z6759 u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,Z7587,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z765 15),Z4820,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u127 Z2852 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,Z7786,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4086 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,(R (R Z5040 u76 76) u106 106),Z1297,Z1297⟩,⟨Z2246,(R Z6190 u82 82),Z2246,Z2246⟩,⟨(R u63 Z3128 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,Z4478,Z406,Z406⟩,⟨Z1513,(R Z5569 u106 106),Z1513,Z1513⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6604 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3355,(R Z7283 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z660 79),(R Z4648 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,(R Z5749 u126 126),Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z6834 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3632,(R Z7631 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u22 Z882 22),(R Z4869 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z2024 u104 104),(R Z5856 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6968 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3800,(R (R Z7823 u40 40) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4314,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1339 u82 82),Z5428,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2262,(R Z6244 u83 83),Z2262,Z2262⟩,⟨(R u63 Z3236 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z455,(R Z4528 u106 106),Z455,Z455⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨Z2492,(R (R Z6650 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3437,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z717 78),Z4688,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5777,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R (R Z7717 u40 40) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z4959 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),(R Z5956 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2979,Z7012,Z2979,Z2979⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3971 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1159 88),(R Z5004 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2153,Z6060,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z7049 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4368 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5532,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2318,Z6416,Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z7238 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4576,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1723,Z5698,Z1723,Z1723⟩,⟨(R u113 Z2531 113),(R Z6735 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R (R Z7454 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z745 79),(R Z4738 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R u63 Z2815 63),Z6900,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3726,(R Z7760 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1268,(R Z5024 u76 76),Z1268,Z1268⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨(R Z3096 u28 28),Z7118,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z353,(R Z4442 u106 106),Z353,Z353⟩,⟨Z1495,Z5555,Z1495,Z1495⟩,⟨Z2356,Z6548,Z2356,Z2356⟩,⟨(R u127 Z3300 127),(R Z7264 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z618,(R Z4620 u126 126),Z618,Z618⟩,⟨Z1771,(R Z5733 u106 106),Z1771,Z1771⟩,⟨(R u54 (R u49 Z2548 49) 54),(R (R Z6774 u68 68) u83 83),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3593,Z7600,Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4825 u126 126),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5840 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u54 Z2870 54),(R Z6921 u83 83),(R u54 Z2870 54),(R u54 Z2870 54)⟩,⟨Z3763,(R (R Z7797 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,(R Z4098 u76 76),Z152,Z152⟩,⟨Z1307,(R Z5045 u76 76),Z1307,Z1307⟩,⟨Z2250,(R Z6199 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3163 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4488 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u78 Z1532 78),Z5574,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R (R Z7291 u82 82) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z705 78),(R Z4658 u106 106),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1818,(R Z5754 u106 106),Z1818,Z1818⟩,⟨Z2655,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2655,Z2655⟩,⟨Z3639,Z7692,Z3639,Z3639⟩⟩,⟨⟨(R Z938 u20 20),(R Z4882 u126 126),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z5860,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6987,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R (R Z7829 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4326,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1361,(R Z5457 u106 106),Z1361,Z1361⟩,⟨Z2274,(R Z6264 u83 83),Z2274,Z2274⟩,⟨(R u63 Z3244 63),(R (R Z7187 u82 82) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z475,Z4538,Z475,Z475⟩,⟨(R Z1630 u24 24),(R Z5634 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2503,Z6674,Z2503,Z2503⟩,⟨Z3465,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z721 78),Z4700,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5783,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6870 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R (R Z7734 u40 40) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u22 Z1082 22),(R Z4970 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2137,(R (R Z5968 u68 68) u83 83),Z2137,Z2137⟩,⟨Z2987,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2987,Z2987⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24765 ok24765)
