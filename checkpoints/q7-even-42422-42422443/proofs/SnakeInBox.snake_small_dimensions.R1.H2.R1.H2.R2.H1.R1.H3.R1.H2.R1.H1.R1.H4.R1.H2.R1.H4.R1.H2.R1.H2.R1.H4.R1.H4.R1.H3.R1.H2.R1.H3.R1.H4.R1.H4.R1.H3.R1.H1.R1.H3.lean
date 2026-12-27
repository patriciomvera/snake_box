import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s14416 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 846777889042399240) (lf 155655) (lf 155655)) (lf 1071978770998050958) (lf 3277077) (lf 837755296893321244)) (node (node (lf 12349284502) (lf 990907372917112852) (lf 12349284502) (lf 12349284502)) (lf 123709890977949) (lf 3490139) (lf 1135030259721961518)) (node (node (lf 15503646887) (lf 990895278289256508) (lf 15503646887) (lf 15503646887)) (lf 62129856946281) (lf 702645106632753168) (lf 9150593984532266614870)) (node (lf 136901614297241) (lf 14020102025499227553852) (lf 837753097467314200) (lf 12818645028))) (node (node (node (lf 1140957195) (lf 120952453234700) (lf 1140957195) (lf 1140957195)) (lf 103366625961301253300994070) (lf 3326245) (lf 8265105201110486532124)) (node (node (lf 85837127537679366701088780) (lf 97862440861732) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12987084341976450695256) (lf 3342697) (lf 1135009369000722484)) (node (lf 1466419) (lf 16913465586) (lf 927827290380009488) (lf 12818366472)) (node (lf 35738222026781) (lf 1056863) (lf 1116976278525083672) (lf 103360468926524))) (node (node (node (lf 5570256915) (lf 120953259130892) (lf 5570256915) (lf 5570256915)) (lf 66526963769369) (lf 3424565) (lf 123151745187886)) (node (node (lf 1319067) (lf 129749620408356) (lf 1319067) (lf 1319067)) (lf 7315693605) (lf 3375485) (lf 1008926169741606964)) (node (lf 33538930286629) (lf 16577880247) (lf 4295393296) (lf 6375915532)) (node (lf 516155) (lf 1958079) (lf 9150512885654113337368) (lf 6980100184))) (node (node (node (lf 5838921751) (lf 97861232902164) (lf 5838921751) (lf 5838921751)) (lf 8389369947) (lf 3293511) (lf 113254932676654)) (node (node (lf 6509830161) (lf 828760192669122610) (lf 6509830161) (lf 6509830161)) (lf 15772246187) (lf 85766403686428) (lf 981886979388473402)) (node (lf 9076653869361651826838) (lf 8389615707) (lf 138546787123216) (lf 12818513940)) (node (lf 12027736546106338197510) (lf 3187075) (lf 1116978477548290076) (lf 129749619998728)))) (node (node (node (node (lf 4764803079) (lf 990893079265738760) (lf 4764803079) (lf 4764803079)) (lf 6107619411) (lf 3391773) (lf 837755300114546716)) (node (node (lf 1946378259) (lf 129749620555796) (lf 1946378259) (lf 1946378259)) (lf 1135030266232520860) (lf 3440993) (lf 100059853537332)) (node (node (lf 1400875) (lf 111057654333510) (lf 1400875) (lf 1400875)) (lf 8255332403) (lf 837753097467133968) (lf 1117015860944175200)) (node (lf 33539064422427) (lf 14020102025498287898684) (lf 981868287690653720) (lf 105014501376038))) (node (node (node (lf 3154255887) (lf 4697915404) (lf 3154255887) (lf 3154255887)) (lf 122060220809366) (lf 3309863) (lf 981870488190664732)) (node (node (lf 85837127663781805736230924) (lf 101160975794212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12987084341976450662432) (lf 3457393) (lf 123151745286196)) (node (lf 133603213631667) (lf 2023543) (lf 3490037776) (lf 12818513928)) (node (lf 68723570860061) (lf 974959) (lf 819738702581776408) (lf 115461539381318))) (node (node (node (lf 1946329107) (lf 103358119837716) (lf 1946329107) (lf 1946329107)) (lf 104576584825608357357961242) (lf 3359035) (lf 100059853537326)) (node (node (lf 1269911) (lf 115455700910116) (lf 1269911) (lf 1269911)) (lf 6912794663) (lf 3506557) (lf 1117015860944044084)) (node (lf 11363464596172608782356) (lf 2039929) (lf 123151745187856) (lf 6376062988)) (node (lf 1564855) (lf 8658067553) (lf 1008889886931681304) (lf 2416017416))) (node (node (node (lf 1253401) (lf 101159767834644) (lf 1253401) (lf 1253401)) (lf 68725718605853) (lf 3408207) (lf 7516717102)) (node (node (lf 15100813465) (lf 846774593460338738) (lf 15100813465) (lf 15100813465)) (lf 68727060930661) (lf 4496719918) (lf 1135009369000771642)) (node (lf 31339772813337) (lf 16980599019) (lf 1117015860944044048) (lf 6980100116)) (node (lf 128657491869899) (lf 3482023) (lf 85766202359836) (lf 115454224138248)))) (node (node (node (node (lf 145136608681990) (lf 945859281344233480) (lf 145136608681990) (lf 145136608681990)) (lf 16242131155) (lf 3359007) (lf 981870486714056732)) (node (node (lf 12550643867) (lf 91264163037220) (lf 12550643867) (lf 12550643867)) (lf 778331) (lf 3539297) (lf 1116992771199516724)) (node (lf 1548459) (lf 1990867) (lf 981868287690473488) (lf 6375505928)) (node (lf 94905178124558541550665754) (lf 17249050861) (lf 1134990677302951960) (lf 105014769680426))) (node (node (node (lf 18143082815497) (lf 129749620129804) (lf 18143082815497) (lf 18143082815497)) (lf 8120901719) (lf 3260715) (lf 9298167905236374257692)) (node (node (lf 120958896808090) (lf 909830483788398628) (lf 120958896808090) (lf 120958896808090)) (lf 876611) (lf 3252619) (lf 963883575726948404)) (node (lf 16241868979) (lf 7986896951) (lf 113254932529168) (lf 6980100104)) (node (lf 68723570810909) (lf 2105591) (lf 9297996766251510611992) (lf 120952655151174))) (node (node (node (lf 3557007381) (lf 6979616788) (lf 3557007381) (lf 3557007381)) (lf 9224371956933029675210) (lf 3408193) (lf 1135007169977434158)) (node (node (lf 2214830105) (lf 6936777503711955402790) (lf 2214830105) (lf 2214830105)) (lf 7315742763) (lf 3539327) (lf 1135043453861691444)) (node (lf 65424767508519) (lf 13872528070710259417176) (lf 100059853537296) (lf 6375637012)) (node (lf 11806492703664705601568) (lf 8658034753) (lf 85765397004316) (lf 2416082952))) (node (node (node (lf 48932092846101) (lf 103361072824340) (lf 48932092846101) (lf 48932092846101)) (lf 8389402717) (lf 3424597) (lf 1135020364117164078)) (node (node (lf 417827) (lf 101160975908920) (lf 417827) (lf 417827)) (lf 16913375466) (lf 123151745310766) (lf 981902372551442496)) (node (lf 66524279136281) (lf 16846315707) (lf 6862891440528599253016) (lf 105015306240036)) (node (lf 6241738765) (lf 3293449) (lf 1008892084880834588) (lf 129749620129800)))) (node (node (node (node (lf 2885787659) (lf 1062952873400696840) (lf 2885787659) (lf 2885787659)) (lf 186923151458324) (lf 3178789) (lf 1134992876326354972)) (node (node (lf 33537051025421) (lf 828755793682972708) (lf 33537051025421) (lf 33537051025421)) (lf 1827035) (lf 3309923) (lf 981886979388424244)) (node (lf 11142112669538808283150) (lf 16846315699) (lf 1134990677302771728) (lf 105014769303560)) (node (lf 9224227824150619963546) (lf 16980484285) (lf 927825091356950552) (lf 105015306551346))) (node (node (node (lf 1224996691971768328) (lf 990895278289027084) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 66526426882073) (lf 3506479) (lf 4295393326)) (node (node (lf 221207) (lf 103361072824356) (lf 221207) (lf 221207)) (lf 1990891) (lf 3506553) (lf 1135020364117164084)) (node (lf 31339638579221) (lf 16712130791) (lf 136347495284752) (lf 12818087948)) (node (lf 139100906021021) (lf 2056431) (lf 1008889885857677336) (lf 990907373118521426))) (node (node (node (lf 1677910023) (lf 91264163037204) (lf 1677910023) (lf 1677910023)) (lf 1810525) (lf 3522881) (lf 1008908577555300398)) (node (node (lf 2214797329) (lf 909818391173873702) (lf 2214797329) (lf 2214797329)) (lf 15906726091) (lf 83567380430872) (lf 1135007169977516086)) (node (lf 93696104730989123407855638) (lf 16712130745) (lf 119852807749648) (lf 12818366484)) (node (lf 680003) (lf 17249050873) (lf 927827290380156956) (lf 103358119706632))) (node (node (node (lf 84628054252200188107210760) (lf 945866977925742612) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 761885) (lf 3490135) (lf 119854284357678)) (node (node (lf 1315106070263537698) (lf 1062950674377670712) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 7449731119) (lf 136347495456820) (lf 136347495825472)) (node (lf 66524816023577) (lf 2072701) (lf 8043483061248158040088) (lf 115455096930340)) (node (lf 1695823) (lf 3440913) (lf 6863008536317934354460) (lf 97861232902152))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 909828284765110280) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1843407) (lf 3424537) (lf 7600896313666168111132)) (node (node (lf 101165808427158) (lf 115455700910100) (lf 101165808427158) (lf 101165808427158)) (lf 139103053766813) (lf 3318163) (lf 136347495825454)) (node (node (lf 15436529831) (lf 103361073053756) (lf 15436529831) (lf 15436529831)) (lf 70926084186217) (lf 83565970915344) (lf 9298167937122211463254)) (node (lf 16711622809) (lf 14020102025499227422780) (lf 83567179055128) (lf 129755190755364))) (node (node (node (lf 1946296333) (lf 6979485708) (lf 1946296333) (lf 1946296333)) (lf 103367511432038939215151126) (lf 3162407) (lf 963856089681149980)) (node (node (lf 85837127663781805736280084) (lf 1062947375842476068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12986944728738600517664) (lf 3285391) (lf 113254932676660)) (node (lf 32439284441139) (lf 2031858) (lf 981870486713761808) (lf 6375915528)) (node (lf 68723839311931) (lf 1007735) (lf 1134990677303001112) (lf 105015977639996))) (node (node (node (lf 5570453523) (lf 129749620686860) (lf 5570453523) (lf 5570453523)) (lf 12691900407449987498008) (lf 3359031) (lf 7516618798)) (node (node (lf 1319063) (lf 111056580591652) (lf 1319063) (lf 1319063)) (lf 1892455) (lf 3391869) (lf 119854284357684)) (node (lf 33538930286613) (lf 16577781975) (lf 113254932578320) (lf 111063492804620)) (node (lf 516151) (lf 9445859000902036996286) (lf 8265105198911463276568) (lf 129755190755416))) (node (node (node (lf 12282175639) (lf 97862440861716) (lf 12282175639) (lf 12282175639)) (lf 6241869853) (lf 3342663) (lf 117653516058670)) (node (node (lf 6510092321) (lf 828760193877082162) (lf 6510092321) (lf 6510092321)) (lf 9224444023324234301610) (lf 85769423446044) (lf 1008908577555349562)) (node (lf 9076653868811560468630) (lf 8389615675) (lf 981897974504865808) (lf 6376062996)) (node (lf 12027736550504384708614) (lf 3195139) (lf 1134992876326207516) (lf 101158828146696)))) (node (node (node (node (lf 4765048839) (lf 1062950674377408520) (lf 4765048839) (lf 4765048839)) (lf 7718264915) (lf 3473693) (lf 9297996768450533867548)) (node (node (lf 3959660571) (lf 120953259130900) (lf 3959660571) (lf 3959660571)) (lf 138553297944732) (lf 3473761) (lf 981884780365135924)) (node (node (lf 10994736881380117200906) (lf 111057654448202) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7718199347) (lf 83567178874896) (lf 12817891336)) (node (lf 67624059232299) (lf 16980599021) (lf 1008889885857529880) (lf 105014769532970))) (node (node (node (lf 5301739535) (lf 5905874956) (lf 5301739535) (lf 5301739535)) (lf 1108007568553951382) (lf 3162411) (lf 9298140883638609985564)) (node (node (lf 103364831715482) (lf 101162049536036) (lf 103364831715482) (lf 103364831715482)) (lf 15101304993) (lf 3482023) (lf 7516717108)) (node (lf 12483739827) (lf 8121147479) (lf 100059182383120) (lf 6376062984)) (node (lf 35738221977629) (lf 909407) (lf 9150404799263056248856) (lf 115455096930374))) (node (node (node (lf 29139004497941) (lf 111055640756244) (lf 29139004497941) (lf 29139004497941)) (lf 104576584825608357357895706) (lf 3277117) (lf 1008906378532012078)) (node (node (lf 1269903) (lf 120952453791780) (lf 1269903) (lf 1269903)) (lf 135255904018598) (lf 3359103) (lf 1135030259721961524)) (node (lf 11363464596172608667668) (lf 66528440295513) (lf 7516618768) (lf 12818645004)) (node (lf 11806208975238779568160) (lf 8658067521) (lf 9150593950447406153752) (lf 101158827950088))) (node (node (node (lf 31337759301641) (lf 101162049536020) (lf 31337759301641) (lf 31337759301641)) (lf 794717) (lf 3457359) (lf 136347495432238)) (node (node (lf 303139) (lf 945853785262669874) (lf 303139) (lf 303139)) (lf 7584194661) (lf 4295344163) (lf 963872582355566650)) (node (lf 66524279136309) (lf 16980599003) (lf 702645107840745496) (lf 129749620613140)) (node (lf 14631420107) (lf 3383707) (lf 927827290380206108) (lf 5905874952)))) (node (node (node (node (lf 145137145552902) (lf 103359999082504) (lf 145137145552902) (lf 145137145552902)) (lf 5973368853) (lf 3473695) (lf 1008892084880932892)) (node (node (lf 14698127515) (lf 91265370996772) (lf 14698127515) (lf 14698127515)) (lf 778327) (lf 3162467) (lf 1135007169977434164)) (node (lf 1941675) (lf 1990835) (lf 1008889885857349648) (lf 12818087944)) (node (lf 7010609527555859234970) (lf 17249050845) (lf 819738698689445912) (lf 105015306403890))) (node (node (node (lf 1224988445433233416) (lf 990889780730806284) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 5973401625) (lf 3309867) (lf 1116978477548830748)) (node (node (lf 120958896832669) (lf 945859281344233508) (lf 120958896832669) (lf 120958896832669)) (lf 106994141370981130044981282) (lf 3375481) (lf 981897974504865844)) (node (lf 133053390700723) (lf 7986798679) (lf 119852807602192) (lf 129749620613128)) (node (lf 11658900734477227950108) (lf 2105583) (lf 927825091357048856) (lf 12818645062))) (node (node (node (lf 10182836931263069331474) (lf 129749620129812) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 9224371956933029675162) (lf 3440961) (lf 102258876825646)) (node (node (lf 2214830097) (lf 801731997835083814) (lf 2214830097) (lf 2214830097)) (lf 7181262891) (lf 702645107102547992) (lf 1008906378532094006)) (node (lf 65424767508503) (lf 13872528070710259417144) (lf 102258876825616) (lf 105014500835348)) (node (lf 11806492703664705568800) (lf 8657969249) (lf 819740897712652316) (lf 91262015406088))) (node (node (node (lf 48932092846089) (lf 1062952873400696852) (lf 48932092846089) (lf 48932092846089)) (lf 6510321693) (lf 3359063) (lf 1008923970718318638)) (node (node (lf 160532187619362) (lf 909828286778523704) (lf 160532187619362) (lf 160532187619362)) (lf 1957999) (lf 4295393315) (lf 1008923970718318656)) (node (lf 35737953542169) (lf 16846250203) (lf 702645109048705048) (lf 12818366500)) (node (lf 7315480589) (lf 3326217) (lf 85769423585308) (lf 801731996492808200)))) (node (node (node (node (lf 5033271307) (lf 111057654333448) (lf 5033271307) (lf 5033271307)) (lf 1761367) (lf 3195173) (lf 8265069172313467502620)) (node (node (lf 33537050976269) (lf 93465468026916) (lf 33537050976269) (lf 33537050976269)) (lf 1827031) (lf 3178857) (lf 1008908577555300404)) (node (lf 11142328850567594852390) (lf 16309182643) (lf 85764994203664) (lf 105015306240008)) (node (lf 9224227823600260169882) (lf 16980353213) (lf 981868287690702872) (lf 97862910935090))) (node (node (node (lf 3422724115) (lf 120952453644300) (lf 3422724115) (lf 3422724115)) (lf 8120967257) (lf 3522863) (lf 113254932578350)) (node (node (lf 221199) (lf 1062952873400696868) (lf 221199) (lf 221199)) (lf 16242262246) (lf 3539321) (lf 981902372551442484)) (node (lf 33538661834789) (lf 16712130775) (lf 138546786975760) (lf 105014769303564)) (node (lf 16980091037) (lf 2056383) (lf 83570400428056) (lf 120959097602136))) (node (node (node (lf 3691192343) (lf 91265370996756) (lf 3691192343) (lf 3691192343)) (lf 6510321755) (lf 3547567) (lf 102262098051118)) (node (node (lf 4362346521) (lf 990883183661350950) (lf 4362346521) (lf 4362346521)) (lf 16040943819) (lf 83567178965016) (lf 1116992771199991862)) (node (lf 93696104730989123407757334) (lf 17249018041) (lf 123151745286160) (lf 6375915540)) (node (lf 56630687948871) (lf 17249050849) (lf 981870486713909276) (lf 4697784328))) (node (node (node (lf 101165808427158) (lf 111056580591636) (lf 101165808427158) (lf 101165808427158)) (lf 8389369885) (lf 3277145) (lf 1135026961187029038)) (node (node (lf 1368103) (lf 990895278289109052) (lf 1368103) (lf 1368103)) (lf 16040943823) (lf 138546787024931) (lf 8043744299713359953998)) (node (lf 11511308765289750364184) (lf 68727732019293) (lf 8264843990133075312664) (lf 12818513956)) (node (lf 12322920488879339945998) (lf 3457297) (lf 819740898383806492) (lf 945853783786012680))))) (node (node (node (node (node (lf 1543577607) (lf 945857082320945160) (lf 1543577607) (lf 1543577607)) (lf 1835214) (lf 3490073) (lf 7896044218846057807900)) (node (node (lf 12349341849) (lf 120952453791764) (lf 12349341849) (lf 12349341849)) (lf 139103322218653) (lf 3375457) (lf 138546787516462)) (node (node (lf 1515687) (lf 990895279094595644) (lf 1515687) (lf 1515687)) (lf 1657395039200723052) (lf 83566373568528) (lf 1117010363386036310)) (node (lf 136351858475160) (lf 114852675792889672121417788) (lf 927825091356901400) (lf 860285396503117862))) (node (node (node (lf 1140973579) (lf 101158828146700) (lf 1140973579) (lf 1140973579)) (lf 103367511432038939215052822) (lf 3211559) (lf 9150548916650155622428)) (node (node (lf 85837127663781805736280076) (lf 846777889042399268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106390194929471084095537184) (lf 3375473) (lf 117653516058676)) (node (lf 30240126951443) (lf 2064626) (lf 1008892084880637968) (lf 111063492804616)) (node (lf 33539064504349) (lf 1007727) (lf 819738699360550936) (lf 103360469073980))) (node (node (node (lf 1677893651) (lf 97859890610196) (lf 1677893651) (lf 1677893651)) (lf 1794139) (lf 3424567) (lf 136347495333934)) (node (node (lf 1319055) (lf 111057654333476) (lf 1319055) (lf 1319055)) (lf 7047274567) (lf 3416479) (lf 1117012562409111604)) (node (lf 31339638464533) (lf 16577781943) (lf 117653515960336) (lf 115461539381260)) (node (lf 516143) (lf 8658067577) (lf 963853890657894424) (lf 120953259155548))) (node (node (node (lf 14429659287) (lf 97863514603540) (lf 14429659287) (lf 14429659287)) (lf 8389369947) (lf 3457357) (lf 119852807749678)) (node (node (lf 10805813401) (lf 828760194950823986) (lf 10805813401) (lf 10805813401)) (lf 1941613) (lf 85769423708188) (lf 102262098100282)) (node (lf 1515577) (lf 8255135803) (lf 1008923970718318608) (lf 120952655151124)) (node (lf 1663051) (lf 3219847) (lf 819740897712701468) (lf 103358119837704)))) (node (node (node (node (lf 13745036271623) (lf 103358791122952) (lf 13745036271623) (lf 13745036271623)) (lf 133055538446547) (lf 3490077) (lf 927827290380304412)) (node (node (lf 6107144219) (lf 129749620686868) (lf 6107144219) (lf 6107144219)) (lf 138553499295900) (lf 3490145) (lf 1008906378532012084)) (node (node (lf 15772115115) (lf 120953259130968) (lf 15772115115) (lf 15772115115)) (lf 2023667) (lf 927825091356721168) (lf 6375440392)) (node (lf 32439015923739) (lf 16980599005) (lf 83570400280600) (lf 909832139498405930))) (node (node (node (lf 5301985295) (lf 120952453365772) (lf 5301985295) (lf 5301985295)) (lf 135254830145686) (lf 3195179) (lf 1008892085954936860)) (node (node (lf 120957017759898) (lf 1062950674377408548) (lf 120957017759898) (lf 120957017759898)) (lf 1153045214564941984) (lf 3506545) (lf 136347495432244)) (node (lf 133053390700723) (lf 8121147447) (lf 102258474074128) (lf 120952655151112)) (node (lf 68723839311925) (lf 115457138689183988937637950) (lf 837753097870065688) (lf 12818513990))) (node (node (node (lf 1946361877) (lf 5905874964) (lf 1946361877) (lf 1946361877)) (lf 121510733439179) (lf 3350935) (lf 100063074762798)) (node (node (lf 1564827) (lf 6980042788) (lf 1564827) (lf 1564827)) (lf 1621357445551800420) (lf 3383707) (lf 136347495825460)) (node (lf 1499191) (lf 66528440295481) (lf 136347495333904) (lf 6980100108)) (node (lf 11806492703664705601592) (lf 8658034801) (lf 1116976278525575192) (lf 103358119641096))) (node (node (node (lf 31337759285257) (lf 103358791122964) (lf 31337759285257) (lf 31337759285257)) (lf 8389402717) (lf 3490127) (lf 138546787123246)) (node (node (lf 319523) (lf 990889780731117618) (lf 319523) (lf 319523)) (lf 8389533805) (lf 4496818222) (lf 963883575726948416)) (node (lf 35737953558553) (lf 16980598971) (lf 702645108243398680) (lf 105014500835364)) (node (lf 15705161931) (lf 3178761) (lf 963856087936040988) (lf 120952453365768)))) (node (node (node (node (lf 145137145610249) (lf 990895278289027080) (lf 145137145610249) (lf 145137145610249)) (lf 6241853461) (lf 3490079) (lf 85769423683612)) (node (node (lf 14698373275) (lf 990883183660941348) (lf 14698373275) (lf 14698373275)) (lf 778319) (lf 3195235) (lf 102258876825652)) (node (lf 1941693) (lf 16577880243) (lf 83570400100368) (lf 6375637000)) (node (lf 9224227824150620029098) (lf 17249050813) (lf 837753097467363352) (lf 909832140035276850))) (node (node (node (lf 1224996691971784716) (lf 101160975794188) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 66526963769431) (lf 3359023) (lf 100059182432302)) (node (node (lf 270363) (lf 103359999082532) (lf 270363) (lf 270363)) (lf 1925351) (lf 3424633) (lf 1008919572671742004)) (node (lf 33538930286643) (lf 7986667575) (lf 123151745138704) (lf 12817956876)) (node (lf 12685107357) (lf 2105535) (lf 963853888912883736) (lf 6980100166))) (node (node (node (lf 1237015) (lf 801731996492808212) (lf 1237015) (lf 1237015)) (lf 9224371956933029609626) (lf 3473729) (lf 927843783054671918)) (node (node (lf 4362346525) (lf 801731999043043366) (lf 4362346525) (lf 4362346525)) (lf 16040960235) (lf 702645109250031640) (lf 100063074844726)) (node (lf 30239992635415) (lf 13872528070710259286072) (lf 113254932676624) (lf 105014769303572)) (node (lf 581699) (lf 8657969217) (lf 837755296490569756) (lf 97859890479112))) (node (node (node (lf 84628054144109948558278664) (lf 120952453644308) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68725987057693) (lf 3408215) (lf 117655261069358)) (node (node (lf 160535408844834) (lf 990893079266000952) (lf 160535408844834) (lf 160535408844834)) (lf 7584211023) (lf 4496818228) (lf 1117015860944044096)) (node (lf 66524816023605) (lf 16846250171) (lf 7600761203478323494936) (lf 6375915556)) (node (lf 7315628045) (lf 3375377) (lf 1116978477548339228) (lf 846767993437601800)))) (node (node (node (node (lf 2885902347) (lf 120952453791752) (lf 2885902347) (lf 2885902347)) (lf 48934106587207) (lf 3260709) (lf 927827292662120476)) (node (node (lf 51129237020685) (lf 828760191729549348) (lf 51129237020685) (lf 51129237020685)) (lf 1827023) (lf 3211625) (lf 102262098051124)) (node (lf 11142328850567594852366) (lf 16980582643) (lf 85765396856848) (lf 97862910623752)) (node (lf 1548349) (lf 9445872513899808129212) (lf 1008889885857579032) (lf 105015306682418))) (node (node (node (lf 5570207763) (lf 6979895308) (lf 5570207763) (lf 5570207763)) (lf 6510288921) (lf 3227955) (lf 117653515960366)) (node (node (lf 188431) (lf 5906153508) (lf 188431) (lf 188431)) (lf 7315726437) (lf 3187075) (lf 1008923970718318644)) (node (lf 33538661834773) (lf 16712130743) (lf 100059182432272) (lf 105015306240012)) (node (lf 138551150198940) (lf 2023663) (lf 1116976278525181976) (lf 120952655151192))) (node (node (node (lf 5838675991) (lf 91266444738580) (lf 5838675991) (lf 5838675991)) (lf 6510321755) (lf 3162439) (lf 1116994970222805038)) (node (node (lf 6509830169) (lf 801734199140040746) (lf 6509830169) (lf 6509830169)) (lf 16040943787) (lf 83567380529176) (lf 927843783054721082)) (node (lf 101717107957927) (lf 140754200477880) (lf 7516717072) (lf 111063492804628)) (node (lf 12027736550504854511682) (lf 17249018081) (lf 1008892084880785436) (lf 115454224007176))) (node (node (node (lf 10738671766) (lf 111057654333460) (lf 10738671766) (lf 10738671766)) (lf 8389369885) (lf 3359067) (lf 123152819290158)) (node (node (lf 10847144907794593103878) (lf 103361072906300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16040911055) (lf 138546787147828) (lf 8265123247394833252438)) (node (lf 12416639129) (lf 68727732019261) (lf 702645112269930520) (lf 6376063012)) (node (lf 12322920488879339913230) (lf 3490065) (lf 7896026204447548293148) (lf 97862440861704))))) (node (node (node (node (node (lf 2617319431) (lf 101160975794184) (lf 2617319431) (lf 2617319431)) (lf 1728595) (lf 3375389) (lf 8264979100320919928860)) (node (node (lf 1269787) (lf 6980042772) (lf 1269787) (lf 1269787)) (lf 138553499295962) (lf 3408225) (lf 1135043453861691438)) (node (node (lf 1507494) (lf 1062952873401057340) (lf 1507494) (lf 1507494)) (lf 1657395039200723048) (lf 819738698689216528) (lf 9298167939321234718810)) (node (lf 1531963) (lf 14020088513050138345532) (lf 963853888912736280) (lf 105014501097510))) (node (node (node (lf 1140973575) (lf 103358119837708) (lf 1140973575) (lf 1140973575)) (lf 135254830145746) (lf 3227943) (lf 8265123215508996046876)) (node (node (lf 85837127663780156267462668) (lf 101159767834660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12987084341976450695200) (lf 3408241) (lf 119852807749684)) (node (lf 92487031319405306755432466) (lf 2064632) (lf 1134992876326060048) (lf 115461539381256)) (node (lf 68723570860085) (lf 1007711) (lf 8264961083723387158552) (lf 111063492804678))) (node (node (node (lf 29139004465171) (lf 101158828146708) (lf 29139004465171) (lf 29139004465171)) (lf 104575551798932480008470554) (lf 3178809) (lf 138546787024942)) (node (node (lf 1564833) (lf 990907372917112868) (lf 1564833) (lf 1564833)) (lf 7047274535) (lf 3473789) (lf 123152819290164)) (node (lf 33538661720085) (lf 16577650871) (lf 119852807651344) (lf 12818513932)) (node (lf 1564859) (lf 8658067569) (lf 9150548914451132366872) (lf 129755190755432))) (node (node (node (lf 14429905047) (lf 846777889042399252) (lf 14429905047) (lf 14429905047)) (lf 6241869853) (lf 3359055) (lf 123151745286190)) (node (node (lf 15100813469) (lf 846774592386596914) (lf 15100813469) (lf 15100813469)) (lf 68727060930667) (lf 3490037795) (lf 1116994970222854202)) (node (lf 35737953558581) (lf 16980599027) (lf 1117010363385823248) (lf 12818645012)) (node (lf 6107553867) (lf 3293443) (lf 837755296490618908) (lf 111055640756232)))) (node (node (node (node (lf 1188963496839159814) (lf 909830483788398600) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 16242098387) (lf 3522845) (lf 963856087936139292)) (node (node (lf 6107389979) (lf 846767993437601828) (lf 6107389979) (lf 6107389979)) (lf 794719) (lf 3514795) (lf 100063074762804)) (node (lf 15704998059) (lf 2056435) (lf 963853888912556048) (lf 12817956872)) (node (lf 67623924949035) (lf 16980598973) (lf 1116976278525034520) (lf 945860936517435434))) (node (node (node (lf 9346855575561) (lf 6979616780) (lf 9346855575561) (lf 9346855575561)) (lf 6510288983) (lf 3244331) (lf 9150593952646429409308)) (node (node (lf 990895282853224602) (lf 103358791122980) (lf 990895282853224602) (lf 990895282853224602)) (lf 827459) (lf 3539313) (lf 138546787123252)) (node (lf 16241836211) (lf 7986896983) (lf 4295344144) (lf 12818645000)) (node (lf 68723839311901) (lf 2105595) (lf 837753101091291160) (lf 6376063046))) (node (node (node (lf 3556974613) (lf 120952453365780) (lf 3556974613) (lf 3556974613)) (lf 121510733439131) (lf 3375425) (lf 1116992771199516718)) (node (node (lf 1564823) (lf 129749620555812) (lf 1564823) (lf 1564823)) (lf 1621361843598311524) (lf 3506559) (lf 138546787516468)) (node (lf 31339772698647) (lf 66527500640313) (lf 138546787024912) (lf 12818087956)) (node (lf 96718788228421268288241696) (lf 8658034785) (lf 1134990677303492632) (lf 6979420168))) (node (node (node (lf 48929945329673) (lf 103359999082516) (lf 48929945329673) (lf 48929945329673)) (lf 6510321693) (lf 3539279) (lf 1008919572671741998)) (node (node (lf 352291) (lf 97863514914866) (lf 352291) (lf 352291)) (lf 16980484331) (lf 123151745138723) (lf 1117005965339246656)) (node (lf 66524816023607) (lf 16846315739) (lf 6715317487938654404632) (lf 105014769303588)) (node (lf 15705260235) (lf 3211529) (lf 981870486713958428) (lf 6979616776)))) (node (node (node (node (lf 1812045835) (lf 103361072824328) (lf 1812045835) (lf 1812045835)) (lf 1531274456747098132) (lf 3522847) (lf 1116978477548437532)) (node (node (lf 1286173) (lf 91266444738596) (lf 1286173) (lf 1286173)) (lf 1843423) (lf 3228003) (lf 963872580610506804)) (node (lf 15839232170) (lf 16846315731) (lf 1116976278524854288) (lf 105014500835336)) (node (lf 9224227824150620029082) (lf 16980484317) (lf 83567179104280) (lf 945860937054306354))) (node (node (node (lf 1224996691971784712) (lf 103359999082508) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 53332287348761) (lf 3457327) (lf 102258474123310)) (node (node (lf 270351) (lf 990895278289027108) (lf 270351) (lf 270351)) (lf 1990887) (lf 3449251) (lf 113257214492724)) (node (lf 31339638579237) (lf 16712130803) (lf 7516569616) (lf 6375505932)) (node (lf 16980091067) (lf 2056439) (lf 981868287690801176) (lf 111063492919370))) (node (node (node (lf 1677910035) (lf 846767993437601812) (lf 1677910035) (lf 1677910035)) (lf 9224371956382669815962) (lf 3506497) (lf 981886979388424238)) (node (node (lf 6509830173) (lf 801732000116785190) (lf 6509830173) (lf 6509830173)) (lf 16846266603) (lf 83566373658648) (lf 1116992771199598646)) (node (lf 65424633258023) (lf 113643749955258445145505848) (lf 117653516058640) (lf 105015306240020)) (node (lf 614467) (lf 8657838145) (lf 85766202310684) (lf 101158828015624))) (node (node (node (lf 84628054252200188107210772) (lf 6979895316) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1024093) (lf 3424599) (lf 1117010363385823278)) (node (node (lf 1315106070263537698) (lf 101162049798200) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 7584210991) (lf 136347495333923) (lf 1135030259721961536)) (node (lf 66524279119897) (lf 16846119099) (lf 7895909108658213191704) (lf 111063492804644)) (node (lf 182526178721866) (lf 3408145) (lf 1134992876326256668) (lf 846774590507466760)))) (node (node (node (node (lf 5033517067) (lf 2416082956) (lf 5033517067) (lf 5033517067)) (lf 65426781003847) (lf 3309861) (lf 8043744272225569259548)) (node (node (lf 85835946946058649289785356) (lf 846774590507466788) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1843297) (lf 3309929) (lf 1116994970222805044)) (node (lf 11142328850567594819598) (lf 16913465586) (lf 85766202163216) (lf 103360468844552)) (node (lf 35738222026805) (lf 1056891) (lf 83570400329752) (lf 101160975851576))) (node (node (node (lf 3422773267) (lf 6980042764) (lf 3422773267) (lf 3422773267)) (lf 8120901657) (lf 3375413) (lf 119852807651374)) (node (node (lf 86441664369572614215221262) (lf 120952453644324) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7047258149) (lf 3219847) (lf 117655261069364)) (node (lf 29140480991253) (lf 16577880279) (lf 102258474123280) (lf 12818366476)) (node (lf 532543) (lf 2023615) (lf 1134990677303099416) (lf 12818645080))) (node (node (node (lf 3691175955) (lf 93465468026900) (lf 3691175955) (lf 3691175955)) (lf 761947) (lf 3260743) (lf 1135009369000722478)) (node (node (lf 4362346513) (lf 6936804531906789441586) (lf 4362346513) (lf 4362346513)) (lf 16846250187) (lf 85765396914204) (lf 963872580610555962)) (node (lf 9076653869361651925142) (lf 2056315) (lf 136347495432208) (lf 115461539381268)) (node (lf 12027664488512300269574) (lf 3162371) (lf 85769423536156) (lf 5905743880))) (node (node (node (lf 101165808427158) (lf 1062960569982205972) (lf 101165808427158) (lf 101165808427158)) (lf 139103322218715) (lf 3391835) (lf 1117015860944044078)) (node (node (lf 10847144912192639614982) (lf 909830484728037436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 131407344877774) (lf 1008923970718318659) (lf 1008923971792142422)) (node (lf 16711622839) (lf 14020102025499227553884) (lf 83566373748760) (lf 120952655151140)) (node (lf 16040714443) (lf 3522833) (lf 9297978754052024352796) (lf 1062947375842476040))))))
set_option maxRecDepth 524288 in
private def p14416 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e6154897500f12636366898d0a99267e17b899e931b17d4069819d0d5a263422b83fd081a008c13c8934933f0f544cf49a781762682125c36503ce092a4d2c0d504ea260a4d1c37704ad1a460b0869093030bd44c049a183a2261c01a499f931a267625783048817102c01a499b811e092a4ccc06302c124d649a80a4932f0f2c0e84255812609524cac2f503f5264e046826913230d84125498f83a2114422a849909460c141d282770709263606a898b87aa07424c4c30d0645261e1fe8456930b0f5c0e8498387ae074449782a6930300ac0fd497f8b5600da4bec4a3060d259e1b58254895f1164257495392720aa2202c40508ad09261048248927f0a9c49cc48d095924ce23383f4881716ac20549318932121a48ac97b0dae00da487c05d00ed134604986c4899f0f9c242441580061052266c91512f5132e05f8494898b00d418283ff095d130e18d8130897b12641c44187838e061a20ec28f08390fa612e83e8896f035c49c435f879e0d7a255c1bf126112a61488966891f07144a94483837e24fa240c291126503de07580f681e703ac07941d3837e074a08ec1c50239042e077810a87d7037c1f542a7851e0a9a0eec1d503b9078e0ea81e282b7070c0ad40ff81da03fa07ec0ed01f9047e0e2811e8233071408c411b838a046a093c0f1024d116e0df890e839f06fc0e741cd837e07320e5c1bf0395077e0ea81de83c307540f042478522091a125c291049507ee14a81fa8823116c208445988b6116221dc45b08750ffe22d83fe817f123c05f440d891e1032236c48f08d91136247848087fb123c1fe4405891e1012210c44d08410fce22683f28007120c00144a3895612a2235c4ab08d510de255843688e312dc2384441896e110223bc4b708ed126626284c288ff131423f4493899a124a1f3c4cd07cd11f6266847c88e713342394467899a119a224c4cd0891110e266844288f7128c23d444b8946112a20bc4bd082d0f7e25e83de875b13441d64495899e0eb2249c4cb07590ace24a82b2882f124c159441589320aca05fc415017d104e20980be8823105c05f43e7882202fa001c3e700050f8e1f1800287bf0f7c001496b86c60e0a0c8c1c103210926148824884470a4c111422185260882112c293044907f614a81fc854b0a3c15242a1851e0a82151c28f05452476071896a86db071c1b64299853224724abc29712ad25560e3895492f7038449e492d87ae24b224bc2d3092d25e616080f892570704495492783aa249a100c29d0401094614c825082c307240b041638392058a0cdc1c7033506560e381948327071c0c9422d853608b2115c29b0455057e0e4815e844f0a6c1134229853608a2156c2970559095e14c825684a70a641294255853209524b6c18112d9248614d892092470724491497780ee25d62448403896e100a4b9c0bb013d25c615b832088f3123c23c4445896e11124b7c091015525b60e4833d00c6057a4b5c28f07ae0a924b4c1a104de256a207c3cf047609bc4af80d70922028c22d840e92b7038c4ad4967811e0d94104824886db0db40ca4965847608c437942a9851e0aa24b1c23f047608c42e14961891212d625b84b492bf0a3c06b826f0549257618d820e92b70a3c1eb82a5125e07424acc29701d20f6c1564197838e065a4abc0e9055925561b68196893f0b1400482cf0026127c1f8c48307e1254e014811e8333071c0cc4951838e0db40cc494f812202ba4a6c3c50705169607780190215164e2d28593129a1a240bc8690929b05b40b886ac8b2716942d0859302de165a4a5c3b7075e0d724a4c3c70705251e0e3830f0626066a4a2c0c1019201f2258c1c7061e0c4c0ca449781de007c0854435818210ce0648082885f0e6c19343fb80a2028a1afc23b0549061e07083d3051e0bdc0e28029030e121424584cd0956104421a84cb07f612a44a1811f006a00dc182830702120b1c003801905a20af40858433085e120c25883e7092e109c00182b301fe017c19880bf075a021c1af819892870bdc0e28029023925061e3836105da09941c2830509861314253493f8796073a49ec28f07a60a9a042c2bb063a0bc2040c081018602120acc1c302b124b60df892c9277133421a4939851e0a9c050845d890e1026262840886d31174233436786d20d9c15d493785be07b249ac0bb006924ce046824a92630a3c071892d054e24be22b848d891e1232496c0e303a524ae1b2808f032124a618d812e81670c3415d8339064502c605880c1016503de15f80f6924f0b2400581e2924b03d4008c011097f106c1f7c4bf07dd248e1a3806702bd03e607580f892430d1c033822a883b035c05f82a5082213342424401883a128c200491f880a123c25c491d86d6094a24ec2e103d9108e167849d0845246e21484618906118222ec4cd09490f861f0845c893b12f424d446589561192215c4bd08550f961f2849c884b12fc2124919897a108a223c423097a111a21ec43d122f12c4217491580721b5e24585ab89560fea1f5c029006d07460df81d087d30bdc1e9829100520384153848509160fac1f4847d07f612a4125803503e60c122d2c5ab0dae05dc0b585a48daf16ac36b81690b7916ae0ba816702e616aa2e3c23d047608bc2e349138186032405740f581d603d2488c2b70252040a487c0e3039d) (q (ReplayFast.packedGroup 6 0x2132450c147027a22824bbc0db00ed24e606a80df01b614023cec2350f39247e48f8051009a165a48fc573009e17a2440c5b50b6e15cc3d9c20904c622023d6c19f034217c2380c19f034217b22e3c5c70b96171c11987008293048c0a442e185c20a0c0f742fb85f60aea3d4c0290d9225ea255c3d709551e9e01582f503f9097612e897a8f3b0f3c4c640af879e037405789b48f2f0c4c19044a1856612823cac007003f007c009479387e6118a266c0e109990ace15f82b28f23038c1eb81d3125e247227cc39b06490a7627c81fa852f0a5c14e820483c3002c16481e08f1f25dc152478d86260c923c5c02d13751e263bb82a68edf1dbc0e9478587a625ec3bbc939060d1dc61ea81cc8edf25f422a475f931e0e0a00ac01f00290a161ed8285138d029613e802301a60f1c0d789a701491d761bb809503311d5e1e5836113590d7e147826d06be10f64b08354824f049c21e85a484a30dac1284755857e03d200bc1d90082005c1ef474b850e024c1464745850e0a343a1c09304ad1cfe162800903c11cf616386c48e770b141674425884a0f8a0aec15d025d1ce625d83548e6b0354052472980de004a25dc45909751c9e1e883550e4b12ec22c81d28e370f440e94719800e004a166c2c50599083e188820e8e2f0fc425f470f80ba263448f80768e1707e410244bf8012004a20bc2f1077f0ae419042d380d22782159c42101e9078e170810e83af0acc1674133827e03da00dc01b0e2d03ce15f89b901ed007e25f80f48037033c0e381c9077e040c15a82b70586043c00d81ed03f208b4107801f0e8e1cd41098744803f0efc067822d041e071c0e48133003e075407987670e1e1d3c3aa87570ebe0afc00480eb0032010c3c280f481e7075410781c7039204cc0eb801903c61c6c389813f01e5075e107879104261e3a079c1d5003203cc0f184190e521c9c1f0821d03b9007e3ac87ad04261ea200dc1c7039204cc06783bf003e1c2c0eb801b0e721c640f187b30f161dcc3c982bf01de0b4c07a822d0832083c20b830b0f511c660eb81c7039204cc06783bf0e261c64397871b01d60b4c15f822d01ea083c20c87250e4d1ce60eb81c7039204cc06783bf0ece1d3c3aa8757057e03ac169822d01ea083c20c875f0e4b0c2c20b41e38012071c0e4813303c61dbc3b880ef00761dec1ef806f07da004a0f1c009038e072409980eb0e4a0f841ef81e3007a00ec10d820f0f2d1c9620c80f301ea04fc15f879c8e171d743d3878d0e4a1ddc3ca81d501de0064004813f007603c63c280f2803f1d2c39a873f0e7a1d0c38587390e760754078813f0076002400f80f70f0b000c20f476d858a07723a9c311063d0b6616c82f08d43068435045a585a2169238bc76d025a1e1438b813f0ea51e1e1cb83268e2f1c5c3c482bf020e072407b841f08360fc41f287870692061403489e48f0f0b3c162878693cb004c004878693c717a42f381a30bed27861a4818493bf0b1400481e293bb0ed41df835c825b071c0e483130259276e17b8304936b08e44da49d9835a120a4ebc1c106c6124a4d0c443089d0c661ea80df13410c5618c831493ab0ec411649bd805a26f24e9c06500f91a7e070802b0d3e0aa24e8c0dd139f01dc20184890551273604a837704a5272e1ee89c6930f261c0e949c9836e25424e3c0e70559271607082a8936b01741958222926324c41c449ab85ea0c124cdc17100b6056e196815a931b0cac1aa4079879e03741208078930b0d84130894892b7036c0d683cb02e6073a49ac26d047a256a2a6c0610a9924ae071898486cb0d944cd49138122255236bc31306451b4606f894307aa24ec22781d28653034c1e3802306511b3606983fd081a24d2364c6d70069133e147823700ba133c15446c5800e03fa356c0d713691a7e0fd846b88d6122a348c12312551916033822c8a9b0cd40ac44f9882211ba159c3e5056513161ba810d0331129e15c8322814b0744052840d08ad0fa6015803486530bb426240af88e61214154407f8a9a26ac36683e90c8a129c194807f01ce1b34356898d129e1a7c05786d107b60ab227bc47f08d1129e36682f7065201fc12c8281050a1b1436882ed06c20c1425384d189320dfa1f4c3d50d590ca626886d10d921b342a6807f0c8a1ab41f4898d122609ac17b81c507a60384147898d09f213dc4bd84ab130612140c3816512761a7c4a1848f031603ec249832902a21a421f4c98d09f213dc12c828312f61b140c3869f011e0d941f449c387620edc1ce44d18d921b342a686450d5a09b4070898d09f213dc4bd8983030e1342057c3d5131a0bb41b181a3135a096413280ae93830cfc1e149bf83ce26f617c81fa862b0c541e149bb85f204724dcc2cf0beb0f9420d45a188ae123415444d183461a7a057c4d1015d01fe2fa827913761b44366854d0bea008c069898d0c8a00a401a83f507ee16ac49d840908aa250c08486ad07aa26e40e9869f02ca254404380c101920284026807f0b4126ee366854d0bea008c06983c705da1914262c02905ee13124dcc08b034202924cbc1af132d26de0148034936b09d44d9c3c9054d26960d789a4936304244a149af879626b60e88385870a263e24c8450931b15344c681bb0d9a067436883c705da1ab406f898e9357037c35649a981c6260a4a9c9530609) (ReplayFast.packedGroup 6 0x16b22d4c59f02ce16ea1ddc1b10dd10ed634785a902e61b521a3c4c3124509361a389f2825b1c5c20f408386220934108406381d2018c0be8082819b05b425740c785720c9205bc747016e1f0c3bd80cd03ea1eec20d83e50582031c3d1801b0f7e0b1c2178349059d03363bd80b712261f0a05bc0b7018f031c066819d0ec202ac096809b0e8d04b609689e1033a0eec0e383b5018e17442f48799055a0e742f882e501c60f5c30a82f712a51e664f0819d038e0e5c3a387c3022e078c0f987b6825b1d8409e812d0f3127863b0819d038e031c06687470156026c4e0c9e30c1618643004839858e075a14dc311064902de08a87a280730a6c4e04033806602dc01c41c3879a114c22a84b5094628bc1ab40cf8386016c208407d818e033c03e47358796023413487348eef0adc19240b9834e02e21b4c369049517d619e835c89670bdc221c3d30eee1e72212c33d02bd03f621280fc887f036c06f851287bf03bc00c83de882b03b420a4399872e0e6441c4123857e1d542fa873a817305ac091832d06c60f1405c843f096613040a489e1042a0e0a05cc443089202e2497c79d125e288a520c261095128fe19d822688eb11fc23a4a3d80ca039403e4a3b812a0ddc0cb4385870a073a4d1c09513450dbe1b7837305751db614a82930ed928e61f089de83bf00240ef42f9805a0be251bc31d05f528d60e4833d07850c36187830d07851c9e06f872694670d84130837e8b430f5c07185a094630ce419b82ba938b0bdc247498781be261c01b4125824a0562393c32b0e4d23be02e823911dd10162028a228f3b0f4c4e24725879e05d4392879c86a30f344e28489091612d42518351145f0ea41834a2d867608b2515c945015928961ee82ac937b037c505440181be074217cc2f9137a289408f40f9930e00d203dc06300f5014e07c840100a50836188820c94530bd45054a27835a0f2c3af895a8f171e2c4de8a2588da10e24cec3d5133a073250ec0bb03f527d606c8a1c92270b0407a436b86d627d23ffc3470ffd06e60dc8912853b0a5414e4a2185b607a22d7c1a10b5d171611785c4927f0c1451086f4860b0f4c49f8304895f12bc5114a0b931612be25789ac882b002c20a4891800e0024448478987a61e22496c2c1057a2332426c84d00da22a218dc31b0421221e4438a0a8b7b036c0bc8a22847f16f411f892c9417283c5054a2387aa074a510c6f3047216e2496c23b0b7116862d0892c943f0f4c4a949b781c60f5c154892f125526b61ea8304910f283c06d80d50af512f60d684bd110d06461e78235136e1e7205cc9ad0172064225ec27d097915862b081b10a8103fe00580fe8dcb06b43724619834a069c30c466f805600a43374a1d81b6034428f48df8cda18e40d3865290cf219c46f813f1149286e07182a8943302440da81968dcb069c372455f9432286c2af81770a15286e0b981750a2d286603f854102f2141250bc17502de18d2327c1670c9d149e29381ad035e1472293c5270356153a50ac2ed0cd919de11b86769427090411c86728e0b1c1450a8a130b91285612082390dfd284e11a85c494230c4c09746158c121aac37281a50c29283e07180d701ba15ca3f0c7e11199283616e810e93d327a4355460b833e06ac0d6860a941716e40688612941317440d786468c1318242f981a10d3918260d5819f0c11281e0d581ad0bc5281616d81ec88bb035c22e4a038af601442ce4947928e0c8203bc179047e01da051c26f0145258e4d6844312c50bf61e482fc92eb092c4a6c46d08ad221e06a81ab039d1e3e0ba888689070adc15c82fe87f7036c1e8823f13b209dc0d683fb08a20e8c24c894c80ef013406d81af04f6120c22984570806103403b473982e601fa1fdc1790e72256a1afc08b034a0fea17ec0dd047a013c136878e854b03741af40a381a20a9424484870806102403bc0a300ed0bee17e82fa80eb09bc02682a312ea01d24dfc05b01ba05a44df4a01830627fe1d983bd06b927f611e898c93f70c44191496b834625aa4fcc0d70a3d13de1088226811f023c27b824a93ef013405349f5850609524f9c06702c511760d8845c80c3018411149f1809a013c2f949ef809601da4f6c3c904da0a924f5c20904450fbe064816287c70fbc1f1491d880a25da477c32b044923561e982a881e70b1407944bd897a1142443c1ab1239216e04a821080231d5400480108fff019c0b047f390b604fc46a47e1910e04fc477470981aa06bc24146ad88fe114205ac7e1027e1ffa054c13f0fe5029e05380b50151103e0458051081d028e05c80a288bb09d4356845d01511c1638485cd046e1c124f4c5bb02ee1be24f2c9e50b9a08f438445bd8b7a08f437a49e7812a066a4cdc3d101b6266a4f2c23f0476172221ec3cf087a0aa20a5c04f029527861e28354939f0f3c06e8241055111862148461124d26860f981fa9337266c4d081ce937f012c4e749bb809e01da48ec91d125e116a4dbc9610551258e25983548e1f08e438744cf81ba133a1afc3c506bd171e4b185c68f5303843d440af846a02ba125c02d137d023e047824a936b037c4db498381c2260a4cbc0d5132d116e1eb845a8c8b0d1c322435f84760d7a4d6c32d02b107f6153846b03f924c61e982ed12621ab24d3c09304a525f606480c30159228645088630276))) (q (q (ReplayFast.packedGroup 6 0x16844bb8790818b0efc52c81848157032c06280aa834f069c0cf81ad0b6106a60d489c10c160eea0d4c60b03522702527c2f70929290e508836c8c63168436386310c8128ae30a86070b42287c17b86390ca606942eb4a05927212ba4fec24d10b727f449043b181be12ba032c065045600e61d88038862f24842e341958b2a168c0d1859683271d7418d819503260c5c42d463185ee12ba313c25f04f2189a1dbc63104c2189a01cc3b7077a00e24fec31b0eba130a48dc023006503fe48d80fe93e301fc2cc81790d45266631c866b02ee160a12bc36f04ad1e46070851e8deb0d044cc456184de1e42283c5070a79149e29385610a3d172e4f886f50b9616e237ac17702e61bd24f8c07f0d5205e42ce45cb82ea172a2b4c0d30a25159e2b38565046215a24ddc10d0575159e11d822f0acd26e6527807e91db0bdc50f425b935a09b412d488591da221409f88ca935f279c0888a3a92d709dc4b5462b85de18aa4b1c8dd117117261c8838b0b9124de064896291d30cec51f85a905350b8e1de82e291cb0f741ed83268beb0f742fa48ab90d622ac09f88e4846f1b1c2cf82370d7d1ce615f89b901e90b6e1c7832483df0b6c0f742898dd20a22241c32505bf120c18642db85b60b7a1b9ca0506e5128625089f085e3031c178471782f21ce2369c3a5135d17260e486d286e724dc1e141ed940a07b40f5837314a9171638b85c50b911c5e1198716882b0b4420a462b87b218aa46ec8dd028e04ec43248dd91d204fc438485f91ba04fc42f4963818602aa393c2310e4d257e1e48a4281bb03744dd490582e2258a066c0db01991eb61e7895e81fb03b407e40cd85ee0332371c3cf13f91a6e0728a2a8d1b09dc31845a793ce06f21a1c3430d1a16740b385a68d1b05b40b9868c8c0f181c34d86a9034a1b8a34dc7ad03561a6a303c6130f5a181a1c2c0db035a0f2c1c248e79142230e43788b5027e239a30cc82b03e6230a1e2c3c506a506a60d48694877718641dd48fb920a22dc09188fa89a30f2426882a694630cec2d4403980720f0a315ca3107160f0a1dcc3b90739072e06d81ca84b7096c315441583aa105252dc0d90a49057e1a0815e94b30d040b14a578b16284c33f4357879a0d5a171c3b705c60d024f3c37713cd0d1e1a389208da70d041e1433f92520cfa1a1c6a90da616e201cc03906860aea29ec5410a0a05b429e45b58b6a08f411986f2868b03742854341868a0d0415d42df85be0f0a52ac35906b60f0a444c0e5015501b6039806d1111294e1c8830c86e30dc40cb4a5194a21414028850094a30134027851c9087210c41882bd105d210e15f82c11085238e0b7807e862b0c540974747827e0514471418183021d1a4c4c18301d201ea051c23d009e05cc1eb81ab014521361ed827f055908b61168a2d13111f8e0f681eb05be094a16ac33b06b901c616a807100e601bc42340718fc601c43e842d5909a1faa14bc29705a90c3614b830c946b0a5c51a4315852e0c521e1c297078516d62dc822f0b690b3620d83e50599293e11d82310d79293615b832294971e4c52445078a0e059c285442b88561692369c1690da5066e0cd81bc949308744934a47800e1ca24afc23b12bd29160ba84bd85da12f248cc3c705da276a169c7550832107c20d891907e20f9439e814d05a526460b381488ef700a43bd498f85da12ba3dfc2730f7d0b4e16782d3002525760ce8a1c8d9b008c3664771878e05d41c0898f0ee1247604a8377139a25740cb491587360c4442d89548ef7038448a433f844e191419f812e81e303ac07841cb809e05cc119805d123a072a138c2710ef511d60dd80b088c3118407f406188ea01821c3c1af0e12263c1c3437f84ca0bd417683c706c22644264837e937708f44dd4a4384da0e0a03ac23d00e924be06f81d284d306bc134430785ee0c1a092c0e3125d017e02f812494370f5c50d443f81c610fa25ec3cb097901d6068807487f705dc1fd496b879625aa0a5c177029524c613889308c33067c30c499b82da266a517c26b135128a60bc82410b41215609d885491470bdc505418f83420e7a0abc8530272228a0aac18f02aa055c26549ed847627b250ec26d135127ce06f8a22875f0a041d789c689530bb406f8a2888eb11d4254426984d21a821cfc27313510e2606e823d05510e1e1c4839f070d27c616382bf059d278e19c82ca8ebf0f2c3af81cc833704440cd4415859210524d6c26304f609bc38341a983521aba4bbc0d701aa034c2ad476f87aa1dba202c0db080a25da19ac26b0955018619a806086d30bdc1b489ac93c30f741ae49d9867a05824b1c3cf065a016c4b142a5865a05c415243e387c6004a4cac0db1445018610480608f8700ac3e1472581c61c9222dc1ad02ea116a4c8c46d089a079c50e899089a31344243496f82ce276239ac1af0e6910ce07284330155254e0c18080860f0f5418347c383ce26523dfc0230f511a861b083cb0705182e350860a8e4f05d439340ff859203fa3ddc0290f6f038401a46c981c21b2415347a385ea287a3ccc0e91449133601184cc8ef70bb418246a1835e2702305c9c10c161a8216bc1b512dd0b5616a82d707851d864f8857d00a2167a3a3c33d0b530f641ae43b5876a16a40b681690d551c5e11e86fe84230c4410846e9863a0aea0d3c5bf034e) (ReplayFast.packedGroup 6 0x118c210809d0e3e026c10a872c813b051c07b409b8736098c146829b04060b8a007c465013a12c404d800f0e621c54391871f0eda098c231871d0842018409f89790e65003e04d800f0f821df43d787a50eda098c231879b084204ca007c09b0426003c3d587a1062213e2007c06f03be002423183f30046003a04ec465096202743de877f0e5a1ec43e2806f00a204b2258c7110ec61d6c3b48751057e0d3c07a448384061bea232c4650e6d12061bc832688cb1c343a687410e921db4225c06f0f2612fa0efc2950526077a086c061021a045a21fc285087d03e606f80f8887f254c19344238a3e108c2a0401b93860b2c00d412d825a03da14bc04b0285006e00d82968073006c01c4431803616c2032c01b00c907be00d81ee86e7006c1b942df80360b7a20bc01b14a90c3600d830c8787006c1e1425b935a096a1b6c137028a219219fc12f06d900ae06f82f500560cfc4f943ef8036120a11cca090c71050e438884900c221cc489841b07ca107c1f8841907c221243ec806110e60b04437886d0283277c25f82390e7504d60a08135028621121e0c3c107de1a240d7869287df06c40d586d8878317ec2f281ad0bfd08c60e28a4e816f0b1c1e0401b80c202dc20b801b04621f1c39783ef0ecd08c600d82c70eaa1ce420c841f07c20fc41188239124e1c84523875884631d5420c83e100360b1c39c82bf0f2a1c841188926882f02dc00d87810f061c4c3b982bd000e1d3c0378729093e0fb41f0823113bd045620b89f502290d561968354884706942a94235858e001c11a40fd858e03f21b3c08712a1047e17b811e852f0aec1b382970739098e18984f8834f069c0f982630582208c41f87cf107a0b8603782e084c7069c0f9882e8493248409741a7918a092416088f31216206c0d380091211092648588c5058221f4462881b00de1e5408288d883db098c12441e181ae07b20c6c0e30dd503163cb80c482ab06340aa40ff81fe0782203c281036a24721c8c02b011a079c169840708ce11f40fd83a5090101e61c88078882f034406980d50a15040648882bb020204ba1f7c2c100de1e521a7c34f00e6127a07ac009003e03d44928123059a036420c83cd0e1e28e20d3c073003d06560d3819487a302ac19343c188461cf21ddc1010de90ee64a28888844f039416b40538476049201cc039044d0006000800d00a50ece0048728802f11e405f801704450b3615f82cd0ea90ec615f82e18012007a100c4c3049906ce218844b0365071e311899902ea05cc2c741b98c8a171a055c061037602c408b80ab05c206e414282048373080417d8a0d062606e201ac0350f6e071a1a9c3d106a505e617a8178825724a44e6812a84930234124439983ce0fd423389808723122c05e897e81bb016c0b480dc86af0f1c17689aa868b0bd44c74179805603640bc85bd067f12bc22b83fd08da268401a431592ea24ba178c2d102150bbe1d983b885cb0a044e342e3837a0a2c4d1849d13cd0b4e06980230141058e1718162853316a4192425392c20d5a11fc16702ea1b6a106c8e30d1d07c635584ab0d8d071e21f81c701b2156a0f6c0d10ad1071e21f81c70b710726322833e838f03841a241a1838e0c5208ac9390ae5018608a806082bf03244aa4113835a1a02065c7010d5102ce4b8875304ad021623284c680fb09ac13b86ca80c3057c08982f105de021419184b106460c4436b80b305e20e2c16980b102ca0b9411380cb030a25644a2807d04a6294c1dd82f300c222141cc856700460ec4066c23b04621882030c9b900c1032e178816505ca07240be85c90c4e0bcc10181ff047e032c0f8408582be0bc41778105022605fc0c18a43142202141a482f105a602c40b282e513c60bcc1e08a3703da081441980c10186259c516820d019a068446188fb12c6085414c41a19142068448f88810466183c0d286de819b02c41f780cd0c7a09e43d988fb01361a2a169c39705e10a6643688490fb2215c1648009046b0afc169415f82260b943158787082e02c4177839101020c8c15b83110626057c081810682bf18cc0af80c901860a6415683bb0b8e221438282348c5727fc4ee862b05e11c1e135825f04ee1c1a078c021001a03c23b8c23b12090b561ee82d482ab07040aa43b7835a1dc21c2c1730709096e12d83b68e0b01fc2e5855f0c46185c07088ec8c47188c03f46318c6218e43c886a880c30184255863101be1522380c0e10a81133613984cc8197032c30346eb81c227e211ac23511e91a5e01185d68d1720ec4208123105918ce42d89228c4726640bc857e8c2f1aac0bc859e8b9f173c2be81af0b7516be1d2899c834328142d782330c46068437543b18c2e0ec4319463d8d4a18f435f8677133e17b211ac8870e0a08d417b8a05127d033636186a70d16166c066863e83e320dc47f81f1120119de34b87010d49018634a86a70d12018435241c7838e04aa1f7c6770be508fe4f283ef047d20ce1ec8397055919de2e885e90ada03342f245af8b5e15f211aca570cee08d42c7467794ae284c33b43ef887e12ba1a0c34102520fbc4aa45af8b5e16ea2c3c3a506090e661cb8399104204f44194235846a09042c34355879e0d524acc39712b1169e2d3828a929f039c4a7810e8f2323b43554627872216c616f8322877709ac31340cb9456)) (q (ReplayFast.packedGroup 6 0x16b42b981a50b2d026e0e2815102a6026a018c977031a05dc01842ab8412155a05dc4b701761b2210ec53d0a0e05cc0b4855083c307844db891e83d30c3c16d41dd861e0dd415d4085838a00a4042417781be14920aec9f102e605da079ca150cd1016602c8061103101663e6805903ea205202cc7e5027a050c02c8145027e20043fb831302ba1b5c3fa834909410166406805904060aac3e687e5027a03cc1a481e903e6203a02cc7e510261f3409e820503f22034162805912f207cc20c880f07c2020c0ee821d102101660a18145027e20043fb80590dad01e603c89ce85d708cc48742e1932e0c6c22b40d581aa1cd418181af03e61d5a0f7c27b13ed056602d833100360c240ac414f829e018445d414f916a1f9409e82bd115e0d3c45281ef029e22ca0f7c105116a1f94447800b0285053e413814f010607cc458414f916e22d410a8142827b018448388b90582050c40b890305c223f209cc02307d102fe11d89b6808b00a402280bf0876053c2474135827204d407a8147027a227202cc057146e1e3202bc35906b607bc18680c70eee0aea001c05700b2000a167c58709a10b260de81a9028508e65038238858f013c20242b9876e06b42d742b191da1e8c330410381e2040a0aac33b02a907a62538327109a07a2098c2ed0529043e08789bb026106ce00c81b2852f2604235897a84e705d42e042258d3a0d94361417782ee27c20abc1571159047e08f85e90ada05b42f2411f823e15cc0b3856e823f05cc0b485fa807700ec1f1409b813610e408f4221826e218a0f0ca03009a013c2f8410b86420dc40d440b786a612ec38d409d84e61b22049c183146101ce0d88296808307845078a5a803b0f5415c816d00821154200805d01be06fc014809d03120072020c02907aa16ac21b84a307d6047c4ed830705d602da00ec2b902e60c7c020847307f20072020c2b908ee00741fe84ad058d00760df80df005201740b9831f0126007449d811f08ce03bc0b683eb00e6003411286c50852109c48b810b092e0ac44c0800301fe0104110422586660b2411241b385da06cc17842c7837e037c014805d057205cc18f8093003a24ec08f83d513b60c1c17582f1058e10b41f282ce863f0f541fa844f094a26d420089db1232008c0d985a4857300a41ea82f701be27cc25786d101f2261c3b78453089e0bac222893b023e0b1c05b82cf0a9a126c067842a81d303a44e9412985ea0f4c34f410f857204a408740cd819a18bc1178624863709f4366426584ca1a82127c26b049d0c4606f83b7074a12ba181c9970d5a264a0f6c1ed074607da174c43f07720ba40dd86f685d3254c24042e783760ee216fc6e50d56068c34e42d982ea16820fbc23303ed0b3619c835c856f0ae41a0421182fa084215ac2df05750ace1338390822f2464252893b1362045a14cc2ed04ef09dc14ac6d31415048e43a812311150a4e0d68a1c845b00a41164291830e25ea116c79d045a1212147c02907aa1004116844e851b0fd4116c93b045a047a11fc9e90e2e167c0ba85cc841b083411f42838506285c327807e8507192431c816b0cd508fe36a86ab02d61be2106c23f0419098e088894e849f09e4346424381aa037c28e413383fe04ca118c2b706720a6209cc14310ce051409c889e81d7247c07a4031831a25dc3094017830e1e72008c80711ee1e7c03088f904620c0c47888351152002407587550022048c1d88419005e00c41f089df0656017400b84b9131908c647882cd115108b607d810684531504355863909661aa2005c00b14961ca200fc479003d03d643587d7108e0afc07a4211856a0eea07ac86901ea21aa0bbc1770ddd07de02e89ea83df0e341c983c283d703440bb89ee83af0ba417381d683bf018408b4155947e0c4427b413387860dbc0f7412d903e214c0f9884a81ef0c6c48a40f186460cf40bf829881cf0c4c0db81308003000411840178002005a067c00102a902fe00084ca8167000406740ad8002275a04ec0010825026e00080be812700041f3408580021042022c0010759007e000849480370004249401585de006a007c8e5138d0006000800f04b20054000897d052a0a4414980e7015a024c10189c713aa1bea00ac25912fa08b412c80b1033a11941d58293051e07d437f8565137a1bca007c00105260a3c0078015003e026c0f280ab05b203c40428703008a02743b5408584060a040f54045874e0e84149828f008a1c0c0ce8383010a02ca078c039147e0efa059c293051e07dc04ec2ed0dfd01162328293051e24dc1dc82290b86159427f8703009e011407886ff05da1cca04dc29105260a3c04d839b06d60a1449b82290df9026e14a82910526026c18f83bf061e00e43a287430905026e14a8291052628fc04d8483050d026e049877704ad007e108828305350056149828f0ea21df43ba871500de077c109845f0ef211ec1088083049e090c14183490165003e000876508ea0a6c3dc82130f79000600784b101ee026c099809d0f5e1ed43d0806f057e051c00f8001002902760ef8463084204b43e0809d0f4904ce3ba877d025b112c0ef409b85260a3c04d87750efa084c0ef806f042a1de422f877f08f60e6c12183490ea5026e096846303be1ebc10a809b0f6104b61f982b30f6a0ecc3e040f78e561cc438a87230eda) (ReplayFast.packedGroup 6 0xb635480cb07721a6c12c81bb0d5e0f244d98487093209640ce838306c606d434a401d802a1aba00bc3a90edd005600b831d07b200741c7838b002a252a00ec061002e0f641ce8111002e00741ec82ad0182030c516820f04061f8c1ce80e7005a17d40828162805b005c00e83d9055a03040618a2d041e1f8c0ce8799015600b43b08a51123e04544c58457005e010613c86cc805f047c0158575009e17aa016c017003a0f6415680ab018628b41078251033a1e641a4812d024609e412f86110c3e15e40e585ee803b081451b831d003a105c1188102803b018400b831d07b2252c1c78015820a005200bc01707360d2400e86e9027a0b0c39c814e803b063c1cd82dd03bd005e00b8a01031d005e18e8017005e0e6c00e817f025e239a00ec18f003a0ef44f0401d805a00740558041002e013c017831d031e0bec12c804d0356069402a82a309121214201847708e211f406e8217040e01d433486530c92198414b81e51346248433281ed0cc501d601482a3091616ac01187b680ab0c740c782fb002e02ac12c82f3005e0074016804d03560104027839b0cde181c3338055006a0fd41fb893b08120474050810906cd015600b80ab04b2063c18e82fb005e00740168023009b010402686130c5a186c0b9802a809b013c1518039891211c410c402d803a005c017831d031e0bec1798259015600b428f852502e612aa016c041009e06ac2ad855d084614bc2aa83d3054626fc0168489090a15442388467042e07ec10381e5134624841558558803b005c055801d0a0206ac285401d802e0c740c782fb003a09fc01c81ab00a2069a01cc31d05f60e6c12c80ab0ad615d42bc808f0496079c2b884690f1603dc23f8109067e25440438247041224842bb401d805e0c740c782fb05e609640558349003a15ec2be856b0aea03841e9877b096600a401c401d802e06ac2dd80d3002e06940d5839b04b2060200bc02f063a063c17d82f304b202ac1a480170ada14142cf857f0b32034c014801d0b3a0f4c3c2877b0073287c0fe82bd093d0076282827f0b3604e4499824a802f00bc18e818f05f60e6c12c80ab007217cc2e885eb002e17c413f85ef011e079c2f3878b021205dc19f40178156147427084df0736005c00e85e8807300bc18e818f05f6013401c82050a8609fc510854703ce21ea01cc0d1009a0c740c782fb04b200e413f80eb00520154359808d0046102c1694055863a063c17d804d04fe03ac02a838d07360964159813907ea0fdc49d840912860b4c08480870116066434c40558d6e0acc361403981a200bc12c80390d8e190c15181c50052122c2d586ab006a00dc0f883d7013201ac20e4039863a063c17d80ab0736013412c803907a601d201cc6b50c82181c01c83f5027100e649d847308fa250c084875d03260cfc360892103da1af2017c31d031e0bec01c8055005e08f436386b50a9203c43548343005500be01c8055071a0e6c12c80ab0a0a135c26c859f0b3a15fc4bd8187005e054202ac039063a063c17d80ab04fe01542b685050b3e1664049859a81d718fc159863a80ab00e418e818f05f602ac02a80eb0a3a17cc2f58215005503ae119831d031e00e413f83bd009a057c07584f70a89057e18e82fb077a13dc35840eb856613dc35d405584fe00e418e818f05f602ac48f86a70d4617a4159854080730c740c782fb05e60ef4055811501d606ac02881a5007209fc0d3823302be14bc2ac85550aae154c0e2808d03ce00b407b822b00aa0a720afc05103560c740c782fb077a0e6c0c681d101ee057c37641d180a206ac18e818f05f60ef41cd82b3031a1bc407b815f845609240af41a78b66142c15985b6807303ac0d281ab015604541cd8259007206042dd403981d606ac2da80ab063a063c1cd823d0c0e03c419f812f05ba245401c41818b72142c2c184db09ba16b41e9818081d702ac18e839b04b203ac0d381d10ae6134c26a85010af615ac148801c83a308f430986070a4a17740b980f103a21b420d3c57d047a18b2075c0ab063a063c17d8397069209fc51080eb0c2a18a430e85df09ca1d8427180f703ce21e443f878b05f2082c0d382bd05a220e2075c0ab04fe0c740c7811505f60854075851b0a46148428f824b129a288a075c31d031e0bec055839b01d615d430685d9009e067c36880f50c0604240bf833e842b05942fa811e81d702ac13f839b04b20c7401580eb0c22175c0bf81e7011e1e2c30081d182120cfa0c7c38d07b20f0c19c8417063a040e0818106831b069437082b30db906060c382a681270e6409c402f803a02ac03083d9031e00bc0ce819f03560e740c085f904b2059c255402f831e08bc00e80ab07ae038c03083d903a226a4229825904de0854220839d01ce25b40498605132217f200ec0ab003a08f40c78a2f033e06ac2b8401d815626dc2d0801d033e06ac0b98570803b286c242893b136e02ac1a48267005e063416286770ba2185400e8942805f02ac0c789b704ce19dc162802f031a16840b2808080eb008c05d402f84de0f5c0df805d009a01d405d802f0132133a162c51d12d214fa133c18f0b420594518418f815608bc0c78677073e17b20c7c0ab047a024c0c6c56d031e165206ac26701a904e6069813882ef05fc2fa404180d20102099c13306e5054e17685ba82a3)))) (q (q (q (ReplayFast.packedGroup 6 0x73c22b844d044a01ae0da806a810b012406f813080db012406f81310d6d0136000843f013201b435b86b905da013404f863a809b012435b80df009a12bc17b863a80db000421f809900da168c03ec00101321b3c0248179005601fc0b2816d0bea1a4a036c1a300920674000843f013201ac0ca869d02f200ac03f816d013e05dc31a406b87960124000803707ba0b94036816500d61b0c18a864280db0244262894b14320b3417f8a35034101ae015804880cf019c17085f28093152c0008037009201a404f85288093000404c8505087e149c007809b0a960a642a74037800200a604c8326800300dc000802900da003c071893d09221164024806b0a52260c4f9819d02ca10cc0e3406b80d60004294406b8092005401b806d0052003c071893d09221164000898313e6191c0d18637044e15fc0b68635033a0cf40b28091098a24dc0b081010849012602480010ba100de00080490ba202ac03e400180da09ac01482f7009201b400780e3095626a40ce80010a3a00dc0b284330abd00de00a82710a9d000649e84851276123424882f7060a1e241e987a90ef6250c24781b30312062c0428001006e01ac1a6817b088e1cf2024c06d04de012403f809d00da035c014893d012e003c4d489a5033a005429384fd09f6061c305409d809201fc00a806d0c8e2694007404980da08ec007856100da09bc1a480d7005224f42488459001e24ac0ce871702ca121449d80490a520bdc08380fb023604240ef404980da09bc01483d30f7e008c266808f09ce13a4013c0bb004a009c02483e2805300a4007408f80460272014c0290b3e01b404786cf134a17cc50e80e505ae0b7a047c08f0052167c03683d70a960384056819d015e124422c81d302ca083410884330c1210d44e4810f12a902be03f823b143502b605f807e811f00a42cf806d00ce26a413680150d9d019e00a86cf035e0b7c11385f2805301b41eb854b01c201a4047807f00ce1afc11b82a90912121424884771276168422c83d70a960594200819d002a1b3c16f854b0c8600a408380fb091e04641d4810903ee1d743614067811e01fc03480ad076a019c51640ad80da08f42d0408f945201b6057816500da005404085ca80db023c057816500c202042ce806d015902be32080af0a921b1c00789f308ae0ff436889b50212077c2a4808f004606ec2f840af8a921b1c00789f308aa128c1ea89db0c8102b63638549015a1904014828c815b003c2a483eb0c81027e00783dd0132027c05685270a9e272c17282ed040609642a38369008d02b604f819d00c2045c00780990b4605dc349816d0056028204fc00f07aa026417b809f005210044de831908ae0bb40f9846d1302028610186b8813f14142a780db05da228a04dc24301be10fc2824099802a0f6c2538a4d008b080c15a403785ee00a40e2809b0089001600280368127008c48d80f9004a009c1f1408f8d960bb4363408d82a616fa045c81d11b6243411a88ca810f254c2174037804e00da041c201124101e63e481f30fcd017612782550e0d01562c182e90bad01360ae89f104e616ca01dc06f0075011e2b18361040a011c28683850a85011e21f80d50a4100fe01f8061101500fe3e580f503e6200c0fa8809010620141098010805f03340d281ab12ca1b9a002c005000e056a016c047013d007600a801d144a03044a9891f05921ddc3c681dd00e9007e4f08337002a0c9200ec953123e080c00a828b059205dc5088a3b05360b8a007c00f0e1600ba007c01d064e0f6c2a0800f0bd200bc0fc804d004609e413f8957123e208200ec01d0a82003c01f85e8801f007c2a0802d0b2e1aac017800f0d520f4c11e8389025212140f2893b08ce1e9c02e836b0d5e01e402a807e80f3003c3548541005a165c355802f047a04a40f2805d06d61abc13683d30712121c24c801f0d4a28b40e480790d2a0d8c043819d126d021e1e9838280f306d451d405d803e1a940aa83d080ab0a942308078801f00bc0fc804d0502003a00fc087050a1abc02a86a70436101c34a836303821aac1e3802d0b2e08cc02e802f05ea022c103808d003e088a046c0550d4e021c140832b139601fa045c281075e269a043c0550d4e00b42cb82330a821aac01782f50d520f4c094838903ca1224242836b08ee119c35787a703b6021c103821f134602b434a4087805e1aac2a086a90b2e017406c81f909e613d40578223065e0ac40eb822880ab00bc0fc8245009900be351802f04061aac35480cb0c720bdc138801c807f0154355402f8d46021c03f803f0d4600bc2cb81710b2605944e78489090a11dc49d808b0d4a23bc07f80798d5601e42a0408b8d5615043ff80fb00f3271431c403f8d4601fc017808f0b2e1aa44e7848b0b56121449d8489096a11142a080d900f21244355808d01160f3427984f50dc61a9431c8631038a00a417b87bb091e047407d8109003200fc344873d049a24844fe84290986067400181b503c2274201fc0b30ee20564067803f024d023e10186a2811b0904043408b888623541d48252805f080c354802d0bd21aac0178540810f080c354402d887e00b203ac19b032d01561948638809b150435586a70d461f0c23384a5009a0d5c357404d8a821a9c35586a30f86119c242825d0d5211bc1ff8285027217a2017c7bf0c71) (ReplayFast.packedGroup 6 0x5c29a8a3d012101d6000804700ce071c01c858f009a162c04c859105da0c42026c037011d011e0238075013609b402689828137254c00a8075008e164411e809b000101d64a98047002a019c03a85910b160f7404f82e5040616241bf858480eb01d400a8001009e02bc0508680815f0f7400a820307dd028e0158670814306b40a1409b80ce26dc09281ad02e61642023c015008e14d429d8953015e00e2023c1770a5600040b383dd002a14ec033809b0a36272c172820304b214cc176837f008d026e25e806680eb01d4050853502ee14ac00a853b00ce00040b3809b036a146c13d82ed070d026e00080750142005429d8535009206f41b18953139600e412c8a2680eb00540ce806707aa10042288499016601d40da804906c6252412c89cb014201d400081b50092254c03383d5033a100422984410806037c2c58173009e0bac0a486730146192a03ac01500ea067404d40758142005403a40b380ce0f540ce8401089e1124050868107ba05dc328809b033a06d4172804900021a4433d40a1833a02844c189b704da08f400a89530b2102864ae80150a75026e03383d508021154251809b0bc60d5c10185d88137019c1ea840108ae0ff405281390141025603383d50802114424c80df0bc60bb44c282950bb626bc12c812a80eb067403386810a6a0bb406f827680cf00040338685013219f400a868302ea0cd2033c379064e025403a85df06f214dc06f83dd00ce05fc326800112de026c228849905ca099433c4067812a019c2c6800102e6004411982d50ce90256033858d015e19f203ac99708ae06bc18d853680cf019c326837900ea023c031867c80eb019c3268379131202ca033c9530d0605bc1bc808f0cfa10fc2ef870908a212642298445029a000403382690cf20ddc04a80e90cea15340908074816702cc2ef89a50cf902ce113843f015a19f2057c04d126902b602480ad0cda02bc0cf8000815f02b4336808f136e254c11e8590815b012404780ad0a5e068c49a8953007102b602480ad0cd2068c50e40ad809209b405681a3130502b6136897b090e1264024836311be257a051c17f068d023e056808e8093028c32e8049015a196405785d5087e160432d852d0ca605e41018654815f14b432d80490cbe029432940498cb6028c32e852d013219640248652814702bc00a865f01460002057c0990cbe02cc2ea80af000102ce329865b014a14b2057c0af0146005432f40af8ca6196c04c83dd087e197c2c081ad12b6114424c898505ca195a051c6590526194a047c0170d0d006e03d866b00361784137898303560002013c26f07a6008c2668027011d006e3358037066a059400d8282806f000401b807b01460f3c2c18241139e122420180ab0bae07ac05e808e814719ac01bc037015617842c780a3000100de0558a290ad600dc00040ad80f6005c3368685009308ec024800080f714e4000823b05b214ba00bc0170a720004297807b08b6115c24689ec80f7038c2974017802e19ac1498000802f005c03d858d145219a203dc01701c202bc2c18241038e10f41d48270802f02b400b80808037039403d4017816603840b280010322005c51e8662802f03841e481bf0e36049425582b9002e113c1bd834b003502ce33480010e4a28f433a40ad815a17842ef85d7015f06fc07083c9047627b413685a1136e0b3c1a88485069a0df400dc301003502b64d2866904ea038417682ce8143080c338409f8b2202942b5409d845a172a04dc685035a19a204bc53b035a14ba048c6670cfe1c9c33940858f2e042a00bc017016d01fe09f87fc80fb1a5c297406d807a0f8a035c1350001019e34186850cb602e432640398002019c28080390a3206c428a85030a160bb44cf40398132144c00a851700720002033c06d002a1464033806a80db000403385130072145a033c0990a32000428581ad00fa01b4033807f0a2209843af8165068e087203fc281013214644e5848080fb026428c836300da1422033c06705da1452033c50f00fa0f74036850906c6019c28a83c7070213242268a4105ca144203ec06d0a120d8c033850b037e14541e3851706560e04260801b05ea080c286406d80ce145428182f700d601b44a0851080db02440da84c50502098c3ae406b80ce142c50e851280cf142c026c1ad000100e602680ab007200dc11d85010afa012448f404d86920c9a024c175024900e6135823b079e00e4150403784de08ec3c78349064e035c3d6848708120d7c2dd80d7053e16b40db8180801f05ac1aa4001801e01ac03383d5009200dc0268001013227cc200871702da05dc1e0406b88ae0ff4024804d0002026403585f702720282035c00108aa128c033804d00da0d5c035406d80ce02940244067806e0134024800101321b3c2f981af00ce115c206802303dd019e00080990d9e01342f981af0796100402440378002026401b807f00ce254c2d1406780ce00dc03f804d0092254c052856c80cf000401b807f009a012404c86cf00ce167a035c2030bd500de1a48036809b00041018001087e026402685a300fa1ae2026c04d0092037c03582990d6d01ae0268049095201341e5804901be000421f806d00fe185c0e78451093201ac4b5869c80db0f2c0268001087e012406f83dd05ca272c12c806d010a1b0c0f38177076a)) (q (ReplayFast.packedGroup 5 0x1c643ca885f07da0abc1ef8842803706f44e6825a802f1b5c00a878c801f27ec00a829a801b0db44554005828604fc4684003801e000c002801d001a11a400280030cd214bc4e58281040619943e18660801b000424c84090006001404c80f3001a19a433683c70a5e005c00d85d7050228cc332401b8006001404c800d0cda14bc00080171396175a00bc02304fa06c4053400f8006001404c84810cd900360078003000a0a7c006400f809e0002006c05500a20002002c003000a00340ce800f0cd6023c0dd81b70002175c2078048801f000c00780150cd9003e0028003001a0de405681b50bae00040288005000600341bc80ad036a175c000807d08b90036002800d06f202b400b800f003605fc010893713b2109448883248043000c000858300e6175a00dc005001a000400780030b0619240b4805b05f9003e00680050006005c0c184330bae19a400081b112610036001866d000600140008015006e006c11d852f0cd21e7424484b5001e19240be84330bae01a427684eb004d00163338003800a000c04c8047005a036c033800d05321a1a006c0030132011c016871700ce036c006853b068a080c298400d801a00b41fd8000801b000c04c8047005a1c5c0318066800b000c04c8047005a1c5c0008067035a018c04b4003808e00b4034804d00ce00c429a80410bba1c5c4ca845707fa114c22280db001a008401280030c96001402540038082011c0168069009a177400680250a6a0084033871709de13c4018899508a6110400080530372000c0a581c3083e1d52012c047000206b4055809a801b011c0168069009a14d40338717008217744ca845707fa114c0008033006a003405e802500a6012c055811280a7011c016871700d2000403381b9058d012e023802d00d201342788031096a111438b80010c9602ac196805f13361a0407e83c48083011c016871700ce265422b83fd081a01a402680db000206ac02580410a6a008c4b980348083011c03380990082014c29c4041813200b4023871700ce010429d80638406028a020c077005b011c0338075005a00e4026858b0132027a016c075005a01ec02080990472000428d85e300c6174c05c80950091010603a802d013208e4000807b0112026429d806707aa05d40e6804108ad02260338075005a0004522807b8132011c03385390bc2014e0528686805b011c01680318cfe006c047402d8002011c0338175005a014c03d402d800201d40ba803100ce14d427884ef0bba27cc22b83fd07aa024c04489f308ae0ff420681ab07aa008c016809280eb01d4023843f01220b9c04dc08f0d01024621f8001008e) (ReplayFast.packedGroup 4 0x129c473895500ca00ba003c00f128a254c0348105022210bc0038023072a0014007843103f2004c3f580050fa2084c3f44013800a224400983ed07c21cfc46088bf03ea20a2011c9470379001e00287ef10a2225c44d882f119203b4003801903b201b200ec00f064e026418b400d800a077c084809904061274006882b0f92209c418801d0b9e00e4368808c801b00140068023003a01e43f84023800a008630c88ce803b0014037812c801b00e401185730afa00ac2ba40058002005c002800d000a000400b801d007e04dc0a287d4803b00143aa841b07ca107c1f8841907c20afc0008025003a05040104025826e04fc07a40218002005c430814511c1007600b874704420042002c105003a000400b88dd004a08d400b8005028e2152002c01700090076007810500c2000400e8027005a00c4019891308320f8452480208067005c3ee813f0ff500c600b80b4805b005c05487d2803b0414016800f006204440308001002e217c019813f00de23ac46b803d003900ce00b88651046220c446885d10ee0064185804305821052018c001057e08d43aa8419083e106c1f083f107ca050400b8859027e234a016c001002e1f8411a87f2804f005c03f87de804b005c02c814702761f52010c0170fb604fc3fc401d80c2000400b8007046a))) (q (q (ReplayFast.packedGroup 3 0x191401482050b8e07e40064013800e0ee4043869a801b224c07f88bc800f0014009814f000e041400081df001a005c473801b002a00740c2401b802e06a41938777018e26bc1ad804505110036001800f001a00540c2892105de270c165801b021a0adc15d401b800a02640f185c700410036002814f001e05940d489cd0016003412d4013800e0414088801307361e342d34013801e002c00d8099002a06dc0c280830b8e004a00dc00f0046009400d400b800a1fb444a88cb109e231c00588be804b080c1ee83ee80470314064802280270014467808b03ea20aa003c0050002003c4a28953000e053c04280990dae) (ReplayFast.packedGroup 2 0x23a40408349033a01c401c800f0f1a00344968156801f00140388039033a003446687eb093e22f2006c5b5051e1712005c23f013a157a003c01b000e004c082800d001600543a58205050e1ddc007805703fe095a005c0b1002a1ddc007835b06b2002c0f4813300b9006e0098105015e00360028185029a)) (q (ReplayFast.packedGroup 1 0xc002859300160d1c2e34005800a226441280ef0032001401f88a70012075400880f50076039c44e400d800e0202000c007064e000400f8003000a) (ReplayFast.packedGroup 0 0xc20004003801700d5000600081b7000e044404c8015001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14416 : (runProg 6 (evenMask 217) (s14416,get4 s14416 0) p14416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h38 h42 h84 h86 h88 h90 h98 h102 h104 h106 h108 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u98 Z2575 98) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106) u114 114)
  have u66 := (R (R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have good : Claims4 f s14416 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6818 u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z2029 u99 99),Z3417,(R Z5127 u96 96)⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z7159 u74 74),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,Z2378,Z3739,(R Z5505 u87 87)⟩,⟨⟨(R u84 Z952 84),(R Z7723 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2860,(R Z4733 u72 72),Z5858⟩,⟨Z1430,(R Z3199 u58 58),(R Z4954 u87 87),(R (R Z6222 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R (R Z6897 u70 70) u74 74),(R u38 Z251 38),(R u38 Z251 38)⟩,Z2211,Z3496,Z5179⟩,⟨⟨Z693,(R (R Z7222 u82 82) u108 108),Z693,Z693⟩,(R Z2475 u40 40),Z3800,(R Z5531 u90 90)⟩,⟨Z1235,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R Z4760 u72 72),(R (R Z5994 u68 68) u99 99)⟩,⟨Z1503,(R u63 Z3235 63),(R Z4977 u90 90),(R Z6499 u99 99)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z7031 u70 70) u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,Z2261,Z3566,(R (R Z5427 u87 87) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z7263 u82 82) u99 99),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u49 Z2548 49),Z3873,(R Z5577 u90 90)⟩,⟨Z1299,(R u127 Z3057 127),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z6067 u70 70) u99 99)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3261 127),Z5034,(R (R Z6679 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R Z7098 u74 74) u99 99),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u42 Z2354 42),Z3649,(R (R Z5456 u87 87) u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z7569 u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u113 Z2745 113),(R Z4135 u90 90),(R Z5658 u96 96)⟩,⟨Z1392,(R u63 Z3127 63),(R (R Z4858 u72 72) u96 96),(R (R Z6150 u74 74) u108 108)⟩,⟨(R Z1788 u36 36),Z3318,(R Z5100 u87 87),(R (R Z6746 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6825 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u42 Z2084 42),Z3452,(R Z5135 u120 120)⟩,⟨⟨(R u15 Z619 15),(R (R Z7165 u74 74) u108 108),(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z2397 u106 106),Z3760,(R (R Z5510 u90 90) u96 96)⟩,⟨⟨Z1023,(R (R Z7773 u99 99) u116 116),Z1023,Z1023⟩,(R u49 Z2930 49),(R Z4739 u72 72),(R Z5869 u120 120)⟩,⟨Z1455,(R Z3203 u58 58),(R Z4961 u87 87),(R Z6282 u116 116)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z6908 u70 70) u82 82) u99 99),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z2237 u99 99) u108 108),Z3505,(R Z5184 u120 120)⟩,⟨⟨Z697,(R (R Z7233 u82 82) u108 108),Z697,Z697⟩,(R Z2479 u40 40),Z3829,(R (R Z5538 u90 90) u96 96)⟩,⟨Z1274,Z3018,(R (R (R Z4799 u72 72) u87 87) u90 90),(R (R Z6010 u68 68) u108 108)⟩,⟨Z1510,(R u63 Z3241 63),(R Z4988 u120 120),(R Z6578 u99 99)⟩⟩,⟨⟨⟨(R u42 Z466 42),(R (R Z7042 u74 74) u82 82),(R u42 Z466 42),(R u42 Z466 42)⟩,Z2318,Z3589,(R (R Z5432 u87 87) u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z7280 u82 82) u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2610 49),Z3878,(R Z5582 u90 90)⟩,⟨(R Z1311 u58 58),Z3071,(R (R Z4822 u72 72) u90 90),(R (R Z6083 u70 70) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u63 Z3267 63),(R Z5051 u120 120),(R (R (R Z6714 u68 68) u70 70) u82 82)⟩⟩,⟨⟨⟨Z565,(R (R Z7109 u74 74) u99 99),Z565,Z565⟩,Z2358,Z3682,(R (R (R Z5461 u87 87) u96 96) u120 120)⟩,⟨⟨(R u79 Z791 79),(R Z7585 u116 116),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2764,(R (R Z4315 u87 87) u90 90),(R Z5662 u96 96)⟩,⟨Z1397,(R u127 Z3152 127),(R Z4899 u72 72),(R (R Z6159 u74 74) u116 116)⟩,⟨(R (R Z1918 u97 97) u102 102),Z3335,(R (R Z5104 u90 90) u96 96),(R (R Z6758 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R Z6833 u68 68),(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,(R (R (R Z2134 u73 73) u97 97) u106 106),Z3460,(R Z5143 u96 96)⟩,⟨⟨(R u79 Z647 79),(R (R Z7179 u82 82) u99 99),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3764,(R Z5519 u90 90)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R u122 (R u113 Z2946 113) 122),(R Z4746 u72 72),(R (R Z5959 u68 68) u74 74)⟩,⟨Z1470,(R u122 Z3214 122),(R Z4965 u87 87),(R Z6330 u108 108)⟩⟩,⟨⟨⟨Z364,(R (R Z6915 u70 70) u82 82),Z364,Z364⟩,(R u42 Z2245 42),Z3522,Z5189⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z7240 u82 82),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R u49 Z2519 49),Z3854,(R Z5560 u90 90)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R u63 Z3031 63),(R (R Z4805 u72 72) u87 87),(R (R Z6019 u68 68) u116 116)⟩,⟨Z1519,(R u127 Z3249 127),Z5001,(R Z6587 u99 99)⟩⟩,⟨⟨⟨(R u42 Z478 42),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u42 Z478 42),(R u42 Z478 42)⟩,Z2342,Z3615,(R Z5442 u87 87)⟩,⟨⟨(R u15 Z759 15),Z7321,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u49 Z2707 49),Z3886,(R Z5586 u90 90)⟩,⟨Z1350,(R Z3092 u58 58),(R (R Z4827 u72 72) u96 96),(R (R Z6103 u74 74) u82 82)⟩,⟨(R Z1630 u24 24),(R u63 Z3271 63),(R (R Z5088 u87 87) u90 90),(R (R (R Z6731 u68 68) u74 74) u82 82)⟩⟩,⟨⟨⟨Z581,(R (R Z7125 u74 74) u116 116),Z581,Z581⟩,(R u38 Z2362 38),Z3710,(R Z5487 u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7655 u99 99) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z4355 u87 87),(R Z5738 u96 96)⟩,⟨Z1404,(R u127 Z3163 127),Z4909,(R Z6182 u82 82)⟩,⟨(R u38 Z1933 38),Z3357,(R Z5111 u90 90),(R (R Z6762 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z6837 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R u42 (R Z2162 u34 34) 42) u58 58),Z3488,(R Z5147 u96 96)⟩,⟨⟨Z679,(R Z7190 u82 82),Z679,Z679⟩,(R u127 (R u79 Z2443 79) 127),Z3773,(R Z5527 u90 90)⟩,⟨(R Z1150 u24 24),(R u113 Z2956 113),(R Z4750 u72 72),(R Z5970 u68 68)⟩,⟨Z1497,(R u122 Z3221 122),(R Z4971 u90 90),(R Z6430 u108 108)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R Z6988 u70 70),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2252,Z3542,(R (R (R Z5420 u87 87) u90 90) u96 96)⟩,⟨⟨(R u15 Z731 15),(R (R Z7245 u82 82) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2534 113),Z3863,(R Z5565 u90 90)⟩,⟨Z1291,(R u127 Z3049 127),(R (R Z4811 u72 72) u87 87),(R (R Z6034 u70 70) u82 82)⟩,⟨Z1536,(R u127 Z3254 127),(R Z5008 u96 96),Z6659⟩⟩,⟨⟨⟨(R u15 Z517 15),(R (R Z7059 u74 74) u99 99),(R u15 Z517 15),(R u15 Z517 15)⟩,Z2348,Z3619,(R Z5450 u87 87)⟩,⟨⟨(R u15 Z763 15),(R Z7374 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u113 Z2732 113),(R Z4067 u90 90),(R Z5607 u96 96)⟩,⟨Z1364,(R u122 Z3101 122),(R (R Z4854 u72 72) u96 96),(R (R Z6134 u74 74) u99 99)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z3291 127),(R Z5094 u87 87),(R (R Z6737 u68 68) u74 74)⟩⟩,⟨⟨⟨Z590,(R Z7146 u74 74),Z590,Z590⟩,(R u42 (R u38 Z2366 38) 42),Z3722,(R (R Z5500 u87 87) u120 120)⟩,⟨⟨(R (R Z889 u2 2) u22 22),(R Z7680 u108 108),(R (R Z889 u2 2) u22 22),(R (R Z889 u2 2) u22 22)⟩,(R u63 Z2826 63),(R Z4415 u90 90),(R (R Z5750 u96 96) u120 120)⟩,⟨Z1413,Z3177,Z4916,(R Z6211 u82 82)⟩,⟨Z1977,Z3394,Z5115,(R (R Z6809 u68 68) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z6821 u68 68),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u104 (R u100 Z2061 100) 104),Z3434,Z5130⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z7160 u74 74) u116 116),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,Z2384,Z3756,(R (R Z5506 u87 87) u120 120)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z7724 u108 108) u116 116),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2870,(R (R Z4736 u72 72) u87 87),Z5859⟩,⟨(R u84 Z1440 84),(R Z3200 u58 58),(R (R Z4955 u87 87) u96 96),(R Z6226 u82 82)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R Z6898 u70 70) u74 74) u116 116),(R u38 Z262 38),(R u38 Z262 38)⟩,Z2212,Z3498,(R Z5180 u120 120)⟩,⟨⟨Z694,(R Z7225 u82 82),Z694,Z694⟩,(R Z2476 u40 40),Z3823,(R (R Z5534 u90 90) u96 96)⟩,⟨Z1236,(R u122 (R (R (R Z3015 u90 90) u106 106) u114 114) 122),(R Z4763 u72 72),(R (R Z5995 u68 68) u99 99)⟩,⟨Z1504,(R u63 Z3237 63),(R Z4978 u90 90),(R Z6514 u108 108)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z7034 u70 70) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z2267 u36 36),Z3572,(R (R (R Z5428 u87 87) u90 90) u120 120)⟩,⟨⟨(R u79 Z743 79),(R (R Z7267 u82 82) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2594,Z3874,(R (R Z5578 u90 90) u120 120)⟩,⟨Z1300,(R u127 Z3061 127),(R (R Z4818 u72 72) u90 90),(R Z6070 u70 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3263 127),Z5043,(R Z6682 u108 108)⟩⟩,⟨⟨⟨(R u79 Z544 79),(R (R Z7102 u74 74) u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u42 Z2355 42),Z3651,(R (R Z5458 u87 87) u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z7573 u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2750,(R Z4177 u120 120),(R Z5659 u96 96)⟩,⟨Z1393,(R u63 Z3128 63),(R Z4878 u72 72),(R (R Z6151 u74 74) u108 108)⟩,⟨(R Z1789 u36 36),Z3319,(R Z5101 u87 87),(R (R Z6752 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z6827 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u42 Z2089 42),Z3455,Z5137⟩,⟨⟨(R u15 Z621 15),(R (R Z7167 u74 74) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z2399 u102 102) u106 106),Z3761,(R Z5516 u90 90)⟩,⟨⟨(R Z1048 u22 22),(R (R Z7809 u108 108) u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2932 49),(R (R Z4740 u72 72) u96 96),(R (R Z5954 u68 68) u70 70)⟩,⟨Z1456,(R u122 Z3208 122),(R Z4962 u87 87),(R Z6314 u99 99)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z2238 u108 108),Z3517,Z5186⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z7235 u82 82) u116 116),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R u104 Z2495 104),Z3830,(R (R (R Z5539 u90 90) u96 96) u120 120)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u63 Z3024 63),(R (R Z4800 u72 72) u87 87),(R (R Z6011 u68 68) u108 108)⟩,⟨Z1512,(R u63 Z3244 63),Z4989,(R Z6579 u99 99)⟩⟩,⟨⟨⟨Z471,(R (R Z7045 u74 74) u82 82),Z471,Z471⟩,Z2319,Z3602,(R Z5439 u87 87)⟩,⟨⟨(R u79 Z748 79),(R (R Z7283 u82 82) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2645 u99 99) u116 116),Z3880,(R Z5583 u90 90)⟩,⟨(R Z1314 u58 58),Z3079,(R (R (R Z4823 u72 72) u90 90) u120 120),(R (R Z6090 u70 70) u116 116)⟩,⟨(R Z1627 u24 24),(R u63 Z3268 63),Z5052,(R (R Z6719 u68 68) u70 70)⟩⟩,⟨⟨⟨Z573,(R (R Z7115 u74 74) u116 116),Z573,Z573⟩,(R u42 (R u38 Z2359 38) 42),Z3684,(R (R Z5462 u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7620 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u38 Z2765 38),(R (R Z4325 u87 87) u96 96),(R Z5695 u120 120)⟩,⟨Z1398,(R u127 Z3153 127),(R Z4906 u87 87),(R Z6163 u74 74)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),Z3341,(R Z5107 u90 90),(R (R (R Z6759 u68 68) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R (R Z6834 u68 68) u108 108),(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,(R u42 Z2140 42),Z3464,(R Z5144 u96 96)⟩,⟨⟨(R u79 Z648 79),(R (R Z7183 u82 82) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3765,(R Z5520 u90 90)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R u122 (R u113 Z2947 113) 122),(R Z4747 u72 72),(R (R Z5962 u68 68) u82 82)⟩,⟨Z1494,(R u122 Z3215 122),(R Z4966 u90 90),(R Z6414 u99 99)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R Z6967 u70 70),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u42 Z2246 42),Z3524,(R Z5190 u120 120)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z7242 u82 82),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u49 Z2524 49),Z3858,(R Z5561 u90 90)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u63 Z3035 63),(R (R Z4808 u72 72) u87 87),(R Z6023 u68 68)⟩,⟨(R Z1525 u22 22),(R u127 Z3250 127),(R Z5004 u96 96),(R (R Z6590 u99 99) u116 116)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R (R Z7051 u74 74) u82 82),(R Z480 u2 2),(R Z480 u2 2)⟩,Z2344,Z3616,(R (R Z5443 u87 87) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z7323 u99 99),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2719 49),Z4049,(R Z5604 u96 96)⟩,⟨Z1351,(R Z3093 u58 58),(R (R Z4838 u72 72) u96 96),(R Z6106 u74 74)⟩,⟨(R Z1631 u24 24),(R u63 Z3272 63),(R Z5089 u87 87),(R (R Z6732 u68 68) u74 74)⟩⟩,⟨⟨⟨Z585,(R Z7126 u74 74),Z585,Z585⟩,(R u38 Z2363 38),Z3716,(R Z5495 u87 87)⟩,⟨⟨(R (R (R Z885 u2 2) u20 20) u22 22),(R Z7664 u116 116),(R (R (R Z885 u2 2) u20 20) u22 22),(R (R (R Z885 u2 2) u20 20) u22 22)⟩,Z2806,(R (R Z4377 u90 90) u96 96),(R Z5739 u96 96)⟩,⟨Z1406,(R u127 Z3164 127),(R Z4910 u96 96),(R (R Z6198 u82 82) u99 99)⟩,⟨(R u38 Z1934 38),Z3359,(R (R Z5112 u90 90) u120 120),(R Z6766 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z6860 u68 68) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2189,Z3489,Z5168⟩,⟨⟨Z688,(R (R Z7199 u82 82) u116 116),Z688,Z688⟩,(R u127 (R u79 Z2446 79) 127),Z3793,(R Z5528 u90 90)⟩,⟨(R Z1151 u24 24),(R u113 Z2958 113),(R (R Z4753 u72 72) u87 87),(R Z5978 u68 68)⟩,⟨Z1499,(R u122 Z3222 122),(R Z4974 u90 90),(R Z6431 u108 108)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7005 u70 70) u99 99),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u42 Z2254 42),Z3543,(R (R Z5423 u87 87) u90 90)⟩,⟨⟨(R u15 Z732 15),(R Z7246 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3864,(R Z5572 u90 90)⟩,⟨Z1293,(R u127 Z3050 127),(R (R Z4812 u72 72) u87 87),(R Z6042 u70 70)⟩,⟨(R u86 Z1546 86),(R u127 Z3256 127),(R (R Z5009 u96 96) u120 120),(R Z6674 u108 108)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z7063 u74 74) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u42 Z2349 42),Z3620,(R (R Z5451 u87 87) u120 120)⟩,⟨⟨(R u15 Z764 15),(R Z7388 u108 108),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u113 Z2738 113),(R Z4077 u96 96),(R Z5650 u120 120)⟩,⟨Z1366,(R u122 Z3110 122),(R (R Z4855 u72 72) u96 96),(R (R Z6135 u74 74) u99 99)⟩,⟨Z1782,(R u127 Z3293 127),(R Z5097 u87 87),(R (R (R Z6739 u68 68) u74 74) u99 99)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z7147 u74 74) u108 108),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u42 Z2367 42),Z3729,(R Z5502 u87 87)⟩,⟨⟨Z917,(R Z7701 u99 99),Z917,Z917⟩,(R u127 Z2846 127),(R Z4417 u90 90),Z5823⟩,⟨(R Z1418 u20 20),Z3185,Z4917,(R (R Z6214 u82 82) u108 108)⟩,⟨(R Z2001 u40 40),Z3395,(R Z5116 u96 96),(R Z6812 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z6823 u68 68),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z3437,Z5132⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z7163 u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,Z2390,Z3758,(R (R Z5507 u87 87) u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z7727 u116 116),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4737 u72 72) u90 90),(R Z5860 u120 120)⟩,⟨(R (R Z1443 u90 90) u96 96),Z3201,(R Z4958 u87 87),Z6242⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z6905 u70 70) u82 82),(R u15 Z302 15),(R u15 Z302 15)⟩,Z2214,Z3500,Z5181⟩,⟨⟨Z695,(R Z7227 u82 82),Z695,Z695⟩,Z2477,Z3826,(R (R Z5536 u90 90) u96 96)⟩,⟨Z1238,(R u122 (R (R (R Z3016 u90 90) u106 106) u114 114) 122),(R Z4764 u72 72),(R Z5998 u68 68)⟩,⟨Z1506,(R u63 Z3238 63),(R Z4980 u96 96),(R Z6515 u108 108)⟩⟩,⟨⟨⟨(R u42 Z463 42),(R (R Z7040 u74 74) u82 82),(R u42 Z463 42),(R u42 Z463 42)⟩,Z2295,Z3575,(R (R Z5429 u87 87) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z7269 u82 82) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u49 Z2597 49),Z3875,(R Z5579 u90 90)⟩,⟨Z1302,(R u127 Z3062 127),(R (R Z4820 u72 72) u90 90),(R Z6078 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z3265 63),(R Z5044 u120 120),(R Z6691 u116 116)⟩⟩,⟨⟨⟨(R u79 Z545 79),(R (R Z7104 u74 74) u116 116),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u38 Z2356 38),Z3675,(R (R Z5459 u87 87) u96 96)⟩,⟨⟨(R u79 Z785 79),(R Z7575 u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2753,(R Z4179 u120 120),(R (R Z5660 u96 96) u120 120)⟩,⟨Z1394,(R u63 Z3140 63),(R Z4890 u72 72),(R Z6155 u74 74)⟩,⟨Z1871,Z3320,(R Z5102 u90 90),(R (R Z6753 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z6830 u68 68) u99 99),Z146,Z146⟩,(R (R Z2130 u97 97) u106 106),Z3456,(R Z5140 u96 96)⟩,⟨⟨(R u15 Z622 15),(R (R Z7170 u74 74) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z2400 u102 102) u106 106),Z3762,(R Z5517 u90 90)⟩,⟨⟨(R u86 Z1058 86),(R (R Z7843 u108 108) u116 116),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u122 (R u113 Z2940 113) 122),(R Z4743 u72 72),(R (R Z5955 u68 68) u70 70)⟩,⟨Z1464,(R u122 Z3209 122),(R (R Z4963 u87 87) u120 120),Z6318⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6913 u70 70) u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z2240 u99 99) u108 108),Z3519,(R Z5187 u120 120)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z7236 u82 82),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2503 u108 108),Z3831,(R (R Z5540 u90 90) u96 96)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u63 Z3025 63),(R (R Z4801 u72 72) u87 87),(R Z6015 u68 68)⟩,⟨Z1513,(R u63 Z3247 63),(R Z4991 u96 96),(R (R Z6582 u99 99) u108 108)⟩⟩,⟨⟨⟨(R u42 Z472 42),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u42 Z472 42),(R u42 Z472 42)⟩,Z2326,Z3613,(R (R Z5440 u87 87) u120 120)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2670 u20 20) u36 36),Z3881,(R (R Z5584 u90 90) u120 120)⟩,⟨Z1341,Z3080,(R (R Z4824 u72 72) u90 90),(R (R Z6091 u70 70) u116 116)⟩,⟨(R Z1628 u24 24),(R u63 Z3269 63),(R Z5054 u120 120),(R (R Z6720 u68 68) u70 70)⟩⟩,⟨⟨⟨Z579,(R (R Z7119 u74 74) u99 99),Z579,Z579⟩,(R u42 Z2360 42),Z3686,(R (R Z5463 u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7623 u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z2767 38),(R (R Z4327 u87 87) u96 96),(R Z5726 u96 96)⟩,⟨Z1400,(R u127 Z3154 127),(R Z4907 u90 90),(R Z6170 u82 82)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),Z3351,(R Z5109 u90 90),(R (R Z6760 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R Z6835 u68 68),(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,(R u42 Z2149 42),Z3465,(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u79 Z660 79),(R Z7184 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3767,(R (R Z5521 u90 90) u96 96)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R u113 Z2953 113),(R (R Z4748 u72 72) u120 120),(R (R Z5963 u68 68) u82 82)⟩,⟨Z1495,(R u122 Z3216 122),(R Z4967 u90 90),Z6418⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6977 u70 70) u108 108),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2248,Z3536,(R (R Z5418 u87 87) u90 90)⟩,⟨⟨(R u15 Z726 15),(R (R Z7243 u82 82) u108 108),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u113 Z2530 113),Z3860,(R Z5562 u90 90)⟩,⟨Z1289,(R u63 Z3037 63),(R (R Z4809 u72 72) u87 87),(R (R Z6030 u70 70) u74 74)⟩,⟨(R u86 Z1534 86),(R u127 Z3252 127),(R Z5006 u96 96),(R (R Z6591 u99 99) u116 116)⟩⟩,⟨⟨⟨Z512,(R Z7055 u74 74),Z512,Z512⟩,Z2345,Z3617,(R Z5446 u87 87)⟩,⟨⟨(R u15 Z761 15),(R Z7327 u108 108),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2727 113),Z4051,(R (R Z5605 u96 96) u120 120)⟩,⟨Z1355,(R Z3094 u58 58),(R (R Z4851 u72 72) u96 96),(R Z6110 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3273 63),(R Z5090 u87 87),(R (R Z6735 u68 68) u74 74)⟩⟩,⟨⟨⟨Z587,(R (R Z7141 u74 74) u99 99),Z587,Z587⟩,Z2364,Z3718,(R (R Z5496 u87 87) u120 120)⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u22 22),(R Z7678 u108 108),(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,(R u63 Z2814 63),(R (R Z4379 u90 90) u96 96),(R Z5748 u96 96)⟩,⟨Z1407,(R u127 Z3165 127),Z4913,(R (R Z6199 u82 82) u99 99)⟩,⟨(R u38 Z1944 38),Z3392,(R Z5113 u90 90),(R Z6768 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R (R Z6874 u68 68) u108 108),(R u1 Z211 1),(R u1 Z211 1)⟩,Z2191,Z3493,(R Z5169 u120 120)⟩,⟨⟨Z689,(R Z7215 u82 82),Z689,Z689⟩,(R u127 (R u79 Z2447 79) 127),Z3794,(R (R Z5529 u90 90) u120 120)⟩,⟨(R Z1153 u24 24),(R u122 Z2992 122),(R (R Z4754 u72 72) u90 90),(R Z5979 u68 68)⟩,⟨Z1500,Z3227,(R Z4975 u90 90),(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z7006 u70 70) u99 99) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u42 Z2255 42),Z3557,(R (R Z5425 u87 87) u90 90)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7260 u82 82) u99 99) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2542 49),Z3866,(R Z5573 u90 90)⟩,⟨Z1294,(R u127 Z3051 127),(R (R Z4813 u72 72) u90 90),(R Z6050 u70 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R u127 Z3257 127),(R Z5010 u96 96),(R Z6675 u108 108)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7065 u74 74) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u38 Z2350 38),Z3642,(R Z5452 u87 87)⟩,⟨⟨(R u15 Z765 15),(R Z7420 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u113 Z2739 113),(R Z4079 u96 96),(R Z5655 u96 96)⟩,⟨Z1369,(R (R Z3122 u108 108) u116 116),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z6138 u74 74)⟩,⟨(R Z1786 u36 36),(R u127 Z3296 127),(R Z5098 u87 87),(R (R Z6742 u68 68) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R Z7149 u74 74) u116 116),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,(R u38 Z2368 38),Z3733,(R (R Z5503 u87 87) u120 120)⟩,⟨⟨(R Z940 u20 20),(R (R Z7702 u99 99) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u127 Z2849 127),(R Z4419 u90 90),Z5853⟩,⟨(R u84 Z1428 84),Z3186,(R Z4918 u120 120),(R (R Z6215 u82 82) u108 108)⟩,⟨(R Z2002 u40 40),Z3397,Z5121,(R (R Z6813 u68 68) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6824 u68 68) u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2083,Z3451,Z5134⟩,⟨⟨Z618,(R (R (R Z7164 u74 74) u108 108) u116 116),Z618,Z618⟩,(R (R Z2395 u102 102) u106 106),Z3759,(R Z5508 u87 87)⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R Z7730 u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,(R (R Z2884 u24 24) u40 40),(R Z4738 u72 72),Z5865⟩,⟨Z1447,(R Z3202 u58 58),(R Z4960 u87 87),(R Z6258 u99 99)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z6906 u70 70) u82 82),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z2236 u99 99) u108 108),Z3501,Z5183⟩,⟨⟨Z696,(R (R Z7229 u82 82) u99 99),Z696,Z696⟩,(R Z2478 u40 40),Z3827,(R (R Z5537 u90 90) u96 96)⟩,⟨Z1260,(R u122 (R (R (R Z3017 u90 90) u106 106) u114 114) 122),(R Z4767 u72 72),(R Z6006 u68 68)⟩,⟨Z1507,(R u63 Z3239 63),Z4987,(R Z6570 u99 99)⟩⟩,⟨⟨⟨Z465,(R (R Z7041 u74 74) u82 82),Z465,Z465⟩,Z2317,Z3581,(R (R Z5430 u87 87) u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z7279 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 Z2598 49),Z3877,(R (R Z5581 u90 90) u120 120)⟩,⟨Z1305,(R u127 Z3063 127),(R (R Z4821 u72 72) u90 90),(R (R Z6082 u70 70) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u63 Z3266 63),Z5045,(R Z6702 u116 116)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z7107 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z2357 38),Z3680,(R (R Z5460 u87 87) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z7583 u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2755,(R (R Z4313 u87 87) u90 90),(R Z5661 u96 96)⟩,⟨Z1395,(R u127 Z3151 127),(R Z4892 u72 72),(R (R Z6158 u74 74) u116 116)⟩,⟨(R u38 Z1873 38),Z3325,(R Z5103 u90 90),(R (R Z6756 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),(R Z6831 u68 68),(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,(R (R (R Z2133 u73 73) u97 97) u106 106),Z3458,(R Z5142 u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z7177 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3763,(R (R Z5518 u90 90) u120 120)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R u122 (R u113 Z2943 113) 122),(R Z4745 u72 72),(R (R Z5958 u68 68) u74 74)⟩,⟨Z1465,(R u122 Z3210 122),(R Z4964 u87 87),Z6326⟩⟩,⟨⟨⟨Z354,(R (R (R Z6914 u70 70) u82 82) u116 116),Z354,Z354⟩,(R u42 Z2243 42),Z3521,Z5188⟩,⟨⟨(R Z721 u70 70),(R (R Z7239 u82 82) u99 99),(R Z721 u70 70),(R Z721 u70 70)⟩,(R u49 Z2512 49),Z3832,(R (R Z5541 u90 90) u96 96)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R u63 Z3030 63),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z6018 u68 68) u116 116)⟩,⟨Z1516,(R u127 Z3248 127),(R Z4999 u120 120),(R (R Z6583 u99 99) u108 108)⟩⟩,⟨⟨⟨(R u42 Z475 42),(R (R Z7049 u74 74) u82 82),(R u42 Z475 42),(R u42 Z475 42)⟩,Z2328,Z3614,(R Z5441 u87 87)⟩,⟨⟨(R u79 Z752 79),(R (R Z7285 u82 82) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2671 u20 20) u36 36),Z3885,(R (R Z5585 u90 90) u120 120)⟩,⟨Z1349,Z3091,(R (R Z4825 u72 72) u90 90),(R (R Z6102 u74 74) u82 82)⟩,⟨Z1629,(R u63 Z3270 63),(R Z5055 u120 120),(R (R (R Z6728 u68 68) u70 70) u116 116)⟩⟩,⟨⟨⟨Z580,(R (R Z7123 u74 74) u108 108),Z580,Z580⟩,(R u42 Z2361 42),Z3688,(R Z5484 u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7624 u108 108) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u86 Z2788 86),(R Z4353 u87 87),(R Z5730 u96 96)⟩,⟨Z1401,(R u127 Z3162 127),Z4908,(R Z6174 u82 82)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u102 102),Z3352,(R Z5110 u90 90),(R (R (R Z6761 u68 68) u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R Z6836 u68 68) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R u42 Z2159 42) u58 58),Z3467,(R Z5146 u96 96)⟩,⟨⟨Z671,(R (R Z7185 u82 82) u116 116),Z671,Z671⟩,(R u127 (R u79 Z2437 79) 127),Z3769,(R Z5526 u90 90)⟩,⟨(R u86 (R (R Z1127 u70 70) u82 82) 86),(R u113 Z2955 113),(R Z4749 u72 72),(R Z5966 u68 68)⟩,⟨Z1496,(R u122 Z3220 122),(R (R Z4968 u90 90) u96 96),Z6426⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z6987 u70 70) u108 108),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2249,Z3540,(R (R Z5419 u87 87) u90 90)⟩,⟨⟨(R u15 Z728 15),(R Z7244 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u113 Z2531 113),Z3861,(R (R Z5563 u90 90) u120 120)⟩,⟨Z1290,(R u127 Z3045 127),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z6031 u70 70) u74 74)⟩,⟨(R u86 Z1535 86),(R u127 Z3253 127),(R Z5007 u96 96),(R Z6610 u108 108)⟩⟩,⟨⟨⟨(R u15 Z513 15),(R Z7057 u74 74),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2347,Z3618,(R Z5449 u87 87)⟩,⟨⟨(R u15 Z762 15),(R Z7329 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u113 Z2731 113),(R Z4065 u90 90),(R Z5606 u96 96)⟩,⟨Z1356,Z3096,(R (R Z4853 u72 72) u96 96),(R Z6118 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3274 63),(R (R Z5091 u87 87) u96 96),(R (R Z6736 u68 68) u74 74)⟩⟩,⟨⟨⟨Z588,(R (R (R Z7142 u74 74) u99 99) u116 116),Z588,Z588⟩,(R u42 (R u38 Z2365 38) 42),Z3719,(R Z5497 u87 87)⟩,⟨⟨(R (R Z888 u2 2) u20 20),(R (R Z7679 u108 108) u116 116),(R (R Z888 u2 2) u20 20),(R (R Z888 u2 2) u20 20)⟩,(R u63 Z2815 63),(R Z4413 u90 90),(R Z5749 u96 96)⟩,⟨Z1410,(R u127 Z3166 127),Z4915,(R Z6202 u82 82)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),Z3393,(R Z5114 u90 90),(R Z6807 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2203,Z3495,Z5178⟩,⟨⟨Z692,(R Z7216 u82 82),Z692,Z692⟩,Z2454,Z3799,(R Z5530 u90 90)⟩,⟨(R Z1154 u24 24),(R u122 (R (R Z3012 u106 106) u114 114) 122),(R (R Z4757 u72 72) u96 96),(R Z5987 u68 68)⟩,⟨Z1501,(R u63 Z3232 63),(R (R Z4976 u90 90) u120 120),(R Z6473 u108 108)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u42 Z2258 42),Z3563,(R (R Z5426 u87 87) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z7261 u82 82) u99 99),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2545 49),Z3868,(R (R Z5574 u90 90) u120 120)⟩,⟨Z1296,(R u127 Z3056 127),(R (R Z4814 u72 72) u90 90),(R (R Z6066 u70 70) u99 99)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3259 127),(R Z5011 u96 96),(R (R Z6678 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R (R Z7079 u74 74) u116 116),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u42 (R u38 Z2353 38) 42),Z3647,(R Z5453 u87 87)⟩,⟨⟨(R u15 Z766 15),Z7567,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u113 Z2743 113),(R Z4133 u90 90),(R Z5657 u96 96)⟩,⟨Z1390,Z3124,(R (R Z4857 u72 72) u96 96),(R Z6146 u74 74)⟩,⟨(R Z1787 u36 36),Z3317,(R (R Z5099 u87 87) u120 120),(R (R (R Z6743 u68 68) u74 74) u108 108)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R Z7150 u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z2377,Z3735,(R Z5504 u87 87)⟩,⟨⟨(R Z941 u20 20),(R Z7707 u108 108),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R Z2855 u87 87) u120 120),Z4679,(R Z5857 u120 120)⟩,⟨(R u84 Z1429 84),(R Z3198 u58 58),(R (R Z4952 u87 87) u90 90),(R Z6219 u82 82)⟩,⟨(R u104 Z2006 104),Z3399,Z5126,(R Z6816 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14416 ok14416)
