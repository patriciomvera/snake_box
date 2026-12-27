import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 115461539430482) (lf 57349)) (node (lf 417827) (lf 981891931620196380) (lf 90165859614756) (lf 417827)) (node (lf 127007486189767) (lf 1008916274136809496) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 8265123247394833252438) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 8560054936911655288840) (lf 79791760605864921497911300)) (node (lf 15906349221) (lf 963875884313002048) (lf 93464394498090) (lf 15906349221)) (node (lf 7315480589) (lf 8855401011470265925660) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930661) (lf 122606955347980) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 3539287) (lf 1044925280483049484) (lf 14161207443)) (node (lf 1098981675520901284) (lf 927820693310210064) (lf 909830484728037436) (lf 1098981675520901284)) (node (lf 134155184259220) (lf 9297996778346138517550) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104933028083) (lf 122606552907812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537319477261) (lf 107212047581200) (lf 6789140490831622602772) (lf 33537319477261)) (node (lf 35738222026781) (lf 8265105194513416765456) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369885) (lf 9150666026733141884986) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 909832140437930040) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 17249050873) (lf 1062977068226936936) (lf 1335431)) (node (lf 56628003282983) (lf 117658683621416) (lf 1098968476817227812) (lf 56628003282983)) (node (lf 57729259987013) (lf 1117012562409111576) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9298276029010826690656) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3359023) (lf 7305757404690416893960) (lf 5033287691)) (node (lf 131403384971431) (lf 1080973869248479267) (lf 1044932977064706098) (lf 131403384971431)) (node (lf 100949364644899552838074382) (lf 864791188308672552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 115455096930316) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286293) (lf 3539297) (lf 828760191729549324) (lf 1286293)) (node (lf 135802102669491) (lf 9297861653864642740240) (lf 1098987168514752580) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 8264979114614571089974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 1004400584578973734) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 1008913528579162128) (lf 945837291111743508) (lf 8117414157133615939732)) (node (lf 1581245) (lf 900805692213133336) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 8265105220901695832128) (lf 778319) (lf 778319)) (node (lf 70926889558077) (lf 1004411581171810364) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 1044909887320064008) (lf 2483200005)) (node (lf 31338833174565) (lf 981880387217866798) (lf 828753595465138214) (lf 31338833174565)) (node (lf 7047028745) (lf 6862972507520915324956) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 860280996443275272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301985295) (lf 3391803) (lf 909801897425715208) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 1080981569252753494) (lf 891813885987291192) (lf 11289920813158002606098)) (node (lf 7584096335) (lf 963875879145439272) (lf 7584096335) (lf 7584096335)) (node (lf 16175194349) (lf 134155384815628) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 3539313) (lf 891816085010481164) (lf 13745439023113)) (node (lf 66524279136297) (lf 8855220860888101011472) (lf 1062970465587003460) (lf 66524279136297)) (node (lf 1794139) (lf 8265069186607118663734) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 122606955561002) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269911) (lf 109955994902552) (lf 8707610890496253411364) (lf 1269911)) (node (lf 1564859) (lf 136347495235608) (lf 1564859) (lf 1564859)) (node (lf 827427) (lf 8265069196502723313736) (lf 827427) (lf 827427)) (node (lf 141304224522429) (lf 115461539381316) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 8117306057544056471560) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 1080971125167358006) (lf 990883183661187110) (lf 10994736874783047434250)) (node (lf 120410416439435) (lf 9298023790048298139676) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 122604674023432) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715081) (lf 3260741) (lf 828743699054886924) (lf 10805715081)) (node (lf 12685041813) (lf 1117015860944044099) (lf 8560280143281303289912) (lf 12685041813)) (node (lf 12470404365078690807826) (lf 1008923970718318632) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577896691) (lf 81370236518420) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107389979) (lf 3219847) (lf 1062958370958917644) (lf 6107389979)) (node (lf 32439015923739) (lf 8855301925681393827856) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 7896107285733515526202) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 105015306551346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 4362346521) (lf 138551552344088) (lf 828752497295687716) (lf 4362346521)) (node (lf 565315) (lf 927843783054671896) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298239987019668127816) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 134155384815684) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 90119) (lf 9445859000902036996286) (lf 1062972121699680338) (lf 90119)) (node (lf 1466531) (lf 1116982328255512604) (lf 1098968476817063972) (lf 1466531)) (node (lf 127007083520135) (lf 963883575726948376) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 8855446079352376918102) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499207) (lf 3309861) (lf 7305712368694143107080) (lf 110510650499207)) (node (lf 61026049810471) (lf 1080969474624847936) (lf 8707908131370195288106) (lf 61026049810471)) (node (lf 893021) (lf 9298140883638609985564) (lf 893021) (lf 893021)) (node (lf 16175177963) (lf 101161445556236) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 801731996492808204) (lf 7748434236364146507923)) (node (lf 1098981675520786580) (lf 1080943082922508304) (lf 1044938474623008828) (lf 1098981675520786580)) (node (lf 48934106587207) (lf 9298023799943902789678) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549875) (lf 1004413778584485924) (lf 16980549875) (lf 16980549875))) (node (node (lf 51131384569869) (lf 783705504496336912) (lf 7748371182666264117268) (lf 51131384569869)) (node (lf 1423172670715281436) (lf 8265123208911926280208) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16980353243) (lf 8043681241621995257920) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 101161445818424) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 17249018097) (lf 1099008064269221996) (lf 1597579)) (node (lf 56628003266567) (lf 123156241842216) (lf 9003074047650059616292) (lf 56628003266567)) (node (lf 4899528713) (lf 1117024657037197336) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 105015709261880) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3522863) (lf 8560136001704948105224) (lf 13624270987)) (node (lf 1974447) (lf 1117002671837872200) (lf 7748524321546269409330) (lf 1974447)) (node (lf 1071978770998051014) (lf 1080963973643681832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 14965997580) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910023) (lf 3309923) (lf 945853783786012684) (lf 1677910023)) (node (lf 100617327796375) (lf 900799095143464976) (lf 1044946171204288580) (lf 100617327796375)) (node (lf 66526963769431) (lf 8043645207327418089526) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 91265841004582) (lf 7986896983) (lf 7986896983))) (node (node (lf 270363) (lf 1134996725959720976) (lf 1098959680724041748) (lf 270363)) (node (lf 16980123837) (lf 1116978477548142616) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 8265123235300205346880) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 990895278490615868) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 6936642379230459625480) (lf 11074084997)) (node (lf 57728185999399) (lf 1116988376039227438) (lf 8707691956389057855526) (lf 57728185999399)) (node (lf 13490503816) (lf 7379535384781250838556) (lf 13490503816) (lf 13490503816)) (node (lf 136905372803301) (lf 860290892048072712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892722831) (lf 3277117) (lf 1044909887320686600) (lf 13892722831)) (node (lf 16308953267) (lf 1117010368419266646) (lf 1044936275599589432) (lf 16308953267)) (node (lf 925769) (lf 1116998268757737512) (lf 925769) (lf 925769)) (node (lf 17248952557) (lf 860285395295158292) (lf 17248952557) (lf 17248952557))) (node (node (lf 48929945329673) (lf 3309941) (lf 1044938474622779404) (lf 48929945329673)) (node (lf 66524816023577) (lf 8264961079325340647440) (lf 8707773038774536716358) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 8855446061760190873654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393817) (lf 1062954526829281322) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1237135) (lf 117660831105048) (lf 765702102512386084) (lf 1237135)) (node (lf 35738222010401) (lf 1080959575597105176) (lf 35738222010401) (lf 35738222010401)) (node (lf 942147) (lf 8265105225299742343240) (lf 942147) (lf 942147)) (node (lf 139104127525053) (lf 6376063044) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 6272640657369000624136) (lf 13355835527)) (node (lf 15772016811) (lf 864793393975787578) (lf 8707773021182350671910) (lf 15772016811)) (node (lf 981897982089117834) (lf 8265042150715703230492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 1062954524547579912) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 3211591) (lf 1062930883167813644) (lf 1812111379)) (node (lf 16443138197) (lf 1117024659922944112) (lf 891816085010546748) (lf 16443138197)) (node (lf 16309215443) (lf 1008926169741606952) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1062972117538930708) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698127515) (lf 3441021) (lf 1044946171204288524) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 7896107262643771342864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 8265069188806141919290) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 1044940128856637490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6510092321) (lf 819744752848519196) (lf 9002839860469435924516) (lf 6510092321)) (node (lf 1630403) (lf 1135009369000722456) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8855401038958056620110) (lf 1597603) (lf 1597603)) (node (lf 909407) (lf 122608834773062) (lf 909407) (lf 909407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067553) (lf 122610311200856) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 95668450738216) (lf 7748542328248197529636) (lf 10773348921001831055364)) (node (lf 8486466157489772093634) (lf 1117005965339246616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 8855446081551400173658) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 3375401) (lf 828737102790721544) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1135012670153392192) (lf 846774591044419634) (lf 11142328850567594852366)) (node (lf 6241689613) (lf 9150666010240467468316) (lf 6241689613) (lf 6241689613)) (node (lf 16980517101) (lf 12818350092) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182728842672787832836) (lf 3473755) (lf 909818389160312844) (lf 10182728842672787832836)) (node (lf 65424767508519) (lf 6420169578360718196752) (lf 8707854098070271393852) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 9298059828740921819182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980582645) (lf 990896932388569124) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663780156267462668) (lf 864780748316999696) (lf 747678906567671828) (lf 85837127663780156267462668)) (node (lf 12953559227) (lf 9298167898639304491024) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 9298059838636526469184) (lf 15101304989) (lf 15101304989)) (node (lf 16846315707) (lf 1044936275599810616) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 17248952513) (lf 747672307484426248) (lf 1089541)) (node (lf 100617059360903) (lf 136350381572136) (lf 8560054953404329705510) (lf 100617059360903)) (node (lf 5973286981) (lf 864776894657396764) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 129755190755423) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 909820593553129611) (lf 3309875) (lf 909801896486141960) (lf 909820593553129611)) (node (lf 1974465) (lf 963883583041880142) (lf 8707908135768241799218) (lf 1974465)) (node (lf 8781650092016033906830) (lf 900822184887795752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 127556167467020) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659591) (lf 3260777) (lf 101159633616908) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 1008885487810969616) (lf 1044950569250865220) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 9298023804341949300790) (lf 66526426882073) (lf 66526426882073)) (node (lf 113038991888536552793096246) (lf 1004423674323501094) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 778267) (lf 10939072536) (lf 6272640672762163413028) (lf 778267)) (node (lf 16980091037) (lf 102258474024984) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 8855446067257749012544) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672121417788) (lf 1098983325056270396) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 6125057697579801018376) (lf 1006706695)) (node (lf 57727112224777) (lf 878307492667850806) (lf 7748479278952925855782) (lf 57727112224777)) (node (lf 15570903176) (lf 9150422815860589019164) (lf 15570903176) (lf 15570903176)) (node (lf 9150666052579048063176) (lf 122604673859592) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892706439) (lf 3440961) (lf 9003001974662858768392) (lf 13892706439)) (node (lf 133603213631667) (lf 1008926176385433690) (lf 8560181064089500958776) (lf 133603213631667)) (node (lf 925713) (lf 1008916274136809512) (lf 925713) (lf 925713)) (node (lf 7986913395) (lf 860290892853379092) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252200188107210772) (lf 3375481) (lf 111055641018380) (lf 84628054252200188107210772)) (node (lf 12953526455) (lf 7084387473004291375120) (lf 1062960569982320714) (lf 12953526455)) (node (lf 138003542139091) (lf 9298276005921082507318) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 860290894866645042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826959) (lf 123151745310744) (lf 7305712384087305895972) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 900819985864507416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 8265123239698251857992) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 127556167467076) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 747672310840082440) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 1008908582051905594) (lf 9003056034351061729318) (lf 8633913991695749628042)) (node (lf 614469) (lf 7896134290838605381660) (lf 614469) (lf 614469)) (node (lf 16040943819) (lf 81370235961356) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422773267) (lf 3359055) (lf 828752495148040204) (lf 3422773267)) (node (lf 12416491669) (lf 1135043458626453624) (lf 990895278289092668) (lf 12416491669)) (node (lf 133605361377491) (lf 1080987063388209192) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 860285396368900132) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111115) (lf 3359103) (lf 120952453791756) (lf 14698111115)) (node (lf 138001260109979) (lf 9150485859658302554128) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 9150548933142830039098) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 1099000916571226162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12953329809) (lf 900809546141335580) (lf 846766895805202468) (lf 12953329809)) (node (lf 1630279) (lf 981890277923356696) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8855419053356566134862) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 1062972120894373958) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 8658034753) (lf 134155384815704) (lf 1335429)) (node (lf 1876133) (lf 105557613084712) (lf 8707773020082839044132) (lf 1876133)) (node (lf 8486466157489704943750) (lf 1080981565829988376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 9298239996915272777818) (lf 6912794663) (lf 6912794663))) (node (node (lf 1812045835) (lf 3244331) (lf 8560117987306438590472) (lf 1812045835)) (node (lf 11745419407) (lf 981894680869027912) (lf 8707709977384637136946) (lf 11745419407)) (node (lf 5302214727) (lf 864786790262095912) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 122608834625548) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243008891927830532) (lf 3375457) (lf 1098969576328445964) (lf 1243008891927830532)) (node (lf 93696104730989123407855638) (lf 7379400270195359711248) (lf 945864778902454340) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 9150666020136072118318) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 1062939679261450276) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 963859940119330832) (lf 828743699860488212) (lf 121506840682645)) (node (lf 12685107357) (lf 85764591550488) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 8855365002464456196160) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 1098983324787834936) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 909801896485683208) (lf 4630585349)) (node (lf 1035927981531652258) (lf 837765199141748782) (lf 7453286337776762372134) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 1008892084880736284) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 1004384089891045384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301739535) (lf 3506487) (lf 1062924286098440200) (lf 5301739535)) (node (lf 32439284424723) (lf 1117005970372755534) (lf 8117414170323392626744) (lf 32439284424723)) (node (lf 647185) (lf 1116994970222805032) (lf 647185) (lf 647185)) (node (lf 7584211053) (lf 129749620613132) (lf 7584211053) (lf 7584211053))) (node (node (lf 12282159239) (lf 3285391) (lf 1044936275599491084) (lf 12282159239)) (node (lf 35737953558569) (lf 6862972500923845558288) (lf 127550328864836) (lf 35737953558569)) (node (lf 66526426767385) (lf 8855337975369133785142) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712130743) (lf 860288695306485802) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319063) (lf 107214597963800) (lf 7453232293481722200100) (lf 1319063)) (node (lf 516155) (lf 117653515862040) (lf 516155) (lf 516155)) (node (lf 140752589668512) (lf 9298239982621621616704) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067049149) (lf 111063492804676) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764917767) (lf 3490065) (lf 6936714436824497684488) (lf 4764917767)) (node (lf 10920940896786378424328) (lf 981884785264377910) (lf 8707709970787567370278) (lf 10920940896786378424328)) (node (lf 58829979639883) (lf 8043645193033766928412) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465800) (lf 909801897895477256) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973577) (lf 3547567) (lf 738671705165299724) (lf 1140973577)) (node (lf 12416606373) (lf 1135026965952036954) (lf 945857082723811384) (lf 12416606373)) (node (lf 7584096273) (lf 963883575726948392) (lf 7584096273) (lf 7584096273)) (node (lf 7986896979) (lf 122605479165972) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269787) (lf 3473785) (lf 127550328700940) (lf 1269787)) (node (lf 136352328261814) (lf 7600923328666862616592) (lf 1099005860212703320) (lf 136352328261814)) (node (lf 138003542139035) (lf 8265006138411358617658) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 891817741525762098) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214830097) (lf 136347495194648) (lf 8707664933691781955620) (lf 2214830097)) (node (lf 12953526433) (lf 1116992771199516696) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 8855446071655795523656) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 129749620613188) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 9002758780282980319240) (lf 40134926016521)) (node (lf 15906201765) (lf 1116999922454822970) (lf 8560118005998136262698) (lf 15906201765)) (node (lf 6241738821) (lf 9150512887853136592924) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 122606552645644) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3293523) (lf 909817289648668684) (lf 10403094675)) (node (lf 16443220133) (lf 819734300642705424) (lf 7453376421863937851452) (lf 16443220133)) (node (lf 16443400341) (lf 1135039055815114792) (lf 16443400341) (lf 16443400341)) (node (lf 1675407239156768882) (lf 860290893927120932) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 15944730714125) (lf 3539327) (lf 1062977062656868364) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 8265069165716397735952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 9298140900131284402234) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 101161445654584) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 927827290380328988) (lf 9002857874867945439268) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 1135012667535654936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 9150593980134220103758) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90117) (lf 2023615) (lf 122609640079442) (lf 90117)) (node (lf 1351843) (lf 1008895937198424092) (lf 990882084149559332) (lf 1351843)) (node (lf 113812943986823) (lf 1080973869248479256) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906709733) (lf 8855419057754612645974) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 8707628889501600137224) (lf 79791760605869319544422404)) (node (lf 129754989936804) (lf 981890282822516800) (lf 1044928579018194986) (lf 129754989936804)) (node (lf 761925) (lf 9150548916650155622428) (lf 761925) (lf 761925)) (node (lf 8389533805) (lf 105015306240012) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3178841) (lf 1062939679260966924) (lf 12013756563)) (node (lf 1098981675520901268) (lf 963849490866044944) (lf 8117477222917199183932) (lf 1098981675520901268)) (node (lf 16376283284) (lf 8265006131814288850990) (lf 16376283284) (lf 16376283284)) (node (lf 16712114419) (lf 891817740586237988) (lf 16712114419) (lf 16712114419))) (node (node (lf 33537050976269) (lf 734172510832263184) (lf 6936714443421567451156) (lf 33537050976269)) (node (lf 68723839311931) (lf 8855401004873196158992) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305051) (lf 9298239979323086733370) (lf 15101305051) (lf 15101305051)) (node (lf 8255332443) (lf 1004413779926663224) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597575) (lf 17249050865) (lf 1062977062656868447) (lf 1597575)) (node (lf 30239321546759) (lf 117660831105064) (lf 8560280132286187012132) (lf 30239321546759)) (node (lf 40136939708425) (lf 1080987063388209176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9298276037806919712880) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3440943) (lf 7453331357280361742344) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1080973872671359048) (lf 1062947375842623538) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 900819985864507432) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 122609640030220) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220741) (lf 3162467) (lf 846774590507466764) (lf 1220741)) (node (lf 101717107859607) (lf 783705503087001616) (lf 945866977925742660) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 9150422830154240180278) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147495) (lf 1004403883113906214) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282853224602) (lf 1080953530431176720) (lf 81369766592532) (lf 990895282853224602)) (node (lf 12953559197) (lf 927827290380009496) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 8855401031261475225664) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 1004418178241675324) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1062924286097981448) (lf 4630683653)) (node (lf 22542605918217) (lf 1008901984982138926) (lf 828753596807315494) (lf 22542605918217)) (node (lf 57730333745161) (lf 7084369465202851627036) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 860285394489851912) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956875) (lf 3440955) (lf 8707773004689676255240) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1080981571400237142) (lf 909828284765208632) (lf 11289920815357025861650)) (node (lf 6510206993) (lf 981890277923356712) (lf 6510206993) (lf 6510206993)) (node (lf 16175194345) (lf 1004392886789505044) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619751945) (lf 3178869) (lf 909830483788398604) (lf 18143619751945)) (node (lf 66524279136281) (lf 9150368766067990708240) (lf 1062977062656868420) (lf 66524279136281)) (node (lf 51133398278219) (lf 8855364996966898057270) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 891817740988891178) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269903) (lf 109964249595928) (lf 9002758795676143108132) (lf 1269903)) (node (lf 1564855) (lf 138546786926616) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 8855365006862502707272) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 115455096930372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 8560027915313891016712) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 1116992774085738550) (lf 1044926379994939430) (lf 10994736881380117200906)) (node (lf 129206509461643) (lf 7600959364060951412764) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960491) (lf 990896930509520904) (lf 7449960491) (lf 7449960491))) (node (node (lf 87970662170760) (lf 3293509) (lf 846758097832804364) (lf 87970662170760)) (node (lf 16443220147) (lf 1117015865977405536) (lf 8707854095871248138296) (lf 16443220147)) (node (lf 12470512451469747699730) (lf 1080981565829988392) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846332147) (lf 122605479329812) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361555) (lf 3375485) (lf 945866977925742604) (lf 10537361555)) (node (lf 67623924949035) (lf 9150449830861283524624) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 8265042167208377647162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 122607492595762) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830169) (lf 89620666974236) (lf 8117396144929766834212) (lf 6509830169)) (node (lf 581699) (lf 963872580610506776) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9298276015816687157320) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 1004413780866187334) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155655) (lf 2105473) (lf 1098993770618060882) (lf 155655)) (node (lf 1351717) (lf 1116999920441557020) (lf 7453376408669798318116) (lf 1351717)) (node (lf 127008023109831) (lf 981897974504865816) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 9150593984532266614870) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 3326245) (lf 8560090965708674318344) (lf 110510650499205)) (node (lf 61026049810447) (lf 1080971125838446656) (lf 828760192534904882) (lf 61026049810447)) (node (lf 761869) (lf 8855446047466539712540) (lf 761869) (lf 761869)) (node (lf 16980484331) (lf 122607894986764) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 3342681) (lf 828753594659684364) (lf 1220629)) (node (lf 1499191) (lf 1116971880478343184) (lf 1062952873400926268) (lf 1499191)) (node (lf 65426915254343) (lf 7896107279136445759534) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007283) (lf 945860936114782244) (lf 2007283) (lf 2007283))) (node (node (lf 85837127537679366701088780) (lf 819744752043212816) (lf 738671708655091732) (lf 85837127537679366701088780)) (node (lf 1423205656265465914) (lf 8855419019271705673744) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832853149) (lf 8265042170506912530496) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 122607895248952) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 17249018081) (lf 1099008066416705644) (lf 1335443)) (node (lf 56628540137479) (lf 123158389325864) (lf 6936741474914936373286) (lf 56628540137479)) (node (lf 57730333745223) (lf 1135039055815114776) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 12818571332) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3162419) (lf 8707709954294892953608) (lf 11476885643)) (node (lf 12953444497) (lf 1135017068199903304) (lf 9002920932959310135346) (lf 12953444497)) (node (lf 999912930287337614) (lf 1116992771199516712) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 120959097602060) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 3342691) (lf 97862440861708) (lf 3691192343)) (node (lf 135801968418983) (lf 927820693310341136) (lf 1062960569982206020) (lf 135801968418983)) (node (lf 53332287348761) (lf 8265006136212335362102) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 122606687125542) (lf 7986798679) (lf 7986798679))) (node (node (lf 270359) (lf 1135014318145765392) (lf 1062930883168370708) (lf 270359)) (node (lf 139101174472861) (lf 1134992876326060056) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 8855419045659984740416) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 1044940129527726140) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 666607516205088776) (lf 11074183301)) (node (lf 57727112241161) (lf 1135002774548742190) (lf 9002839861568947552294) (lf 57727112241161)) (node (lf 127556839325832) (lf 7600896313666168111132) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388489) (lf 1004406080123928584) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3350935) (lf 1062924286098604040) (lf 11745222795)) (node (lf 12550824083) (lf 1135024764781297750) (lf 1062950674377506872) (lf 12550824083)) (node (lf 598033) (lf 1135012667535654952) (lf 598033) (lf 598033)) (node (lf 17248952553) (lf 1004400583371014164) (lf 17248952553) (lf 17248952553))) (node (node (lf 48932092846101) (lf 3342709) (lf 1062952873400696844) (lf 48932092846101)) (node (lf 66524279021593) (lf 8855256889685120040976) (lf 1044943972181147718) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 9150593966940080570422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295513) (lf 1062972119015325738) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1564823) (lf 119859854393368) (lf 8560054952304818077732) (lf 1564823)) (node (lf 70922862567481) (lf 1116988373152940056) (lf 70922862567481) (lf 70922862567481)) (node (lf 106994141370981130044981282) (lf 8855401035659521736776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 14965997636) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 6789149491433807593480) (lf 11208417415)) (node (lf 12550758539) (lf 878307492936286266) (lf 1044926379995103270) (lf 12550758539)) (node (lf 1053955576127045770) (lf 8855337961075482624028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1098983321566609416) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3260743) (lf 1098959680723648524) (lf 3422724115)) (node (lf 12685090981) (lf 1117024662070427760) (lf 909830483788464188) (lf 12685090981)) (node (lf 14430134419) (lf 1080983764853276712) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1099000914557960212) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627475) (lf 3473789) (lf 1062960569982205964) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 8043681215233716191248) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 9298086856935755857978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 1062954527366152242) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805813393) (lf 878301993364799516) (lf 846766894463025188) (lf 10805813393)) (node (lf 1663171) (lf 900825483422728216) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 9150548944137946316878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 1044943978019749958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 8658067521) (lf 127550328922200) (lf 1106053)) (node (lf 10773348921001831055364) (lf 100066497314856) (lf 909817290588504100) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 1135020364117164056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 9150593986731289870426) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960827576454) (lf 3424553) (lf 7305739390291907379208) (lf 109960827576454)) (node (lf 11142328850567594819598) (lf 927851487487967304) (lf 7305757427780161077298) (lf 11142328850567594819598)) (node (lf 7315431437) (lf 9298239962830412316700) (lf 7315431437) (lf 7315431437)) (node (lf 16980484325) (lf 6375899148) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243008891927830546) (lf 3490139) (lf 91265370996748) (lf 1243008891927830546)) (node (lf 65424633258023) (lf 6715317483540607893520) (lf 9003056046445689634876) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 8265105211006091182126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 990882084351082532) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127663781805736230924) (lf 878307490117713936) (lf 747678907909849108) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 9150666003643397701648) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218653) (lf 7896134310629814681664) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 1062954527768805432) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 17248821441) (lf 828737101985054728) (lf 872488965)) (node (lf 127005875364007) (lf 138549404860456) (lf 8707628905994274553894) (lf 127005875364007)) (node (lf 7047028805) (lf 900805692213231644) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 105012487356424) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1946296333) (lf 3359031) (lf 945830694041976840) (lf 1946296333)) (node (lf 1974417) (lf 1008919577168183374) (lf 846777889579302968) (lf 1974417)) (node (lf 647241) (lf 963872580610506792) (lf 647241) (lf 647241)) (node (lf 16040714415) (lf 127550328922124) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 3309929) (lf 909828284765110284) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 1080943082922639376) (lf 1062964968028782660) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 7600959378354602573878) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130803) (lf 1062940778773078054) (lf 16712130803) (lf 16712130803))) (node (node (lf 778263) (lf 95668450738200) (lf 6789149506826970382372) (lf 778263)) (node (lf 16980091037) (lf 105557411561496) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095008) (lf 9150593972437638709312) (lf 123709958095008) (lf 123709958095008)) (node (lf 114852675792886373586534460) (lf 108864469516356) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 6272631650169745866760) (lf 2617319431)) (node (lf 57728185999369) (lf 900819991971561526) (lf 846767995316830246) (lf 57728185999369)) (node (lf 1663051) (lf 9297996768450533867548) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 891817738707189768) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892968591) (lf 3473729) (lf 8707908112678497615880) (lf 13892968591)) (node (lf 133603213598867) (lf 1080983768276009050) (lf 909828285704781880) (lf 133603213598867)) (node (lf 7584096329) (lf 1080973869248479272) (lf 7584096329) (lf 7584096329)) (node (lf 8255348851) (lf 1004406080929234964) (lf 8255348851) (lf 8255348851))) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 115454224400396) (lf 84628054252196339615170568)) (node (lf 16711622839) (lf 7379535378184181071888) (lf 9003074068540780544074) (lf 16711622839)) (node (lf 121510733439131) (lf 7379562422871689527354) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528305946681) (lf 105015306387506) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191210140627507527822) (lf 123158389325848) (lf 7453286336677250744356) (lf 8191210140627507527822)) (node (lf 11806492703664705601568) (lf 981884780365135896) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 8855419050058031251528) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 127550328922180) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3490077) (lf 8117315064743311228936) (lf 1122313)) (node (lf 1400997) (lf 1008913531397734458) (lf 6936777505910978658346) (lf 1400997)) (node (lf 761931) (lf 8043708243428550230044) (lf 761931) (lf 761931)) (node (lf 16040943787) (lf 122605478772748) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570256915) (lf 3490127) (lf 846766893925957644) (lf 5570256915)) (node (lf 16443187365) (lf 702640708586242064) (lf 1044938474622844988) (lf 16443187365)) (node (lf 8929206034056095482002) (lf 1117015860944044072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1004400584444756004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698373275) (lf 3383707) (lf 129749620555788) (lf 14698373275)) (node (lf 138001260044443) (lf 9298059812248247402512) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 9298122885732774887482) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 860290895269298232) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100813457) (lf 900827138327379996) (lf 8117414159328276348964) (lf 15100813457)) (node (lf 47834058006599) (lf 1008911876090232856) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 9150566958536455831630) (lf 7047258181) (lf 7047258181)) (node (lf 2105567) (lf 1099000917913403462) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 1044956072647655516) (lf 1597573)) (node (lf 1368103) (lf 109962102112296) (lf 990882084149723172) (lf 1368103)) (node (lf 1646665) (lf 1117010363385823256) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9298276025712291807322) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3260715) (lf 8707691939896383438856) (lf 2885787659)) (node (lf 16040452263) (lf 981894683016511560) (lf 891810587452407858) (lf 16040452263)) (node (lf 7449731143) (lf 1116988373152940072) (lf 7449731143) (lf 7449731143)) (node (lf 7584210991) (lf 111063492804620) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312403) (lf 3408225) (lf 846770192460890124) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 7600761199080276983824) (lf 108857557303364) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 9298239972726016966702) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 1098983323445657636) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730837) (lf 963877532305375248) (lf 846758098370002964) (lf 121508719730837)) (node (lf 16980091067) (lf 819740897712504856) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 9150512907644345892928) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 1099000916973879352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 945830694041518088) (lf 1409392645)) (node (lf 1035923583015338118) (lf 864786796906020910) (lf 8707664934791293583398) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1080949679992406044) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 860277697908342792) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301723147) (lf 3522871) (lf 1098953083654275080) (lf 5301723147)) (node (lf 63225878470707) (lf 981902379597906006) (lf 8560136028093227171896) (lf 63225878470707)) (node (lf 6510207049) (lf 1135009369000722472) (lf 6510207049) (lf 6510207049)) (node (lf 7584194665) (lf 129757338238988) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429642887) (lf 3375473) (lf 1062950674377408524) (lf 14429642887)) (node (lf 35737953558553) (lf 7084333429808762830864) (lf 129749620555844) (lf 35737953558553)) (node (lf 12691900407449987498056) (lf 9150485880549023481910) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880279) (lf 1004403883382341674) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319055) (lf 102265520603160) (lf 747687704002871332) (lf 1319055)) (node (lf 516151) (lf 119852807553048) (lf 516151) (lf 516151)) (node (lf 843877) (lf 9298276011418640646208) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 111057050353732) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 738665110243147784) (lf 4765048839)) (node (lf 1400875) (lf 1008906383028650038) (lf 9002857875967457067046) (lf 1400875)) (node (lf 50033081278475) (lf 8265006121918684200988) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621449416) (lf 945860934235734024) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140957193) (lf 3178821) (lf 747678904554258444) (lf 1140957193)) (node (lf 12416606357) (lf 1080987066810892384) (lf 1044936275599753272) (lf 12416606357)) (node (lf 1728595) (lf 1008919572671741992) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1004413777510744084) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946378259) (lf 3506553) (lf 129749620391948) (lf 1946378259)) (node (lf 1531963) (lf 7896071233846752313360) (lf 9003074078436385194076) (lf 1531963)) (node (lf 138003407855819) (lf 8855301948771138011194) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950812216) (lf 1004411580500721714) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362346525) (lf 136350381572120) (lf 9002812838871671652388) (lf 4362346525)) (node (lf 17248559289) (lf 1135007169977434136) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 9150593976835685220424) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 129757338239044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 6936741458422261956616) (lf 40134926082057)) (node (lf 1548453) (lf 1135009371618508858) (lf 846770192997908522) (lf 1548453)) (node (lf 7315480645) (lf 9298086840443081441308) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 105014500835340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3359063) (lf 945846087204503564) (lf 12013707411)) (node (lf 16443220117) (lf 837748699420622864) (lf 891816086218522684) (lf 16443220117)) (node (lf 16443482261) (lf 1135043453861691432) (lf 16443482261) (lf 16443482261)) (node (lf 1675405039932162148) (lf 1004406082002976804) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 33537051025421) (lf 95668450910254) (lf 1099005860212703244) (lf 33537051025421)) (node (lf 9224227824150619963546) (lf 8855364976076177129488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 8855446063959214129210) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 122607895085112) (lf 8389615731) (lf 8389615731))) (node (node (lf 303139) (lf 963859940924637212) (lf 891802890871013412) (lf 303139)) (node (lf 98531217785703672605851654) (lf 927851479636181016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 9298167932724164952142) (lf 7315693605) (lf 7315693605)) (node (lf 2056415) (lf 1044957722653294666) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 155653) (lf 1958111) (lf 1044950575089516626) (lf 155653)) (node (lf 1368227) (lf 1008913529384468508) (lf 1044925280483311652) (lf 1368227)) (node (lf 127008023060679) (lf 1117002666804314136) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9150566962934502342742) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209030) (lf 3227941) (lf 9002776794681489833992) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 1008911880586788928) (lf 1062942977796112426) (lf 1433647)) (node (lf 892997) (lf 8265123215508996046876) (lf 892997) (lf 892997)) (node (lf 13429788193594314408036) (lf 122607492284428) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3211609) (lf 1098968476816801804) (lf 14161240211)) (node (lf 1098979476094877844) (lf 981863889643962384) (lf 8707773033276978577468) (lf 1098979476094877844)) (node (lf 16376365204) (lf 8855301942174068244526) (lf 16376365204) (lf 16376365204)) (node (lf 16712114419) (lf 1004411579561197604) (lf 16712114419) (lf 16712114419))) (node (node (lf 51129237020685) (lf 89619861667856) (lf 738671707312914452) (lf 51129237020685)) (node (lf 68723570860061) (lf 9150548910053085855760) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 9298276008120105762874) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 1004418177973239864) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 17249050849) (lf 1062977070374420584) (lf 1204363)) (node (lf 30239724199943) (lf 119857706909736) (lf 8707854084876131860516) (lf 30239724199943)) (node (lf 5973286983) (lf 1117015860944044056) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 12818571276) (lf 16040911015) (lf 16040911015))) (node (node (lf 80396297311661228071944203) (lf 3457327) (lf 846751502642413576) (lf 80396297311661228071944203)) (node (lf 1581231) (lf 1080973869248479299) (lf 1098976173398458418) (lf 1581231)) (node (lf 113813078204559) (lf 927841584031383592) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 12818513932) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3195235) (lf 97861098684428) (lf 1237015)) (node (lf 135802102669479) (lf 837748699420753936) (lf 111056580591684) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 9297996782744185028662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1004406082137194534) (lf 8121147479) (lf 8121147479))) (node (node (lf 990895282651873428) (lf 1116982327450206224) (lf 1044916484390289428) (lf 990895282651873428)) (node (lf 16980123837) (lf 963856087935844376) (lf 16980123837) (lf 16980123837)) (node (lf 1827035) (lf 9150548936441364922432) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 105015977639996) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630814725) (lf 3408135) (lf 1098953083653816328) (lf 4630814725)) (node (lf 57727112241189) (lf 1008913530592428078) (lf 8117396146029278461990) (lf 57727112241189)) (node (lf 128106595147913) (lf 8264961085922410414108) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 860288693024784392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3506491) (lf 8707809033486695284744) (lf 9731956871)) (node (lf 12550856883) (lf 1117010363385823267) (lf 101160975892536) (lf 12550856883)) (node (lf 7583948817) (lf 1008911876090232872) (lf 7583948817) (lf 7583948817)) (node (lf 141303419347177) (lf 1004393986301149204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31338296188949) (lf 3195253) (lf 945859281344233484) (lf 31338296188949)) (node (lf 35737953443865) (lf 9297942718657935556624) (lf 1099005860212703300) (lf 35737953443865)) (node (lf 104576584825608357357961290) (lf 8265105215404137693238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 105014769680426) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564827) (lf 113262784528408) (lf 6936741473815424745508) (lf 1564827)) (node (lf 1564847) (lf 864786790262095896) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 9298086864632337252424) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 122609640030276) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 8707601867903835865096) (lf 13355786375)) (node (lf 12550791339) (lf 1116999922186387510) (lf 1062940778772856870) (lf 12550791339)) (node (lf 129207314768011) (lf 7896107269240841109532) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266859) (lf 1004423672310235144) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3342661) (lf 81368424022028) (lf 1204243)) (node (lf 12013838485) (lf 1135030262339436640) (lf 8707908139066776682552) (lf 12013838485)) (node (lf 12470512453668770955282) (lf 1117010363385823272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662547) (lf 990873288258060308) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361547) (lf 3391869) (lf 111056580591628) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 9298023783451228373008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 8855337977568157040698) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 990896933328093234) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362346513) (lf 85766403588124) (lf 8560118002699601379364) (lf 4362346513)) (node (lf 614467) (lf 1008908577555300376) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8043744299713359953998) (lf 1990851) (lf 1990851)) (node (lf 974943) (lf 1004418178912763974) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155659) (lf 8658067577) (lf 1099000918718709842) (lf 155659)) (node (lf 1315073083908046852) (lf 1134996726765027356) (lf 7748524313849688014884) (lf 1315073083908046852)) (node (lf 118211393151111) (lf 1008919572671741976) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 9298167937122211463254) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174032212100) (lf 3162407) (lf 8707664918298619166728) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 1116998271643877440) (lf 7453313365971596410930) (lf 11142112669538808283150)) (node (lf 892941) (lf 9150593952646429409308) (lf 892941) (lf 892941)) (node (lf 139104396091621) (lf 105015977410572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944596496389) (lf 3391835) (lf 846767993437601804) (lf 15944596496389)) (node (lf 31339772796967) (lf 1134986279256260624) (lf 1098981670956761148) (lf 31339772796967)) (node (lf 48934106488855) (lf 8265042160611307880494) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028069) (lf 1004418176631062564) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 878301992559493136) (lf 8560027921910960783380) (lf 85837127663781805736280084)) (node (lf 1423205656064114716) (lf 8855446040869469945872) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053766813) (lf 8855337980866691924032) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 990893079467360312) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 17249018049) (lf 666607512983797768) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 131952334995496) (lf 765703200681836582) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 1135043453861691416) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 122609640030271) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3227955) (lf 9002857859474782650376) (lf 13624369291)) (node (lf 16174669969) (lf 1135017070347386952) (lf 1062947375842787378) (lf 16174669969)) (node (lf 1071978770998050958) (lf 1135007169977434152) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 120952655151116) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838675991) (lf 3178857) (lf 1062947375842476044) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 963849490866176016) (lf 1098989367538040900) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 8855301946572114755638) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 1004418176765280294) (lf 7986798647) (lf 7986798647))) (node (node (lf 778273) (lf 89620666875928) (lf 8707854076080038838292) (lf 778273)) (node (lf 1548445) (lf 95660598951960) (lf 1548445) (lf 1548445)) (node (lf 6510321753) (lf 9150566950839874437184) (lf 6510321753) (lf 6510321753)) (node (lf 114852675792889672658419772) (lf 1062954528037240892) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 90169886703749) (lf 3326217) (lf 8117233999950018412552) (lf 90169886703749)) (node (lf 31338833158153) (lf 837769597188259894) (lf 846767993974652966) (lf 31338833158153)) (node (lf 127556839325832) (lf 8264979100320919928860) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 105012487815176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892706443) (lf 3375425) (lf 8560280116893024223240) (lf 13892706443)) (node (lf 16308986035) (lf 1135024766928781398) (lf 1098979471933341752) (lf 16308986035)) (node (lf 925793) (lf 927851479636181032) (lf 925793) (lf 925793)) (node (lf 1153054011731837160) (lf 860288693830090772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846089) (lf 3252619) (lf 1098981670956531724) (lf 48932092846089)) (node (lf 11511056563710617518104) (lf 9150404794865009737744) (lf 8707809069770579001418) (lf 11511056563710617518104)) (node (lf 104576584825607806998102042) (lf 9150666024534118629430) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926621122649) (lf 860288695843356722) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1826967) (lf 123151745048600) (lf 6789203550022498926628) (lf 1826967)) (node (lf 11806208975238779568160) (lf 837769590141796376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 9150548940839411433544) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 120952655151172) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 6936723444023752441864) (lf 13355901063)) (node (lf 15772115115) (lf 963872585778118714) (lf 8560280133385698639910) (lf 15772115115)) (node (lf 1053962173196812426) (lf 9150485866255372320796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1099000913752653832) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 3293511) (lf 747687700647411724) (lf 5570207763)) (node (lf 12685090965) (lf 1135039058432458864) (lf 945859281344299068) (lf 12685090965)) (node (lf 16309248211) (lf 1117012562409111592) (lf 16309248211) (lf 16309248211)) (node (lf 16846315731) (lf 1004393987374891044) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698111123) (lf 3506557) (lf 1098989367538040844) (lf 14698111123)) (node (lf 102816351084699) (lf 8265042144118633463824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 8265105217603160948794) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 1062972119552196658) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12953329821) (lf 837759151358033948) (lf 7453331372673524531236) (lf 12953329821)) (node (lf 1728707) (lf 927847081589604376) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 9298122896727891165262) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 1044943972181205062) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 8658034801) (lf 129749620613208) (lf 1138821)) (node (lf 1315106069256880132) (lf 102265520603176) (lf 8117477209723059650596) (lf 1315106069256880132)) (node (lf 8486430125394151096454) (lf 981902372551442456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 9298167939321234718810) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960827576452) (lf 3457321) (lf 828737104132898824) (lf 109960827576452)) (node (lf 11745452199) (lf 963880277192015907) (lf 846774592386596914) (lf 11745452199)) (node (lf 7315628045) (lf 9298275991627431346204) (lf 7315628045) (lf 7315628045)) (node (lf 1135039063399416036) (lf 14965833740) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1243006692703223812) (lf 3539291) (lf 1044926379994693644) (lf 1243006692703223812)) (node (lf 65424633258007) (lf 6862891436130552741904) (lf 9003074060844199149628) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 8265123225404600696878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 1044940127917113380) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230805) (lf 900827137522073616) (lf 8560036929110215540756) (lf 121506572230805)) (node (lf 139101174472891) (lf 9298239956233342550032) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353181) (lf 8043708263219759530048) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 1062950674377728056) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 9482761497348356702400) (lf 846751500762972168) (lf 1409359877)) (node (lf 127005338427527) (lf 138546787147816) (lf 6936777503711955402790) (lf 127005338427527)) (node (lf 4899512329) (lf 963856087935942684) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 122604673400840) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887580933094851559428) (lf 3424567) (lf 74772696825864) (lf 9887580933094851559428)) (node (lf 131954281660560) (lf 1008919579315667022) (lf 7453331383668640809016) (lf 131954281660560)) (node (lf 794703) (lf 1008908577555300392) (lf 794703) (lf 794703)) (node (lf 8855513644349823500462) (lf 127558314950668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 3342697) (lf 101160975794188) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1116971880478474256) (lf 1098993765584617540) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 7896107283534492270646) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130791) (lf 1062972118746890278) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614215221262) (lf 107214061027352) (lf 6936723459416915230756) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 109955994943512) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 9298167925027583557696) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245805) (lf 108858027065412) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 6567779555349635563528) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 900827140072210486) (lf 8117414160427787976742) (lf 10920940896786378440740)) (node (lf 6107553867) (lf 7379562406379015110684) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110461640) (lf 1004411577682149384) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1187857) (lf 3506497) (lf 9003056017858387312648) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1117012567442522202) (lf 8117477220718175928376) (lf 8929061901273685835922)) (node (lf 6510157841) (lf 1117002666804314152) (lf 6510157841) (lf 6510157841)) (node (lf 7852679251) (lf 105013293121556) (lf 7852679251) (lf 7852679251))) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 5906137100) (lf 84628054252200188107210760)) (node (lf 136902151184567) (lf 9297996761853464100880) (lf 1062970465587003480) (lf 136902151184567)) (node (lf 138003542139083) (lf 7600923351756606799930) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621024345) (lf 97862910771250) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1318945) (lf 131952334995480) (lf 7748434241857140441124) (lf 1318945)) (node (lf 11806492703664705568800) (lf 1008906378532012056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 9150566955237920948296) (lf 1876131) (lf 1876131)) (node (lf 9445872510601273245884) (lf 127558314950724) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 8560036922513145774088) (lf 22541666230281)) (node (lf 1548459) (lf 1080966176089964602) (lf 6936804527508742930474) (lf 1548459)) (node (lf 893003) (lf 8265069172313467502620) (lf 893003) (lf 893003)) (node (lf 16846250187) (lf 105014366601228) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 3162451) (lf 90164517175308) (lf 5570453523)) (node (lf 16443187349) (lf 79167521751056) (lf 1062952873400762428) (lf 16443187349)) (node (lf 16443482323) (lf 1135030259721961512) (lf 16443482323) (lf 16443482323)) (node (lf 2007157) (lf 860288694903832612) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 3473791) (lf 134148203937804) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 7896134284241535614992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 8265123232001670463546) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315186360) (lf 1004406083345154104) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15101075617) (lf 927827290380066844) (lf 8560136017098110894116) (lf 15101075617)) (node (lf 47834057990151) (lf 1080969471201902616) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 9298140911126400680014) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 1004423676739420234) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 1062970465587028060) (lf 1138823)) (node (lf 30239724216359) (lf 109964249595944) (lf 1044925280483475492) (lf 30239724216359)) (node (lf 4899528773) (lf 1135024762163740696) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 9150666047623862812768) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3309867) (lf 9002839845076273135624) (lf 5033271307)) (node (lf 16040452239) (lf 1008916278633300040) (lf 945853783786160178) (lf 16040452239)) (node (lf 61028197556295) (lf 1135002771930857512) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 122609103093772) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220755) (lf 3490145) (lf 93464394285068) (lf 1220755)) (node (lf 101717107957927) (lf 7895909104260166680592) (lf 1044943972181000260) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 7084387493895012302902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072821) (lf 1099000915631702052) (lf 2072821) (lf 2072821))) (node (node (lf 846764701413228692) (lf 981874338628845584) (lf 8707709960891962720276) (lf 846764701413228692)) (node (lf 12685107357) (lf 837755296490422296) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 9298086860234290741312) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 105015977476156) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 74772696367112) (lf 2483134469)) (node (lf 1035927981061849222) (lf 900827139535339566) (lf 9002812839971183280166) (lf 1035927981061849222)) (node (lf 7047159881) (lf 1116978477548240924) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 1004392885984198664) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154239495) (lf 3277113) (lf 891787498916200456) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 1008923975214694486) (lf 8707709980683172020280) (lf 11289668611578869858322)) (node (lf 7583948873) (lf 900825483422728232) (lf 7583948873) (lf 7583948873)) (node (lf 13577380161132323242088) (lf 134153237331980) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429905047) (lf 3457393) (lf 1098979471933243404) (lf 14429905047)) (node (lf 66524816023607) (lf 7895990169053459496976) (lf 134148203937860) (lf 66524816023607)) (node (lf 12691900403601495359512) (lf 9298059833138968330294) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577880247) (lf 846770194809847850) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564833) (lf 105564055535640) (lf 8117315080136474017828) (lf 1564833)) (node (lf 516143) (lf 123151745089560) (lf 516143) (lf 516143)) (node (lf 876645) (lf 7896134315027861192776) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 122609103093828) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79187223900077411688054791) (lf 3195157) (lf 7305649318299359805448) (lf 79187223900077411688054791)) (node (lf 32438747488267) (lf 1008913531129298998) (lf 909818389160558630) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 8855301932278463594524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1004418174752014344) (lf 1925227) (lf 1925227))) (node (node (lf 10035172900632860393480) (lf 3195205) (lf 765693303332175884) (lf 10035172900632860393480)) (node (lf 16443187379) (lf 1080987068958376032) (lf 1062950674377670712) (lf 16443187379)) (node (lf 63228026183699) (lf 1080977167783411752) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 1004418175557320724) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 3539321) (lf 134148203773964) (lf 3959660571)) (node (lf 33539064487979) (lf 8043645186436697161744) (lf 9003074085033454960744) (lf 33539064487979)) (node (lf 120410684874907) (lf 9150449853951027707962) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445145505848) (lf 945860937054306354) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6509830173) (lf 136352529055768) (lf 6936804524210208047140) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 864793387331960856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 9298167929425630068808) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 134153237332036) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79790579942186610048679940) (lf 3490079) (lf 765686708007419912) (lf 79790579942186610048679940)) (node (lf 1941669) (lf 927847087293972544) (lf 8560136020396645777450) (lf 1941669)) (node (lf 5033730061) (lf 8043744272225569259548) (lf 5033730061) (lf 5033730061)) (node (lf 1941613) (lf 122606686879756) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3424599) (lf 90165859352588) (lf 14161191059)) (node (lf 16443023509) (lf 864770297587499024) (lf 8560181066288524214332) (lf 16443023509)) (node (lf 16376365266) (lf 6863008546213539004462) (lf 16376365266) (lf 16376365266)) (node (lf 1675407238955417700) (lf 105014366863396) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 51131384569883) (lf 100066497421366) (lf 1099008059235991564) (lf 51131384569883)) (node (lf 9224227823600260169882) (lf 9150512881256066826256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 9150593969139103825978) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 891817741928415288) (lf 8389615723) (lf 8389615723))) (node (node (lf 319523) (lf 963877533110681628) (lf 909817289648930852) (lf 319523)) (node (lf 98531217821732469624815622) (lf 963880277192015896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9150666037728258162766) (lf 7852564549) (lf 7852564549)) (node (lf 2056383) (lf 1062960575552520266) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 286725) (lf 1958079) (lf 1044950569250971730) (lf 286725)) (node (lf 1400995) (lf 1080953531236483100) (lf 1062939679261229092) (lf 1400995)) (node (lf 118210990497927) (lf 1135017065582231576) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 9298140915524447191126) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209028) (lf 3260709) (lf 801715505026449416) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 1008913531800387648) (lf 1062942977796276266) (lf 25841409253391)) (node (lf 565261) (lf 8855419025868775440412) (lf 565261) (lf 565261)) (node (lf 139104396091627) (lf 105015708942348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 3277145) (lf 765703198936973324) (lf 14161436819)) (node (lf 1098981675118133396) (lf 1008885487810838544) (lf 8560235109484052758588) (lf 1098981675118133396)) (node (lf 1761367) (lf 9150449847353957941294) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 909832139095752740) (lf 16980549875) (lf 16980549875))) (node (node (lf 51131384569877) (lf 783715955024183312) (lf 7305649324896429572116) (lf 51131384569877)) (node (lf 68723839311901) (lf 9298122862643030704144) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 7600959383852160712768) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 105015709204536) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 17249050817) (lf 1099005865245966440) (lf 1335435)) (node (lf 56628540203047) (lf 119859854393384) (lf 8707908128071660404772) (lf 56628540203047)) (node (lf 7047028807) (lf 1135030259721961496) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 122606687084582) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3506479) (lf 8117414143935113560072) (lf 11476787339)) (node (lf 1433745) (lf 1080973874818842696) (lf 7453376416366379712562) (lf 1433745)) (node (lf 131405532717199) (lf 1008906378532012072) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 6376062988) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910035) (lf 3260771) (lf 891810587452260364) (lf 1677910035)) (node (lf 135802102669463) (lf 864770297587630096) (lf 990902974870536260) (lf 135802102669463)) (node (lf 53332287348809) (lf 7379562420672666271798) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 105014501081126) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853224596) (lf 1116999919636250640) (lf 1062930883168206868) (lf 990895282853224596)) (node (lf 12953559197) (lf 1008892084880637976) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 9298122889031309770816) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 122608163684412) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 6051198663690790535176) (lf 10000343173)) (node (lf 31338833174537) (lf 1080959579020197934) (lf 8560118003799113007142) (lf 31338833174537)) (node (lf 15570903238) (lf 7084387479601361141788) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915977) (lf 1004403881100640264) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745239183) (lf 3178813) (lf 990866690986934280) (lf 11745239183)) (node (lf 12282388627) (lf 1117010366271782998) (lf 990893079265837112) (lf 12282388627)) (node (lf 794697) (lf 1080969471201902632) (lf 794697) (lf 794697)) (node (lf 16175177961) (lf 860280997248581652) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759285257) (lf 3277173) (lf 103359999082508) (lf 31337759285257)) (node (lf 66524816023593) (lf 7084369458605781860368) (lf 1099008059235991620) (lf 66524816023593)) (node (lf 104575551798932480008470554) (lf 8265123229802647207990) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 1044940128319766570) (lf 2039929) (lf 2039929))) (node (node (lf 1826971) (lf 117658683621400) (lf 765702101170208804) (lf 1826971)) (node (lf 1581121) (lf 900815587817930776) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 8043744296414825070664) (lf 942187) (lf 942187)) (node (lf 139104664395965) (lf 12818513988) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 9002749773083725561864) (lf 11208351879)) (node (lf 11745452171) (lf 1135007172595253302) (lf 1098969576328691750) (lf 11745452171)) (node (lf 1053962173398212802) (lf 8043681221830785957916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1044940126038065160) (lf 7181262891) (lf 7181262891))) (node (node (lf 1543675923) (lf 3162439) (lf 81369766199308) (lf 1543675923)) (node (lf 16443138213) (lf 1135030264486920288) (lf 9003056044246666379320) (lf 16443138213)) (node (lf 14698602707) (lf 1135024762163740712) (lf 14698602707) (lf 14698602707)) (node (lf 16443662515) (lf 1044940126843371540) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550643867) (lf 3416479) (lf 990902974870536204) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 7600959357463881646096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9298059835337991585850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 990889780932476978) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6509830161) (lf 783715955829489692) (lf 8707691955289546227748) (lf 6509830161)) (node (lf 680003) (lf 1116994970222805016) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 8265105228598277226574) (lf 1990819) (lf 1990819)) (node (lf 974911) (lf 108858027212870) (lf 974911) (lf 974911))))) (node (node (node (node (lf 548883) (lf 8658067569) (lf 120959097602136) (lf 548883)) (node (lf 1315106069458231330) (lf 1135014318951071772) (lf 891802892078989348) (lf 1315106069458231330)) (node (lf 127007486173319) (lf 1080977167783411736) (lf 127007486173319) (lf 127007486173319)) (node (lf 1099008067021611172) (lf 9150666042126304673878) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900799099506311300) (lf 3326247) (lf 6936804508817045258248) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 1116999922857476160) (lf 8560118010396182773810) (lf 11142328850567594852390)) (node (lf 7315628101) (lf 9298167905236374257692) (lf 7315628101) (lf 7315628101)) (node (lf 16175177957) (lf 122608163454988) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182728842672787832836) (lf 3440987) (lf 91264028819468) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 702640709391581200) (lf 8560280145480326545468) (lf 31339772698647)) (node (lf 65426780905495) (lf 8855337970971087274030) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980582645) (lf 122606553071652) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663781805736280076) (lf 837759150552727568) (lf 8707601874500905631764) (lf 85837127663781805736280076)) (node (lf 1423205656265465884) (lf 9150593946049359642640) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16980386013) (lf 9150485886046581620800) (lf 16980386013) (lf 16980386013)) (node (lf 16846315739) (lf 1044940129259290680) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 17248952545) (lf 738665108095467528) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 131954482479144) (lf 7453250308979743342630) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 837755296490520604) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 127556167467103) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3277107) (lf 891787497708224520) (lf 13624500363)) (node (lf 1581201) (lf 963883580894396494) (lf 8707854092572713254962) (lf 1581201)) (node (lf 1071978770998018190) (lf 864793387331960872) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 122610311200780) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175955) (lf 3211625) (lf 1098976173398310924) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 981863889644093456) (lf 115454627168324) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 9150449851752004452406) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986667575) (lf 122606687289382) (lf 7986667575) (lf 7986667575))) (node (node (lf 221199) (lf 107212852920344) (lf 8707908119275567382548) (lf 221199)) (node (lf 2072765) (lf 100059182333976) (lf 2072765) (lf 2072765)) (node (lf 106390194929471084095537184) (lf 9298140903429819285568) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658288700) (lf 1062952873400983612) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3522827) (lf 8559955857719852957704) (lf 1105927)) (node (lf 57728185999397) (lf 864791194952532022) (lf 7453331373773036159014) (lf 57728185999397)) (node (lf 127556839325832) (lf 8855274910680699322396) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 74773166587912) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222791) (lf 3408193) (lf 8707854069482969071624) (lf 11745222791)) (node (lf 16308920467) (lf 1008926174237950042) (lf 891813887195267128) (lf 16308920467)) (node (lf 794641) (lf 963880277192015912) (lf 794641) (lf 794641)) (node (lf 1990771) (lf 1004403881905946644) (lf 1990771) (lf 1990771))) (node (node (lf 84626873552489231146975240) (lf 3277175) (lf 108856349327372) (lf 84626873552489231146975240)) (node (lf 11511308769138242404392) (lf 9297978747454954586128) (lf 1044946171204403274) (lf 11511308769138242404392)) (node (lf 121510733439179) (lf 9298239977124063477814) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077785) (lf 1004403883919212594) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564815) (lf 123156241842200) (lf 801730898189238308) (lf 1564815)) (node (lf 11806492703664705601592) (lf 864791188308672536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 9298122893429356281928) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 122610311200836) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 747672309497905160) (lf 13356032135)) (node (lf 15771984011) (lf 963877535123947578) (lf 8707908129171172032550) (lf 15771984011)) (node (lf 8634058124478159274122) (lf 9298059818845317169180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 105013292728332) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 3162443) (lf 801730896981164044) (lf 3422740499)) (node (lf 16443220153) (lf 1135043456478969976) (lf 103359999148092) (lf 16443220153)) (node (lf 14698569875) (lf 1135026961187029032) (lf 14698569875) (lf 14698569875)) (node (lf 16846315699) (lf 860280998322323492) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 3539325) (lf 1062964968028782604) (lf 12550627467)) (node (lf 138001260109995) (lf 8855337954478412857360) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321755) (lf 8855401027962940342330) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812360888) (lf 1098983324385181746) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813469) (lf 864780749122306076) (lf 7748479277853414228004) (lf 15100813469)) (node (lf 11953940559313576148996) (lf 963875879145439256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 8265123242996786741326) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 1062958376529264710) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 8658034785) (lf 129757338239064) (lf 1204357)) (node (lf 1351813) (lf 105564055535656) (lf 8560199067492894195748) (lf 1351813)) (node (lf 8486466154191170060422) (lf 1008923970718318616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 9150666044325327929434) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3162411) (lf 8117396129536604045320) (lf 1138699)) (node (lf 16040452267) (lf 963880284506996808) (lf 8560136024794692288562) (lf 16040452267)) (node (lf 1695823) (lf 837765192095219752) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 108864469516300) (lf 1957999) (lf 1957999))) (node (node (lf 1243008891726479364) (lf 3318163) (lf 1062940778772611084) (lf 1243008891726479364)) (node (lf 93694038668630720082395158) (lf 7084252365015470014480) (lf 909835981346619460) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 8855446057362144362542) (lf 135804116164807) (lf 135804116164807)) (node (lf 2040053) (lf 1062954526426628132) (lf 2040053) (lf 2040053))) (node (node (lf 121508719730843) (lf 927831143100301328) (lf 801722102096216084) (lf 121508719730843)) (node (lf 1548475) (lf 9298275985030361579536) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520860) (lf 8265069192104676802624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 1062972119954849848) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 74771354189832) (lf 2483101701)) (node (lf 819750800901554310) (lf 819750800632234030) (lf 801731997700866086) (lf 819750800901554310)) (node (lf 57730333745221) (lf 981870486713860124) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 860268901815189512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3473719) (lf 1044909887320522760) (lf 3154255887)) (node (lf 1466419) (lf 1080977171206242382) (lf 846777890921480248) (lf 1466419)) (node (lf 925775) (lf 1080966172666970152) (lf 925775) (lf 925775)) (node (lf 1974385) (lf 129755190755340) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 3244397) (lf 990893079265738764) (lf 14429642899)) (node (lf 1515577) (lf 1134986279256391696) (lf 120952453791812) (lf 1515577)) (node (lf 66526963769369) (lf 8265042165009354391606) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 1099000915765919782) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319067) (lf 100066497314840) (lf 747687702660694052) (lf 1319067)) (node (lf 532543) (lf 113254932480024) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 9150666030031676768320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 122608834625604) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 6789140484234552836104) (lf 2617434119)) (node (lf 10920940896786378440712) (lf 963877534855512118) (lf 8560136018197622521894) (lf 10920940896786378440712)) (node (lf 6107521035) (lf 7600923335263932383260) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129425608) (lf 909832137216704520) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9346855575561) (lf 3522881) (lf 9003074032256896827400) (lf 9346855575561)) (node (lf 12685090995) (lf 1135026963804553306) (lf 8707773031077955321912) (lf 12685090995)) (node (lf 7583899665) (lf 1135017065582231592) (lf 7583899665) (lf 7583899665)) (node (lf 7852679219) (lf 81370236354580) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 120952453627916) (lf 84628054252200188107194376)) (node (lf 16711688377) (lf 7379562399781945344016) (lf 1062977062656868440) (lf 16711688377)) (node (lf 121510733373595) (lf 8043645209526441345082) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 122607492431922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830105) (lf 131954482479128) (lf 801730899531415588) (lf 2214830105)) (node (lf 12953559225) (lf 1080963973643681816) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 9298140907827865796680) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 129755190755396) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 8707610875103090622472) (lf 40133852274697)) (node (lf 1941675) (lf 1116994973108994106) (lf 828755794488393770) (lf 1941675)) (node (lf 614413) (lf 8855364982673246896156) (lf 614413) (lf 614413)) (node (lf 16846250155) (lf 90166329114636) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3277139) (lf 891802890870751244) (lf 10134659219)) (node (lf 12684927125) (lf 783705503086870544) (lf 1098981670956597308) (lf 12684927125)) (node (lf 14832787605) (lf 1117024657037197352) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867123) (lf 1004403882979688484) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1286173) (lf 3506559) (lf 1062970465587003404) (lf 1286173)) (node (lf 9224227824150620029098) (lf 8043708236831480463376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 9150566947541339553850) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410180968632) (lf 105015709040696) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1008911880453062800) (lf 927831143905607708) (lf 8707709969688055742500) (lf 1008911880453062800)) (node (lf 56630687883271) (lf 1116998268757737496) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 8855446074954330406990) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 1044946177043005514) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 1062972122370768988) (lf 1204359)) (node (lf 25841275035655) (lf 113262784528424) (lf 1062939679261392932) (lf 25841275035655)) (node (lf 48933166964805) (lf 1008926169741606936) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9298240000213807661152) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3326251) (lf 846751501300236296) (lf 2885804043)) (node (lf 96218744414351) (lf 1008916280780783688) (lf 97862441009202) (lf 96218744414351)) (node (lf 43435743043599) (lf 837769590141796392) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 115461539381260) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312389) (lf 3514795) (lf 1062942977795899404) (lf 10537312389)) (node (lf 101717107957911) (lf 9150287701274697891856) (lf 1062958370958917700) (lf 101717107957911)) (node (lf 999917328870719638) (lf 7379535399074901999670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007269) (lf 801731999512805414) (lf 2007269) (lf 2007269))) (node (node (lf 990879889489084564) (lf 1008895936393117712) (lf 891794094777991188) (lf 990879889489084564)) (node (lf 16980091067) (lf 864776894657298456) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 8043744292016778559552) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 122608163520572) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 990866690986311688) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 963865988708352046) (lf 6936804525309719674918) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 1134992876326158364) (lf 5973286921) (lf 5973286921)) (node (lf 108807456308923179341512744) (lf 1004393985495842824) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301723143) (lf 3359035) (lf 8560181037701221892104) (lf 5301723143)) (node (lf 11289920815357227327522) (lf 1008923977362178134) (lf 9002857885863061717048) (lf 11289920815357227327522)) (node (lf 5302198289) (lf 927847081589604392) (lf 5302198289) (lf 5302198289)) (node (lf 132507192107241) (lf 134148203995148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 3482023) (lf 103358656905228) (lf 963870385950048390)) (node (lf 31339772715033) (lf 8264925050528321617936) (lf 1044956066809086020) (lf 31339772715033)) (node (lf 12691900407449987383320) (lf 8043708257722201391158) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781975) (lf 105014769516586) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826977) (lf 107215269134360) (lf 8560036937906308562980) (lf 1826977)) (node (lf 1581247) (lf 131948911853592) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 8043708267617806041160) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 115454224400447) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 738665111585325064) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 1080963977066709046) (lf 91265371242534) (lf 10994520702000933650442)) (node (lf 129207314800843) (lf 9150449837458353291292) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 74773166751752) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956873) (lf 3227973) (lf 801722100888010764) (lf 9731956873)) (node (lf 12685041829) (lf 1117015863829921888) (lf 1098979471933505592) (lf 12685041829)) (node (lf 12470512453668972421186) (lf 1117005965339246632) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 105013293285396) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 3187075) (lf 909835981346619404) (lf 6107144219)) (node (lf 33539064422427) (lf 8265006115321614434320) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855771) (lf 9298023806540972556346) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 1004418177570586674) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214797329) (lf 138549404860440) (lf 828752495953510436) (lf 2214797329)) (node (lf 1597507) (lf 900822184887795736) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 9150666034429723279432) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 134148203995204) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 765686709349597192) (lf 79791760533807327459983364)) (node (lf 1941693) (lf 927848738507571264) (lf 9002857878166480322602) (lf 1941693)) (node (lf 6241738765) (lf 8265105201110486532124) (lf 6241738765) (lf 6241738765)) (node (lf 8389501035) (lf 105014769303564) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 3490135) (lf 990882084149297164) (lf 12013723795)) (node (lf 846777896962130068) (lf 900799095143333904) (lf 7748542341442337062972) (lf 846777896962130068)) (node (lf 14765670548) (lf 7084387489496965791790) (lf 14765670548) (lf 14765670548)) (node (lf 1675407239156768868) (lf 90166329376804) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 18143888187405) (lf 89619861536784) (lf 6125057704176870785044) (lf 18143888187405)) (node (lf 1548349) (lf 8043744265628499492880) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 9298167921729048674362) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1004411580903374904) (lf 8389615707) (lf 8389615707))) (node (node (lf 352291) (lf 981874339434151964) (lf 945846087204765732) (lf 352291)) (node (lf 118211393167559) (lf 981894675969933336) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 9298239990318203011150) (lf 7852564517) (lf 7852564517)) (node (lf 2023663) (lf 1062960569982378058) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p37368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc216ac20905a909c6103827088330fa420c441587d21052208c3e90821104e1f4841288d70fac235446d87d611b228ec5a70a39147e2d3851e87bb0efc1ee456b8b4a15aa2b3c5a50acd15962d285648ad316942b4537387d64dca2d9c5a30b6516c62d185b08b6f168c2db544187d251922f4c5e928814e5e2d39396a73f0f0c9cf486992ae21a211dc62b047521e643c81b4a8f7010c1f75479a80e0fbaa3bc0ed2879224e4ab889291ff247c47f48b592ae22d29c1d383058151d61328374a8e7010ca38c6fb28df0fbc4718948a8db03aca1e546b90c62522a34c6290c421dbaa33c06300de1132a32c06f0c561062a31c2090f1a1e1c16a5461819e032c01743ef87c20fbaa2fc5db00464f3aa16c59b103e16ba2dac58f0b69349e693942d176a0cec651542d868a50b25cdc34506722e6a693cbeb1a4e0cfc65e545d83b60e040ae818ca8b705c406181d2a8b3180c32b487591b221d2a23c1e9288d464e3c68376a09b188432b5049a326494c0c19112a07f1a9435185ea92ab255c4aa4bcf979e40fc5d9833d175d40fe1a4834319412f3e1a58341068e2f3a816d049207e061c0c4902ca07f41340c1903ea8af18843295049a09240d40c290a6a8ab018ca29c047011945b623d849322d950f61f08043022a501c1f74cab995650f2a28c3ed0a05513e41186910f9951362d3873f080a148a5b8cc0500ea2dc26b8cda5070235c2a25cbf728930e045f354478b36207c2d793bd07a55116547838114f1510e1f586790bd551062ed802304790de61e08378a87f0124031808c9a5f198404d85cb04c224ac44fc8cb113d32ae6978345067632aa697ccc9067e34baa1ecbd917820ce45fb543b8036008c0465439803e0232a1bc063047950d63148625101150ce13283768583080416054318f1a0de2a17c82707b950b65e8833917d550ae30980550c82020c499c9331097245c4255371900620049b85429943e27141a28a7ea84f20849e893f30bd619a43e65425866604e40485423840a188411c4843816e0a4a30bc6170db60c4c2e5822d108624aa1bdc3c106f550861e0878d06f5507e2f98640a83b1ac435685eaa837142429e541983fe026c13145b9905e16e2a0bd417267210bc98d54178876108c9a554158a723722a09c5310a5614bc6ed5411887617cc1f753278916121c23b9326a81f1fdc3f68774a81b07fc051826291c7245c471540ba7220452431c91710c5502636586c31011501e472886591962192a02c5d70bb21e62a01c5cf0ba21e629bbc62b26ed50063fe87f9046a0a8a256c5a3019212b29ffc3bf106607d41ee53fd90260f429fdc5fb0cc207fc04d93a504c24fe644b8880a7ef1b5c075811505824fd6455885aa7e74f444108808a7e30fa42d485a708314f9e41993e6a7df05340a49198a7db1d8c3b58808a7d7052408a53e981460982455c95f11554f9e2d181f50b714f9606480e2a7c74f8c1268247236d4f8e920824323bd4f869f085ff0bf64d1a9f0d2070bee48229efc10709e50c661dd8318a7bb1ddc46e53bb876e4eea9edc3e900d2034c20c423b840a01bc14d823aa7b30c749bb53d782d2059423453d5919a22864b988a0a7a706f40e780e290db259c43653d18f121e1c2f553cf840a08ea9bbc20526ed4f3633a846b08ce009c3c785eaa7970efc13f83dca79318143878652a78f18143b48652a78b1e2c2c687d0a787057c2a547d58b52034c3ea53c18f1e13b42b353bf8cea17aa9dec8d5123b247c48e43a987521f329ddc1e907a94ee63c2816106cd4ede2d185910b694ed6323876c834f1c3c3e741a5834a06dc0d353b381d6045a109c5f504254ec630c805b07f94ebe1218211275b0204423c8830eef258442347738eee1fbc3b953ab91f625cc43353a984a208429d3d135090e4b12107c1fb041d4e960fd803d04294e8e0fd821491bf237c49bc94d126d4e863d286fca5bb4b7424292c4907f20fc4a386fca73f1d0c09e8330a73b10cc96d539b81da045a9ccc5ff04294e5e3a1813d0a4124660ee81b50b5e21dc4b98918a72b0f9c36a80ed09c94e4e08b9391910e218649c8860a71f06d4486896710f14e363af876510114e2e096872502aa1d749c4c86b123e256a9c3c3bb02561c9c18d875d116625cc4a840958f16159a049c0950026024a9c2c5a30b7123be1f58679015e11aa07cc79506ed001e003800511dd03de07c80f703a54e0e455895f12851f5635984ac8fa71f4c3f687d491df1b5c160488f8b5212b2421c843111d23b648b88ec91cf257c47748399072239a9c0c007000a4e0244bc95f112d23de41f88f6925f184c1fd483b907624ba9c0c35d0dae0b0a457c83f115d23a641d88e8a6ff09ec13e914a915b46148ef82ed23d522364af888c913322b44a6889890af24fc42b537d826e04ec017537b827204d401753798f1605a42b3537780de08f21e9c3b707a54dd60dc81c103454b569ba92c708fa4b529bac47f09224b0a9b9c16502d211b296bd37325ae124c9615373890211f49655371832a06640e9536f8376070c0d1536d884210ec21b90bc842307ec108536b8fea1fb40b38378a6d34aec35d92bca6cf37642678b6ea6cb131c26584b316f14d8e26484cd096e37029b0d36126c600cc01b90d8a6c74d84823803d20594d8601a803b008240ba9afc1e907a1) (ReplayFast.packedGroup 6 0x554e25a84cf098e2d9a32dc65b171e13345c9465b899e134470e46598cb2173432d555184ca0deaaa7c1330e5e06d445c8318aa9b139c290554b908a21a40a7554980a608b2aa3c77f0f6154bea97818caa8b15ec2c08c8caa8704d41965541825a06d2a9fc13d0a4522ee45d8926aa7b139c3fb8566aa771cbc18c552daa5a0552a9cc16d03a554de3f687f12a6b15a4a99c1c3111d35de3c0877f1aed54c6a5f818eaa5f21cc46254c182ba1e04a60818eaa5b21a4422552b90c62272a94c4e7272d548e0d2936f0346548c0715527811200baa92c1ef0e61548e023808929f954863ca826d06f5547e0239433005d5476023951ba866023248dc91b0b5d54668539255048647caa8bc86911a20f52a8ac1f30b71544e41785b0aa2342ac92c824323ed543e436818ea9132094a44550d880612baa85c3ff088d4ede0f7882f276d5426465854aaa0f0f4ca82c18f2a0721cc46a55018d6e0ad2a7fd4d307dd164e4128592907b181c32b41278252049c16088af1079537e0ae94dea9fb058c0b2802ea9bf0e14a6f54fb82560552a7cc1d306520a8aa7bc8330b6d53d63f787f70fa153ce1388282a9e31cec40446eb8dd62022a77c6a1052153b6320883b110553ae33b8270a9d31e541bd54e783ea16d641285b4a9cb05741c0818ea9630e1ca5854e38ffe0a8aa70c15d29bf1e041b44731905e16da2e5c7310b95537640994db87a653663d894d79256233aa6ac2b706cd534e44588e4a9a31e1422a854aa99f09a433d54cd87a252140aa54cba6f60ccaa64c2b7065d531e3cb856aa98b1a3c2f542d38f2205ac169837ca9871a0c407858102be1dfc22a87b1293a152aa60c7b1297f21d44b754bd8e0e1f2aa5dc1610a9552e620085eaa96f018c9e754b58c424f3aa59c12d02a952c640983d28b2707bc2c985b6a95f05a42b454ad8c56105aa55c1ef0b6552a60e180e2a94f07cc2d954a582be15e4a51c77f0a9552862b685b2a93f07bc2c885b2a93b232c4b6549b87fe12bca4cc7ff0a45525e0ed9495903a0f4aa49c1f32709524642c88d4a91f207c1e95483903e520a4a0c8d7128152362b685b0a91707cc2db548983e616d2a43c1ef0b6d521643588d4a9070d1446c5481855e024aa3fc6a1052551d63109436a8b723dc470491b9256246a44fc89f10f550ce02f806103a550ae30f94258c06194aa08c1b512494ff635384aea7ef17f4a3853eb8c06515a9f4c56d0a094f3635386cca7870ffc29153b58efe251a9d7c811273315fc2d7538b8f5e17dc3d84d2f83fe34ba48cc59b12314e1e1e194248c2f07f430b535f885e50aa655c20127ed25e601b93ae92ef14c49c54975806a4faa4b9c343270d25c62ff93a092cf0f04a3a45b58b4616d24b2c5a528b5258601c941090870ef4421495f878a50ca4abcbcf1955253e1db93fc929b199c9f449478b3a4f0a497c3e3125d24fe0209398927b17fc9d1421383f6084a48fc3eb2799245e02193b292271cd49da41a79042069a15ec201057908360fd820c87ab0edc1ea4291877a0a42131c1ff04c509860ff826088bb0f9422e43f987c60fe21fec3e307f90c6e1dd831a845b07f4116422f83fa08ba149c3bd05250a361de828c862f0eec18b436587720d92147c3bd051d097e0ff825e8587080416142bf84020afa46cc3b726bd0f461db83d0879f0edc1e743cd876e0f32271c3e709c50fee1f183fa89bf0f9c26f44e187ce13822a3c59d0a8d152e2ce854a8a8b16742a2484f91b2213a052c8d90149235e46c88d69177236445d48a991b222a20dac91f036921ce48f887291e7247c47948cb923e244a42cc91f10b121ae48f886a9117232c445484d91962132008c9170021242648b890890ab245c42a48f9922e23e249cc93f1279229649f88a4912b24fc44a48fd92ae23f2495c96712c924364b3890c9183259c460492392e6248a420c973108123ee4b988fa91e325cc47848bf92e622fa459c97311651cc649c8730925324e44a349079272241a464c939119122f649c88bc90a72534429490592c2241243ec95f10f920de4af883691eb257c47a47eb92ea1faa493c9790fd524964bb87ea924725c43f54731929e1cc22e5c9270b9521fe49285ca90fb248c2e5487b9256172a43bc9290b9506d643e81b4909f21fc0da484590f606d2420c8770369029642780a480bb211402e40119082004241ec83d002120de41b8010842b07ec2fb821486d70ee41b5436787720d9a1b4c3b906d115362ce854c8a9316742a445138b3e144a288c59f0a2114562cf85148943168425044e587ce13922d7c59b0b5d50b60f4942ca3270f048c940958b4a02522dcc5a30b7150be1df942ea86f0814a1b5443840e510aa18c3c128614f6631593d8a777207c9dd540d8cce5032a00c0cf28014f5e1f593d6a7bf1bc49ef547d8bf64e92a32c1ef276d4ee61dc93b8a7630f8c9d853c18b4a4f0207cc3c101f14de62c6937885470f1415144b18b5212c22b1c5a50ac511be1f5846e88d30fac234446787d6119a255c5a9095512a62d484a8895f16a4257432f87860cba199c3c306650cd61e1833486fb0f041be437787820dda1bac3c106e908f6102823c8473081411c423f840a08fa279c3ed09e508de1028236882f0fa420b45258b4e1492291c5a70a4514862d38520865b0f0c19643318786)) (q (ReplayFast.packedGroup 6 0x589cb0a801d0bae390c13886d71c824e8c440883910fa199cb0b4f439cf6540473d96071e860842b03c883107639ecaf88fb30c26581cb108640ac1b0c247888300ac0f0f0c1df875106b23ddaaddce7b2be2583473d8eef10ee56ecaf4c0452bd156ee73d8fdd0c121c747f7950184a258727f7ce7b2be23ecc30983c3078a083c4408883107220ec31f86b70d2a175c336823f1f72013c24c83fa9e8700dcb0e4f1187820f0c783c0fb05a93c0e9c481509ddf3bf477783c3077e255c1ac8ef49ddf57c47818f1508421d1cad68e3b2c4e00e4778871707de3c6c47086d72b75396e0228eef0421355e02a808290a320dc42880b490ef57c41e283bf10ee3ecc7e88efd0c2656b47268055085e094401b82111112220c425883b0102540431f48779cb657c4b1186d72c3e21dc7818d5704a2584a6abd5f11fde11ecb0c961b0cc2582c7a14877ac3e21dc78b8d572c0d3bbe441883b2b89355e022842104a2355c1f74877ac3e108430986d704020f841e083c3078a5894ad68e3b00aa08dc11c801d0bae09c4777866108f621dc78388ed91da3c4423556258dae0f041e183c52c4a094411b82392b5a586400e85d70cc209c47205623ac46589e1e083c3078a589c11b5625808a1084b074e5b87820f0c1e28e5b2c465894b13c01f05aa176411c562587860f1411b56239ea612147b5560dac1a3eccb10c42f2c395836af884210876583272dce5b1fa2587e81084931d613c4624b83fa9cb73c4472d961dab5a393272dce5b2c0f56b47344e5b88f6586cb058e5b0cc2581a72dc47b2c36586436f8e5aac3756b472b4e5b87860f1411b82392b5a00742eb8e5b08da153c2478e62ac3311ec1f09615040221fc4749617abe20f0c1e28237047256b4027801d0bae394c72b846b0842125c4975615abe20f0c1e286110c2608fc0318e52ac1b56b47295607ab5a3902788c2012be20f041e183c52c0e094411b82391dfa3c0c78d8f17009e00742eb861107c210ec1388eef0cc211ec783846b092e24bc4748f1110fd581eaf896072c1a3ecc781961388765846022960fa9fe0842b06d60d1dfa3c5c23d8f070c260f8c100960b1dde1984b0788771e231b7c785848f09ea3c42b07c039085e238c1f7560d8c2610bc02a80372c1a08444408889110620e4425883b07fa020c32085311f8d355e01b8d56ac1b00dc1f18d5712c1582e1e083c52c1319e40578270ac0f3f7481484931d79581601b8212ac07184c1f1883910fa24bc3338661092e11ac7fe56018cc221f2affc5d708d557f607595f328d625d2af9c5f12be557ee2fa94ed042557e62988537170157de5c28b0b0a562e3aafac5a1018206d2ae7c0eb2b9d57ce36b95e29edf1fd4401876d1ed23d847b7844302921d3c6025553802222229b2d55326ca370425c8b6cabe30f0c1e2862b00de08faaf7c3c3078a508a793c64f0ed939ee79384871cf557b60a68082abd717d402284372bd353fc9d155e78c260fe2af2c065082d578e3a786faabc30f041e195df820e1bc416a55dd8cda1a52aedc9370d09000e001800504c6226416155d99152249a45dc7272aea205445d55d786ba57563309418aba7214c44255d188720fbaae7c1152722084aae6c05507f9572e02095c9822a4e4410855c78fea200c3ba55c58842184ca0f55c3808a560aae0c61f082d56fe36f80f509c556f60a58114ab7724a437d55b99252221aadbc6d70df556d62ff86d72b671bec4a5c94b11164e8aa80c0d52a0156be3fa88030ed956b61e183c52b57018c11b558b8a62562aad4c3b90f02248aa69c8b31199357e6af94d31b8213145b654d389b213045b34d5f96de370c2618dd89aaf534c108436b8f0a05841b546eb8dde1baa623c7810f6129ae020820c928f02cc0ec818e92231bd42b695ad188e1c5c6ae95a91ab2163c2c18d5f1aae20343bf870b0e3e24445a881f32a2a356c34187ab12da232c4a3845308aa355425687f1270924462c78d5f0b06355c3bf856d14d229ac0ec80b309a2356c81f95b3128e244442b8bdd2b5e56ac06e55b3905e114c22a8d55270a06ec44755b1838215aaad7c0b7055233faad6c5911ab256a6ad484cf16a156ae03a8caeab5313341598d5aab4f00dc12685ff2b4b020cad1c847042156860b987970acd567e410959d8e1e1dc2acdc82b0ee1566606180c5005d521e2c8882b290d5246a4883d4ab2f05743c08366ab2b0e7ca1054f783ea53daac9c741066910262048647088d56464159384ab1f1cbc099831aab1b15fc0c7558b825a1c9428955898b025302ac3c88b10f5561637a8306ab0718041f754c1870a5302ac0d37b005e0b1c198557f85960de2abec72706861d62abdc4d3097631daabcc4c118d555de29985370a5214745fe5575868604ac393831aaadb50546128c010a5a305aa0ad413282a382a082c1052ad955ce29a8533175155c631a8cfa820b14d4082556f827a1492ab6d56b1b9a14dc5fe556b8a5214ac60241058a66149c60d4101820a04040e95351a6a245cc23e933a991315ec2be856f191155a6273851caacf0474017556582420672ab1c16707320672ab0d561171e12d45be5561899e12e46fc555f90261dfc2ba94daaa1b0344353950caabb1acc06984aeaa7704cca9d555b827e074aaacc3692aaf23044675555a7aa0a42a47c1e9291d) (q (ReplayFast.packedGroup 6 0x3132488c1cb0782200c1df81871eca13d44888f5d0a423d841c380ed1ae614bc08a4ecd92520b0c48b886f870a1bf233fce911cea028433f8601008a21ba737c601118701149d1486f84f23a0c7378e8701d609041088ecd111119fe73a8e9101423a0c737867f05de3af233fc37f0c02011413c827f1d6e4e8c36b80eb07c207f44408889110e22ac43188e31252245c08a83ef0dfa19fc43e861510de230a7d9c5ff0dae08447d5c2c11f3322ac4404f7d88f63ada7b9c1db2a0d230e36b82c105861bf437d830d062653843cf85390eba2554461486f8dae03ac4408889110e22ac43188e312520b041618917022a0fbc37e86fb061a0c4c1b081d70a721604406818f0eba2554437487b81ea1b7c2724227abea249204bc27903fa0f041e28227044a21ec41b865d012e09c27b7c14901053da600682c29af3235c4ae4c539af235fc2b98c52918f22ac4634f5990323d363ad895d11ae0f52474c81907a9028605088e91ce93d0e41b885a91d33d0c16c88e9090a3dda474cf4d05be3d0c17288e92bc23a447378e9f01da010c7468ef112923b364318ecc9e9b0b9c75e4f4384fa3ada474c8e90bfa3a42474c0a11d7a0b9c73a40a184f2028430085ff1fba0b741748f771daa090402088e914d62224431811502963f1a79cc3ad06113c2e2ec85d10cad252e1f7945b09c502864a58e6f01423c2c74848e981ca23a2785c279008a0904108888910c6578474f80ed1d9b04540a58ea481433a444a58ecd0141389616e8502814339bc13c80452bc207f47128e9f1d0e0b7475e893f0daa03b41f3827903fa0ed44408889110e23d4431892909c613949cd81150df61bf42988725025a1dfc2bc815f03ae20343ae897712b6014c46581b5106e02842a54ef18daa4e824a5c94b1d213bbe1598654929701144a582db1e221b3c1748ebd1d0e1bec3a98ea49dcf1d4437d4ecd9d22011413c824504262224471843307dd0206220861300aa18fc04084c507f53b1e1e283bf056924ce04089330c7d39ee1ae80029c9b39fcb058e9a9c87184c31f4e37878a32861df93d305692f3e0768114979b0d7479f42799cf657bc13c48ed8bbe09c2474c0ed07820f0caf082d50dce402a44fcef12bc23c2a43bc09b013a3cfcb058fb8892f00e41f793dd010109e673d8877179e23a413c95ad2be20f0c1e282370472589c027801d0bae184424b8e4d1c8a390c5e682f105e638dc73580431d8d125e1e083c5078608e42eb8237003a09c4308804f2c4e2f3c47482792be2125c7d98f771ea63cfc1f1842f05e20bcc17582011daa3f747ce80eb0dae0d7444f82c31f7223b4458449787820f141e182390bae08dc00e82710c22013cb138bcf11d209e4ad695f1179a00e465084971d8e3b9c79c8ecd1f320be47b9835d1f0e11340a48bde9dcf0f0c3fa8803077e0bcc3b683589d8f125c10083c3077e1b5c76383590e8e51c2763c6f507820f141388f7d1e720c0c14083ef2c06236a24bc20107c20f041e2827105e20bf417b8f7d1e723e647b986d706ba227c7c0846b092e24bc41c8e6791b60fba44fc667113e5032650d5f12b5a589c5e78f4d05e20bcc764844d1edd2f3e47482792b5a57c43fa83c310060f141df83371dce08dc11c9627009e00742eb8611179e3d64721803904a63bbc9af814712ae399c7644bcf87820f141388bcd07860efc7a1803904a632845e78253007208041f0833707821fd41e18803078a0efc0a383430676255ca0f8c99195e1dbc49682b905fa20dc12e8ec699430cdc1e087f50786200c1df8c9f1942255c5d7876f0e22051c17e82f9195a0e0c7684bcf8106213449a8bcf283d3d1e129803911ca2374426883b01060d0ca0f4f439c6609f42498e689dcf23a4ad68e4d04a657c47d982791dce3bbc9af80331d213bbe1e183bf179d3b9e19b87f50786200c1df814712ae3b54733c2fd0edd2f36210843b1ca523a6474827d204123a613c8fd104e63d1c0ff95f11fd656b4733842300aa0f841e183c50cc208dc11c9627003a175c3088f6908f63fdc235846d092e0fec474887f0dbe123c802854f203509e67778fd10bfa17e4813902105e62f3413c8f46979b3bbc7e885fd204e57c47f595ad1cce108c01c85bf1f1e399c1e083c3077e0b9c17c82fd1ed23eac773835d028e03ac5ee8bcd05860ce4458884b1aad3bbead683c1037a07141e183c50be617c47ee8e4d046e08e417e9627003a175c17982f91daa3d4c748819d04e23ddc7ce814703063cfc1ae8b9c90ef21dc720ce410bea17cc77e4e419fa2180478a48779cf621dc7778e412b5a3d0a7f7c8b510893d0eaf88feb1fa2399c2118055008a0f0c1e282370472589c00e85d70c223da41e083c504e23d1c13f93a31f5622041ae8897107250341fd8ff7092e11aa720ce7b1dde21dc7208f429cb7175c34a4e419cf639043a395f107860f14ad682390c223fbc72d82510e2e39aa72dc0451cb53fbe1e28e7b078608e42e695ad2be23ecc7ee8e4d0e2209442178fee9c831d1caf883c3078a56b411c86111c823ecc7268251085e53b4b024e41abe201147208e5b8422396c4418e53107610eca0f4f439cf63bbcadd8f4307c2011472082111112238c4b08eef1c8256b402282111112238caf88e5308420fba720c04507c207ec1e083c3078a094411b82392b5a) (ReplayFast.packedGroup 6 0x51ba740c5a70b5258fa73ec5a70b525402739c0532b49314e76e95ad1d952b1621584211f950a06629865d1ce60bc475a82811d7617bc27b8ea307ce3a2c5628e7d03fa185412484fb1d821d44aea8e9529da24b443e8e8f0cbe3a04b0a8e9c958b3a2c1408ebb1d6a1fcc40082fd0ede1aec17e8ec12baa3ad43a885a90b4e510474c82811d7617bc30984f71d460f9c2d38e951d52541c284863d158a24b441c88f50b8621f2747c1ff0bde5802629c7fb0fe609f4b0b827d0cba314c7578ebb0f5209ec7474c539cce19743fd85a3037e071c2d2827304f63abc1bd8e8103463a3c629835d05ca3a1270cce191925399e32e8e7285030a0474a4e1b8ade386a32ecf092ae6123475a865d0be63f6a32eceb51e123ba481590092c2a3d2cb018f350b4a16a4233865d1fb600fc73381ff1ed940aeb01962b1fb613e480b86cf0be600fc815874f28e1586e7848eb52c8e12347748f352c92586c8044f358b4e16a430a86131e6959262d285a903f617d4b248f6d0cba119ab24c88127493db61f3887d0dbe1b547b682e92055580e20d96031fe210ac80b497980a625e270cce190ae6387ab23d5731e1158a645582beac4b58a446e4f099e12589424984811f7959161ae8898ac8317d49d45625890e3f6a79acff128823cd280cc1cd0fe606fc40082f705ca3f527a3c43b1e8d3c26b1290192c82590c23e827d1e11590e13e8f00ac8313dc2438eb50bea07ecb208fbd1f8a58d47ab83e50dbe4e94440887d0cce09dc7a056419d6a581427d827d04ee59040fd85f5274a22042438fbd1fc23f14b1a8f4107ca1b54333887cac833c0423e8f08ac7f1854309963d9dda5104782563b886e51c2b1cc1e9103e0f54b1bd3bd2859406680c8ed889bb20dc26e887ca03311f476d5005a00a1d443a78f8aa00b40643ab8f9a9b9b168c2d38ddb2ad637322e1c5c70b864012b1ac5a70b52185430996339e5651047db56318b4e16a479794411fd158be023962d80c602427f9c5a70b523cdca208ff2ac57169c2d295baa74b17d49d25629907618f2b12d6251feb3fd423e8fceac4b11fc2488fbcab8b516c43d4ffb8b46169c6e484c11b953f561ee95c487f7016c30c83fa9d6b3f5475a84711ff5588e29b8deaac430d2c4bb561d902e24629f8c06527e120fe41f88e0ac37169c2d285a908d2119c01296198bbe13cab0bc27b0fa158562d285a9015e19e423756138dea127e0858502893b127c24e9410817f133460740bb817602fc41b5607a9ae1eb2b02c5a70b4a56b2b01c5a70b4a16a420884130bae007423755f98e3a1f3aaf8c1152bc751ac37e54ef818253baaaac90511b9409606086a12aa93ad6ab98eb509264092af0c81d079d5386a6b87aea82b14b42998ce091871d1c2d185a70a6e5052140c8c3050255cca7084fb1d5d55ee22380908503230c7548eb52a0e17cc760874f2baa51c402282811cf255ec74755d58b4e169436786d51d4656ee07e84f2aaf7541c2f995bb05ca3a2c742957b0dae53b437d89291261230e7398eb50086541c2f983ef11ca222c13e88c31cf157161988956ab770bc417982d91ce63b0474280431d9b1b5c07583ef11b6239447088ab10ca3b32ad6c3ed27bd55ee127827d1cf155e674c94411cf90a0602282811cf155ce2d285a92adf19b423355078b4e16a420d843b084238d474c950180ca104aa76c5f30b4e16a4ae28e99288239f430a8641083610ec20980651c69538623c84911d391ece40887b2a9b71454217875ca95b1e5c0b9837aa9530e1c1c28bdc800f17f44a189491156238c00383eea863204c3bf94daa83f01bca5653f5873650c29d0d57b2af2318a9c9c8290ee94d7e07586d7022a409e9fa82c2a04310dc2f9875704921902460c1b729510fde415948a845357e4afb41318be2578a05ec295279d017643e809b03fe225ca0c826107ce23d441b84e509c604c405e822907ee4ee4460805c91330b0c44c95d4a037187c20a48f991f222c2807c8290eda402e3ff86cca00b138c00583fca0031d3c29d4ff783064e6a7f5c18327264e8a7e8c66d08d53e963a7863c9f3319e423640f387ce03cc04c88369de33bc40c1894910c64e6a7b2c31d04793d863c687cc9ebb502ca3e4f458e361f3276fc7432add3b2600e846a9d57104420c806508a13a7e01e8037206d35ce135816f06e9244607a82c31f324e8a001c0030b7e083c440889711562442001c2bf000622bc443820c9ae301041ae80eb04c6226c44b88af11020b0c684c5bf274519fe741867f05f63a3233fc601008a4e8c44088ab0cfd244615f82bd0b8e0034131467f89f213ec74f8eab0dbe03d423c82c306ba393204bce7501423a4433f83070c02011404b93a31112238c1f784311f49025e02286012746222447183ef10c622044458911012e10c476f409787c203ac08b8115030e025c218900e812f1c7438b88ab0396200c1e283bf09ea14846b890010dbe0b0c160835d070a0e047a280971a1135c61e083bf0a7214bc6b849118c0201140e58803077e3b247a893a31112221c43188e311920fbc38b871d122235cc0c3838507023d946dd84f50a423d842968da69ae73b243fa81bd038a045c08c80ed1eba13d40d08f610b6e55cc29c8c8c92233d4476483c10fea06f40e28911022e0e340768f5d09ea06847b285b70af6)))) (q (q (ReplayFast.packedGroup 6 0x12fc26b8df69e633c145bc84bd17193cb633486030bd53c1626a84d309762dea776c62308293b7603481d29d53131c26584c917193a1606086a109413a067428ea91d02109c85b4ea99d523a1621a8e849d533a048574ea386a608e2742c44108524c72740c433083a42fa73cc279048a09047c7407d8486568c03e467f8cfe3a42732c5a90192074a716c1e102a127264e389c90bd5389e0ed81e503c22bca6e6cac70a562b7a54ac59b0b3e382a4e0c6ab0bd5252e3fc888e91bb02b42ab846c91871fc43fc87ca8f0720843b647558b4a54e236cc78d058a0e6c1bc81c1065919762ba877f2a8e557c4b681a92a11170e0f683dc89f31c5c3b944e183ba063224dc1db29c910ae36b82c0822355cc246901e80b318bc02c865d1d52044431780591cce13e4140865d085617cc71f8ac51d0a3a8c73c86df01ea1424022894a87f323d427143f58a1256fa088c62f00b20ba47334059885617cc71f8ac500860fbc472888b00b20444b0282e707ea03b47868213049e0b747c243f58be650f2088ce3f00b210ac56285f3287a0394088818781da03ac7af41118b4e1694040c6e509e5016602c80811c7e0fc42d385a50c5e044437284f3002e018cabd4111885638fc56285f300860fbc46e883b0222400c07681870b7618f431f834b1f160bcc78782ef1d523fac7d341878222400c0768081085638fc1f8862f088e016403180430be6024475480491e1e3fac35d8fa704fe405a088c42b1c7e044428484871d4504462158e3f158a0fc42d185a70c5e04442238dc882232b142f9804307de237441d88db107216ec1fc8537098218f2040c42b1c7e2b142f9804307de2394445886502160444040856d09fe061c73081471f160bcc9d48f0e830f169437285a709e603940a581491c8e045c0c382ef1c950206088808109ea40440a48e648103044471f83f10c5e11342158ac50be6010c1f788dd1076239442688db1072168c2d380810292397428483f51b91020641c80430be638fc73081471f16020412882f31e1d0fd61f885bb100255dc295863d09820fe2088ce3f07e218bc226842b158a17cc02183ef11ca213443288db0b46169c2d285a917fa2ffc5fd8c0113820fd424d85c3022203b480187172ad504461fa83e3022202ec41b81dd02be116c36c84e11cc11b662cc850d0a1238b49c785468b87168c60085a917f6010c1f788e5109a13d473284e1898601fa24dc10b0b4e16942b6857309fe044437280e509e510ae71f8ac507e2168c2d385a50c5e3f2c215849b1ca211340a48bfd17fe3004284956b1f8a1c3c27a8c070ae23f3a24dc5a70b4a126c7e286e509e6005c02c80631c7e0fc4317957a893710ac0858fcb00b203b47408f010bea010474a8feb1f3e13840a5849a89c317d407680411fd63e7cae4824f09370bbc7bd442b8c5e197474a43fd91f6254202ccf2f1e563b7471f842b0b761fcc400862f0be6402402c82811cce3bb40fd83fd1e5a13e43b68f051b990ff61f1850907de236c41c88f50b8621f436a86df1e6e0ba479040598c5e40242f98edd1c7e10ac71383e30b76168c2d385990b520fbc46d88e511c2237441c88f510ca24a4483883b27063cc49fc8fe51e5a142427184e1152a36f46e483fd0db21e0c05d8059118610ac088941b0eaa057c0ee81b5093624927f2c5a70b4a0fb49ef84f51fc94fe62d385a501da03ac79695ad1e41230e76e8e3f085616ec2d185a70b5218bc461863d27f236f42608dc8a7f31fcc2d188010a12504c79684f50ed94e0e71f842b1dba168c2d385a52706371c2b78dc8a70715b471f842b0be6042c76e85a30b4e16942848f2d07da4f7c790850501d650f438b9412a013010c02282811dd93b7671f83f11db93f9679095f31e6d3d0607586d7270657ca79ac1fb127e4fe44a64f059e6e1d3c7974e8f896e336a740c20309b607340e388010092018c17c82f305ce3e7c1988f57021217a411b86df005e099c13e8f411d2a59147ed4e3f9d820f847828e3f12c22394432862f1fca3fc41408e81006a3a3c08881492c613a3e7f28ff10c5e0a048048f3503063a3a804cfe504f63fc62d385a92c793f967828e3f04a217d4b188f231d83169c2d496329d0303b407590091d821bc47404fe3806e590279ac5a70b523cd27d0c7170ed93c167478fe51fe23f94782827f1f413c167f28e8f1fc63c1413e8ff1891a3fc27f1cfe30bb218bc2fa961b201240ae0208feaa013169c2d280e501da13cc7604fe58b52169ca208f2b090e3a3a7f1d3f11f6e4fc4747847d09263f8cab98ff09edb03b4ade4f0999e212ec66e4edd8c5e111a765c4f30a053a062d385a91db916ee30986152c62184c30a862f1d963fccb1a8f6d0b760a0474045bb8e9e16ec2e28f089edb1d3c2dd85c5086e51ca7adc77710b93d2e02081149d973b2cb1a82f32bd63a0279acfa128823c92765c6150c263a643178ecb05023a0412796310b7658d4791c045086e583a784c0452c753b2e30a86131d3258c43ab88010c5e1fcc3ba85a70b4a16a40a589dd1d9603b40758ec127be3b767ad94411e413b2e30986152c623a640a588010c5e1fcc3ba87570b4630942d38c1b0a4e16eca1e96349d83169c2d48f2d28823f9271fc5a70b523954a208e3e9d33169c2d48f7f28823c8a747c5a70b5255e2745c6fd008a) (q (ReplayFast.packedGroup 6 0x163cafc571783c2075c58b57158cd21a52b89c39706f55c46334970f8d2617aab86c4cd16c158feb1f802ead931fe4b64869102ae40fab85d5032dcd5ae616296b906f158c6b189384ae131c9c19e959682af0ebc0ab5707836e16dab82c819102a2d82b81c40d00e15c062948b02ad0f1ffcb4389c0adff03f427e56fd880601c2b7dc1b906655be616486f2a97b1fe43f894bcadef0eb408d819cace71fe43ff9672adeb26fc19e89b8ade720346da567b807a59ea547ca8f06762992b53d6f32d4e3002b79c4d3097a303248dc57f12355bc61cb82c51ae55bbe38482c9060158fe403880501fe58faaa2d2e52272124c9644e1b9c365512b76c5370a722a72b75c0450082468ab74c5dd0bc61ad2b73c81907a15b6e1f496daadcb316c6ac83851b6935ae1c08d6aaa8b55147104e1baa8a386ab71ca89140e0e0453a56e18ff21fc4afc87c309ee0c1ab0bc7f90fe21624afc5301a28e4c0423e92ee862f04ac18b4c498706312260cd6172dc2306461156e18a6e14c47044c198a523062b6fc62308315b76277856aadb70facb4a96d9819212aab6bc817103236c2acbc8192b2d5b560628070ab472064ad156d383d207740f18b9eada35b4421b8443213d5b46979843921515b3e3398270ad9b402408256cb8c461042ab6cdb918ba0e146ad4105820a55b2b64c3af0e12513aa9dd67f2a755b1e5f981d718b55b1600e8270ad6b1b9cb5a55d1aba2133425b8d96ad87204c71056c19b42563c69548c38e32230ab4ac5db2d295afe338846aad7b133c25a8b2aa77b33cc2938ce492034ef448056bb858a4fd4b5cc1c106615ade1f684fcad6b1bc428156b3950e12d453f56b1827a1bc419a56af8de20c1ab56d68f149d253e1a4894e91ff23fc46a56ab8e4a04b4781cf030eb95aa6030813ead4f13045fd56818b165a02b52c7090de529462c48174937f26fc1a18a50ad471c743e64eab9d56111ab50c21d2b1d5a7e3f887ff1e4d536e30d8654929f04b4392853903c220641c3894f2432234447e895529b5595e38e9656918f231c1c6569dab522332b4dc331065e04e49e7569989d21482b4bc1c101295a562f086b4ad27059c1cc9691858a0de2b47c20504120cbab46c61b0ca55a2e4038805032a047cacc81d2aa5f504c1c2815d2a5d5a2630d8650a75b00dc9d68fe2ad0f0ffcb3b49c18d5e2702b42c6f50a055a0e1668378ad0313b47d3567f87da0fa428e46f184120fb437885eaaad70b241984513867a55aa099c72f02661fe43ff88fd116a144ab3ec06d066959ee2fd8210aa774df429145138a2654ec26d9679856e1bcab3bc4e90a3959d62749396ace715ac0e08524ace31dfc0af87af297f52fc0c6566f825a486248dc91b188d59b62c694aeacd70b149cf5669827a0cd2b33c7f10ffe1db2b32c3550edd598e2958ce4acc30194255565f858a0c1ab2ec1b70acd5636ac68dd90a723872732c1eb1cc9596e9d58154acb315fc1c388d8acaf16543e7538982560d0c9c4956aacab0b149fa965383820cd2b28c12b1fd5593e6fe84b51c3914563928514a82f24ac4a9536da82e4db24b9c6350a7225cab26c0f7027d592e25e8d96ac931c9c1a1875cac8f0ffc35a564590264862b20c71f0c1d58fe08181d2a7134e240aa52d7a5ae44ec898847b226558f607684e2ac7700dc7f1842f00aa4eb2b1ac13d066525ce40a8972ac67011410855dbabb62212b18c1b90a4558ae0dc93849e8b076c486c387129d06ae48688ce8327057ca989546832306440d4819282af1fe43f88f4482a7055c0d58152ac37572403786b31dd9585e70e8c290a56383ab0acd8d1a720cec601560f90324862b01cb33165658062608b30abeb0d2c5fa54cd80d608f2654cbbf198e0cec654521983c25332881d207220611f490c55ebaa7e481c2439102abab10fc218905aaba336c425a8d98ab9f05cc1be55c980de4f3aadecd99097636c2784cf0919a556965bd84b51719568e0f0959787a235e43ae536da1924db485a558d8a6a14dc6ef557b802a0074048557982565042a16c06300c20cd282ed42d2af2416c20f905caaf310b421c91faa96714c4a59542da0be4804211920ea77b235c1e848d9a85a4ef446c491982ba2462abbc10109e555ae393875ca0371114032901aaa9f553c8fe848121e9553e249847b21f154fe242848d21e94d4e9a3935308fa45f2a9cc1eb0339549602186d727ed548e0328414aa131b5c07582c2aa0f03ac2154f658ba2173418e8f6529db007c16a407d806e01f232ec8130cb9244636f89109ebb00f47ae54e58b3e553a773c5f11dcd19fe050867e9e4717cc7914ef18bee3bc2a68c0412b9d52c60ee958c9e5b186c796547380820842810c61520413fde01d8ff6a8e30ef4afa541b82c2534274fc0451d3d504e1c2959692c3076ca58494d87c225820ffc1ff129924fe0fd893e91b3207c46c53f982160a029efc0c927f94de62d29378a71f4e3c9d48a7b070228329d4c383070e27b29c7ca6915220e144f753838136198413050bf8bfa574280fc54f08d9405e0f59522a023033425550098e8654fa801c61b0c3a202205ec6210179357e2c58d5e9fd71c9c18c4fe584ca52b27e7c5872a49357e2738fa6897f12fc6af4fa782d2159a798c06d08253c16782843508524c6a782d0bd083a42d225fcf051e62) (ReplayFast.packedGroup 6 0x2f2224dce03190235bc0af8785188a126a099d7d502660cdcace4d139a560cfc5f941519a5a0cfc5fa4133854e5b6c13e82770ff21fc41d797d50e221f3c2b686930cd228ac15786970ffe567491883530c36508c35a93e52e7e230406381d527865b4c0998d0502a234ac5f98d5918b63684681812b0e5e0874b90911320920d7424382db253d0546317867d0d2e5d3c0a88f2c9a0b494c852824323e104ce3ff92310c3656741a987f90fe21c443e7856d100e2014b1c96170266509c487c4cd151104ce2668d051a5a356c6d18c5d1b5608740ae87850266444c4878c4588ee152a18bd23f211e090c8ee4151988a5d4cbab881d11a2235443488b502a2042c18382b70266344c60b821d062d311662283811a410546b9e8151025604b46a24f09aeaa36ca515c3af0ff21fc4b51827d075e1fe43f88a2b2d4528be65e8cd506922ed2515c71d145e5f7cbc186930cd20ebc1808209055e5d0c51587ff2e7e3c244ab83332ad65d32784c7ff1e121abc3788521020a5a54bb25663acc62f042948bb8acc714dcb3157df945e5674beac6932d1a1142517c3af0ff21fc4bea96a29457287451784d314555f761629192afab5f54bc187ff24620a9cbea86930cd20abc1ac871d2db60ebc15787f90fe21ffc3e78f090d5e5f5c102961bac365e6c18e89c12db2007480f86f29e135db42648f08afab0cdc1d782af0ff21fc434b87ff2faa18bc30d93c70f9a1f3c33e86690ada09dc15386b52e7e230406393c32da635fcbee97d9099a2efc2958ce2afbb331467897752e815f6e091804cafab0ebc3fc87f12d461ffc91897d4afb358e42668cc6afab0a9cb6d86930cd20abcbea97d70d6a188c22757d7ae7e1ffc3578359066a0b2410485eaafab08ec227577faefe331abe9c61b0c0e1952be8c2dd066940c68208249206141debe890d3049241dabe8c253048e49babe7c6072d195f36be791e72f9a4192be7d7cf2f9a090483b57cfa136090c92457cd849a091c8e057cba19241c4122905ea0ff4fec83f57c999ba12d467857c7891a11d48b257c5896e37e2bd5d08127f64102b74d6e924de489c12190d2add35ba4832824520ed5ba612897aaad2b425422092daad1748fc12592ba818f07acb9f88c101c64f94a9c81a3018e5a54b74968aaf872504ba257c180f60552bdfd6a718055ef68f5847d23d941ce8399061048a4332bddd10104864452bdcc1f1074a50ba925c24d0486492abdbc24723855ed6818824520815ece880824b21d95ec6911824b237953fe7378601008a53fabd2d7a506b15ebe2958de8af5b26c4510852b14515eae8e0824b244d5ea6494889aaf4f0c24bd2c31d060d5e8e2fa935ca0a346fc835906320a2092482b506ba0d6093c1209074a0d741ac84c51bfaf46094c123824d237d5e8e92391b304964792923c2510486491a861c471090a430abd0c5f90be6489abcfc5f50bf618049a1579d88e249a2bcdc625279d5e66312829b279d41ae122906aaf2f1854bcac2452bf55e4e01c93f682af1a4c0ab57918dae1bf2bc7d205236e092c82d578da1020914834578b8daa1bf2bc4d78921524164122906caf135e248fa824b23695e26121825124ad5e1e3888656af0b18dc6ed57838c365e063018654aeff32dc1c08c3aaefb334c25b8cccaef742548f0824324855de61d796a2aebb0e04bae5777a6c63592bbaccc518720e0465a5773898e132456d541599aa33442948ccea77b50549de577186b20b5cb34576fa4864b6c1259094aedb334c66684c119a15dae25a8dc2aed33354668853717695d9ebb385330a6a2f02bb3cbbd0a7233cabb2ccd3099a3342918c7110f05472e8e5824b04a246c28e5d1cb048648c2bb1d763215210cc84f5763888210d4979559d8fe21ffcace51a3a346051c962563f841258fabb0c04327ed5d7e020904aad8f17e49f04d7f9afe5b1aba3d747099a13246c54c77899212cc63b575d82ba3dcab45c11b2d155b4e1cd837aad8f5b4cb63575b8e4a565aba5d3631bb1592e0f089ce951f26fc54755bdab7a362cba58d8cab7b56f4269964aaeb3126454956a58ff21ffcb525757903a0f52baacda10a622fcaba9cc8b070235eab7ac523020926feb7a8349137d34ce69c84c11a65595e1d887f90fe2595aba8cd490676308aba7ca0314e22b6c1c09740ae9b18942f5574b8982361ab90c31b2e420a3aba4c12106115d1e6c684c71b615d1640e86bcae871fc43ff87110edd5d0640e86bd12825252b9fc1b90392038aafcc7f90fe257e2b9ec91d10e616bc5f2945d174d5cee31a86bcae730fa42244d7fada607840ed8ba6989b35fc1c18387189935fe6bf8381191d5cde0838502ae6b09940b3839d06f5506e2ba941aae671e040ae94beae630ebc13282cd232515263bf815f0af21522a5fd4bf0f611c260f081db17510b3e1d787f90ffe00bcb888709059e0c1c07e86f2adbb55342cb4d8582da5b7264ac4cd2c9d2a3e54789dc98a332541c1838718a1325664a83811b09591e3119646ae5f5ca45b2549d8b121f2aa0dc8130706506ca4e8c46a98302cca60572d80b608b2b95c12103494e66406853727315ca6b8e8b17070a2d42b93c58329ed5c963418c46ae471c24183493590ca24d2b79c8192de55c8645288b6ae3f54ec082571d87060e1c58a571b897237dab8cc7f90fe2))) (q (ReplayFast.packedGroup 6 0xffcaae57e5804e11b2bf1ce87090e3ddabf0c7010f055f7e28c806d082d021e39b8522810b021c0008084afbb17f448b86d72bc55f6641585b0afaf1044b6597d58c4e2022be4d0030ca15f0e41585b6af63081415157a1a9c60cd2040c505010213fabccc06908255e2e0f283d2abb316841de86a12bb20a4a9c8c04104224e440875787811e017c03284aeaf07019404757798376070ca9c96f7023e5662bb4c67508cd5d9e3f687f70ee15d56322864b27a15d4e38e87d2ae9f192432193d08233016475a41138232001408957438c3e111432a57318c06175c33593ed0ca5554e0fd824300a6554c106572181da03ac94e4c2f870630ba928c3e924a15c7e6588c33070232f2abfc0af2c1255fc0175717868a0ce45ea56f398ae35541c28d9cadcb30c46658385195d324e1c18c92adb73134b7242a185425a82b6bc81b102236e2b63ce111c3e15e464556999bba362c1c38c689de300ec77854d384d6534ab40c6012f4159de33e96c6acdb205cb79565183be5c5ab1fc73b2d3158d640a96d6aad71cf4ab555c986865942a7cc73b2ced42fe01c90bea82b20aca4953878f1e5a02690c78b2cd91c6e3a196348c6718acae444dd87ce1372099c3c529f1049e0958126818f348413e80c702665ee431983af0e365d0c34887f129263bb4abd87ff01be038415396a12db61c741848301008e58fc9c3806512ae5c7c9d3471b8ff21fc430d97110f9a1c6cbc353bda77a5052b8cd2db23c2091492157118d7e5e0ab71cdd91ba615cc63546338ff21fc43199778ab3b567412782492375567690e824124d54b9e92f82412401494631185ea945728ac242848d08ea4542622cc45090a44ee2469130988b4b2c243913a8c671c7434880c702665674349968d075e19a4045808908365ee43cd87f90fe21f3c06f80e104fa0a9c13b979906020c24b6d82092c7e534ca4984470c46591c35a86f12e22128cb7780b112ae0654b718c19099a0b3c97386330c6e4944b8c8c4519195b8e969913508fa4b12973d2e723ca5b8c9645719899a36cab70c249049e46f2922d24525c209148f14133856604cab58c017003e02426e6d6b11b9a276ab58d657139e14c455e56578a6e14a44e456558aa605d2099c1331a414cae26684b7156545ae12b889311a128ae5158477090e4caa515d15b08e245aa402c71d060d04ce0998a2b0d660abc06396a10d5e1a4c1d787ff2f0648c4334957b06b2556c4029720aab75ac49cb4a2bacae1fc4a49955b0ffe04ccbc19231018e28ac15796cd06b1556e3f8955b29265a8ab0bc35d26bd556e1d797190ffe031c099978324620abc1ac955b075e5d9415382772d425f74b9e974718ee0e04bbb555b80920b64a168090a6b35cc4a0e4eed803200840484a2b80ca3bb2099c2af02650b3e6798ce10a622ef2099c27d018e1a4c099968d06a6111430d8669054e5b6c35a96d9075e19a41678027100b585c23642cf81921a4c063808b0112201c40282cf004a02b4b4380e12ab504ce3ff923106b204cc515469787fe4022099c7ff2462031c3f894930cd204cc35996db2d42595422386af07fe3064266965718320ebc33e86971afe4d64b8897ad15be2a1431b974ea6b30b24b70935882671ffc91887f1292604cc804974d983212dc2668de7181a494e2988df894571ffc918835914560cdc223965724a54d6616496a4a4a71ffc06386690d261f0c09986b32d4259541f4856d075e1fc4a49841b0ff2494c4e082c92dc21bca929c7ff24625d4cba69253267248749ac96e38bfa57a2929d2530c6e5b8aba9cadf2c722a32ba6d7d9145104ce3118132ae7b4c24929d253048a47c24b9c21d12e55c8635795e52db15b4e2648cf0ad8356e437f56a38992131c2598df6a90b0554a4283ccad43018cbcd546f8382159a6a2c0ad0aba05d263bcc771a894946a37944b24a25a5624390f2ac37444c0c19190abf311c487c5251808a0fbc47089292f164c1c1229250ab1f5ef487954d382de5c4aa37d31324b609148fc544ba49a47ac12292f2a84f4d141229266a32346148c882452349444e88790f5048a4562839d2612406091499f50498bfa010ca3786fe9d1f5f242668e8e9b575d9cbb44d6f875e513a063c2b3018d356e1a38c24818f0ebcb8c80c69a8b318c25b8c6a9a5b07cc9f24a2b875e57e224dd0732f620944121926c818f0ebc3fc87f12d46031c515978309361ffcb9f82a72db609f482882050c4a22dcab5971089371fe43f883af0e3a1f3c2b69657055e1ffc063978324620d64349866914560a9cb6d8d2d0d6a188c80481050ffe48c4ba3849b1a8934b6beb82051a59351635a974b0c464db2696c7f90ffe1abcb0d97d69a5709f418440c7818e34863fc87f12ef131161c08d7c916f189411c449bac72511c19b8957068a0d1cb5d944b1751062e132971282670a9c35a40c78ffe5f5409992310c3618bcace8353066e1fe43f883af0e221f3c2b686690cfa28ac15786972e7e230415380c704ee5b4c35a8d7f2786126c6228d2b17e6356462d8d0302ba0874b609617117222dc6d48873119622543c282570a96052423b818a988b2f246a48d171af63824645821d0702563ca6983cc97935f0cbab449b893613345fa852b1b45126e34b93bb11a2235446988b510e6232c49c97452c2e126c2958bd72d42) (q (ReplayFast.packedGroup 6 0x167470385b527ce367ca4f980b15312e2e6e393e7095a1f842d0859d035a1f6c5c58521037216ccac893850ada20bc2c88c7d1b2a31cc6058df31bea37c41a483870d0634fea6c83d098fb2e2c256852103724e1441787f12b22072428e8dc70c7a182c1ff840b111e1944aee90230c7a12147e94b8b9b8e4f9c3f787ff0e6e16c4a499465270a15b40dd8b8b111e34fa5c5c4ad0fde4e140dc851f07d216c42b6946529261cfc39b873b0ffe371c9f3860b0b3a34543368d3f07fe31f45c54d3f8b4216740d881ad0fb636546398b77181637cc6fa8349070e251ca8183d09a2b5f942f54c7d8cae1b325bfc5391e0512b62ce859f1a2a12b45bf8dc71c0d2dfe68a93e70b3e16742568d9f0c7a3afc3f481ad0b6a20bc701949f18fa0e1c5bf87a32e812dfe2cf84ad0b3a34542da93e71b3e2a662cf859d293e31f41c3882f1c061f840d6868329b916d69f3859f0b3a367c2d8949328ca15b45bf8c7d070e16d443688cf12c116d60d88946895b12b43058d15153234fc1ff85a10b3a16d46fa8dc7904a5fda2dac5a1095a182c68a8a991a7e0ffc2ce949f18e64f9c6ca83870b6a07cc5bb81b10fb602cc2c08f728b6b16841ff859d293e31cc9f38d950fc206b42d985b90b6a15b46f88df50d0639da69fcd3f0b72564432984469a7f527c9f385a10b3a06c40d681b9037607cc29180870fde1ffc2d897f7095e15b46fa8d951be6302c6398b77070e0d24b85894695332a649c287f12b2216e42eb93e70b4216742da86951b8e513420281c9027a12bc69f8d951bea302c6f8833b06b21a0c7ca4dc78bb2175c2d0859d0b3e37942798401004a11b42544a998b4216742cf81b9037651346f284010d5e12ba256cd1530320fb431e860b0b4216742cf93bf0fe220ac41788251716607c6e38dbf1532374c6eb84e9095a12bc341840b0ca217ac3369022b03f182c2d0859d2ce6194430f84af099237c2b39c63d303d4efe68a981927ce182c2ce85b1292651949c297f70ada2e2c0de98252ce61a9c44784af0996166437483ed0b3a167c4ce8b7f0a2e102c9df8808b04b16740d887db1b12375c6338b6b070e02cc7b956738b4216742658b7697172e2cb398dd29717132c2648b8ab03f404c2188fd2b03306ec9c2882f1e6716842ce8f33099236fc064967389a22daa799c5a10b3a37c46e980c909962e2a68ac59d0b3634546e884c9099638441598b889e5303242658b889a2b166c2ce8acf0b4237bc2cf8e0107da182c48590092aba351c68a9687095212bc0e480a901a26044236823f0cda33a410e8f29090a3ccaa99c4a909561ffc0e485248acb158c2b287f92a65531e0b994c69ff33fe42388fd2aaab59cc254545b8f1e1e4c2f550018d4e223a7f6c4c9099638247e1c2b317013d565c084d11c113c0e3f281ad03661f6c7814eff9fda10747e94ee7819212ba76bc5a10b3e166c6f38dc90992132c70493df170138be2cc861f0c4e38bc4044ead8ffe128c2924ea780ca608a750d773153924c630e873b0bd5241614a863292070a9c319488b884e10f47f3463d9d7e240c242863d0b3e166c7e48fc3087a1d3c750853a8c7b240c35d8ea7087a3afc3a784850be212247e6900109ee241c4828ed712622514445863d2be63bfc2e28f551dce0b647bc4ea7920612147e44deb8b42167c2cd8deb2fb2379a750d81909bd39de1c394dc9ce319b42f549039206121cc1289031d723afc24384830be23ab47388ea128b6011473b4e718be23a9caaa80431ce139de13e8e76abcf1b044044903b04a240c7ec4fdf807a24f2481ce931d7e3f2413e8eff274a240c444490b8b4216742cf859b1c020ffc6f7490392124002445c5f100824004481890b120a20e444589452bce3f7c10895f31f6a3de4122981eb04b10ccc12582190525fd2af4c82b2fe9182e75f95e930423a4c3058eff0c063f4cc0d93a511122424c1c583b8ea656cac1ccfc92003167c2cd9000b06f0054046583589123f62c19c3ff089160c6242901caaab167c2cd874f2aaa0fbaaf4c4872bd260c2aaad5550a7560c673b860b090a3ae2af4d81b0bda57a2738c4f71ce160be36b82beb05b0124046809330530194223545b87de516c26f581bb03660a4c15c4330862404ac14d81b304f3f4cc12c43d1f91608e0248090b037180cc0d98219fb2123474944df8daa16742cf84deb03f3d549ec8f28b03b011c048581b8c06405621884852029606647a8902abcf16842cf95e69fbf093ca394ebf9d7e3f7ac0bc82f27993afe2438ebe80fb090c01b82111112212c029808309ae01f2aa4c6df05813d1e30a805311b63d1c4469548ac530904186820d000622042e39628b02b0f0c39c8808a98b1a24a62562183be01d4b104f99815e3e6220ac06f08290ec61d887d2b027192432185ea882b18ac20a58118e7e148ac07c5d70b9e195aad9c5ff2b65603661980751741602e2c0857518f91ba637686e91011602639d88090dda1492c03c6210479601637186e11011600e32786ccb00301d460b547f8236047ca304f8b818251fa7c3cf8b1f0e074abffc6030ca15ff639a87330bd55c3e345970eaff720b41ab97eaaff31c94298875cafef163c2d857f58e6e1db2bf9c7372fe30ffc9e197ef839212babf6c64f2725145609685310a295fae1d185c2afd3191c32693d0afcf) (ReplayFast.packedGroup 6 0x166c7008abf157a25ac24f8e0d0e0e1e2c38c89c12a6a117c2f58a95095e10043138e2f1b9220242198e2a952b166c2cf8d9f157e2af409b849f1c1a1c64383859d1c0225ac3c589c12a6a117c2f58599039e129480184471dad127e6cf859f0b362a54704879b09a22e04064849f1b3e166c2cf896b152a1e6c2ce8e01026e3d9e22f8e311e27182434a4ebf8b36167c35784c909a237245c084011dcd2a564b58d9f0b36167c55e8abf0b3a380409b86a71d7e2a5463f938702d2382c0908ee5075a0682772c6a70b36167c0dd81eb095e2e0420084cb1b91382ea2d85eb08be15a254ac13712d6367c2cd859f1f7629ac2c08fa894d70b8c17d82f905de167c2cd87171c160e846d085811dca3e347898f6706920d1c535804101d6502a4b5cd9f0b36167c2ce8e010b12162c7068c7f12d62a547ddc3870562368254ac1371b3e166c2cf859d1c0216242c5896b18fe38342b686f50fc206c43ed87af12da21cc4a38fc292d7367c2cf859b0b3a38042c48e0d026e15b455e8abf0dea1f843ed8e090d0613443d58b8112d6032449c849f08be33847dd8a950e061c4cbfe89c12bba380a7ddc7e90fb618dc35e4d9f8b62367c2c18dc70b69367e6cf80d50b6215b49c293e728ca06e40dd8fbb2936160c6e398249f77132c6cfc5b1026e167427a8583095a524c1ff8b6b01261b1260ac59d0b3e367c1a48c149f6b0d449ff4f038dc61b947d34eff82e61e5c1bc48f7929623dc72c4ee18c3e579275fc6090c0a1b3275cc4871d7135e61ea8d790eb13ace5b684d11bb1156e3fb85171215149606481cf03921664404852507d2102c25283ff0b3639c42ae945a8a4b14942ad84a89ce32a74265899e9c6339c47184e77966213446784e038b3239c470188090aaa38c6c188fcc9c0738ac2428e30893f223c701855d0d4e5c5424f4e71890660d272fc6af081612ba445c88b1dfd3966c1598269c9f0fac3048e709c0f601437286e1039614825c3c4850d763f4a2aec1370c12380c24fcfff08e23f6209bc49f026e11942ae8137093e1fbc5c34e0388ea12147dd4b878b0655340dc85b296ff1fc43f797f08c1717642ee840b1531157609b849f0b3e1574305882b105e383c2688b850f1f07cc31ec5830b65182e09b8465093d157609b93e7093e18f475f87e90b4206c40d687db0b3e15746c985831b8e16c4a558ded181220bc63883491bd20e1c1e888d52e8221cc3d1818d021614122aec55d026e127c30585831b8e5adc2d894ab0b6654dc41781b7037607cc22f95dd278212bc2cf878f099613446e58ac129711e3e2cf8b8717062c7434185812039157609b849f0fe211962c185b0826f119409b849f0c16167c2cd855d0f1e0fa41ff840308022af4a2d84fd0a06242c2b685890b16042c7068c7f16fe1184091956696ff167c2cd8abd035a531c4478d6d0ffe2704b3c952e8f1f1574232849f0f1e1184808478f893e182c09b84650892166c2cf84ad157e2af42818e030f1e011c5bf84af27fa1ffc70486f309a203eca938b8096ff011c5bf4e03808e27042578b7f81920344046455d88ca04dc24f860b0b32167c2cd83ed16fe11242738abd09de13b44e084a9095e11842ae854f0376073ca8f850496ff0fb42328137093e18f4305859f0b360ffc2008abd09da27042f5845f111e03245bf8ff9088a3384c008e5908e2393a5bfc59f0b36267c5c083ff09e22a6239dc16d005d119639d859f0b3616846f38137093e182c22884490c3e101c2cd85a115662ad4a2d859f1bce139c27e850308ca15ac6c28171024600ba232c5a10b3616246fd856d08ca048c2d0859b156a2accab344658b3616845598ab528b6167c6f38d5f18ea042c27381ad08ca17ac49886f3056e0b34a978d688e7716842cd8ab51566167c6f38137093e18f430584e70a06011c39d84451fa6121c759473b89ce53e4ab4851f0fee1cfc0e0937d0bd611942b541378b42166c09b8dc11296166c2d081371b821cec30f96728e77166c2d081371b82548c3624137893e04dc273873a9533270425484af08be0724c0885ea9297252c7e4841d1fcd252e21284311f6923de30f95e50d891cee2cf859b0e7504de2cf859b026e1cee7f68dc88d8b1b147e484351cbd1b1621f84311c9d137e0e081c9129615aa09bc49f095a04dc3ff87f9094656c42904137893e1cec0e4888f026e155427e4137893e1cec0e4888f08c204dc256840d07d218f475f86c5200e137c47b88e10c7a3afc2cd96731fa62a742fe83ef006200ba362c4ad0e76146c2cc81cb1012127c0e4888f08c204dc20683e90d8a00bc09185028d8b166c54e8ea1139e20a43628adf202a5bb47e4473b895a102c1f4849f0c16166c29087f70e76242c447845f0bd62a74b3984ad0816182c29087370cad242e0e184a50ad512b628f851d03921ffc257449f8b36167454c8acf0b4237bc2cf8e0115a212b4305849f12165a1cbf7851e893f12b454c859d0b36167c70093971a8e18f46e8849f1c262dfc2814c7d8b3a166c7098dd10b4237bc3539689183e14e48094b8b83d64f925bfc59d0b36042c60f834316fd127e256849f1716166c54c859d1ba210c421f84ad0b3e380439b85210276140cc0e8e4e97172a642ce859b095a167c70087370a4204ec6e88ee11f9210d4c0e8e5e9533371c5c585b58b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x166439b87692a9a38a40e0938d0ce215aa0b6c1370e2e05b2292c5251d723f620b6c49f0b42166c0b68c0c8e7705c439d416d8b3e166c2d0849f1bce1f942ce8def09ce06cc203860b18ea2ad455981ad0fb611443f4817102e605b46b4802f008e022c27f8b790ada16246fd852529811fa62cf859b0b42127c6f387e50b3a37bc6fc888b2a9a1ffc3f7963f09ce4e5c6a087bd0dc22ad455981b3080a516c3058c75026e159c2b585891c9e510c6fd86cd0fd20bbc6fb94ad170e21ac6b4488b8b36168424f859f1bce1f942ce8def09ce4e5c6a087bd0dc22ad455981b3080a516c3058c75026e1bd43f087db0382159c2b5856d0b1223bc6fd87e90a4a1eac4b488b52b920adc1be870b05de35a4727886b870a3eba3f4cf79090e3a223f2c59b0b42127c3f241b38b42166c24f81b30fcb1b146e041b3893e16842ce859b1bde111c22480730b3e379c8048d410c5e04dc37a87e1035a06cc3ed8c0d0f7a1f9439b8df92afa256c4a9886b1256053c273810b09fe15b42c48dfb0a4a1eaa3f2c5a10b36167c6f3859d2ad237ba3dec33f19b51b1624f86c51cb2406c4a54525891a1492305c49f0b4216742cd8def0b1604dc24f85a10b3a166c6f78f0302d21b8455a8ab30b3e379c71885b504fe068c9ba81eb289a4d922dad45b1c9e15a2292c4851d25137ea9887ae893f1b8424f87ef0fca59fc5bf85b50a4a137c3f8859b0c161ef475085eb08be223c0648ea91d651ef63de849f0fde1f94b3f85250c162dfc2da84df0fe21fb40d6859b105220c42738d5f2a52553425381c108be510c2f5820915be2a144e796ed153a296c72c837d275218bcb8447bd893e1fbc3f2967f0a4a182c2da84df0fe21fb42cd87bd10462b9427385eb08be129a3dec49f0fde1f94b3f85250c162dfc2da84df0fe204dc2cd8ea10bd6117ca9b888f0f7a03247548ddc8fcb167c2cd85b50dc22af455f852509be127c3f2953708be17ac75f8e091046127c2da859f0b361f9437084df157a2afc292953708be17ac75f8e090fd23b940b48121033d1fa637084df026e127c2da859f0b361f9455e8abf0a4a54dc22f85eb1d7e382470688311b4231fc2c0838714d63ea23f2c6e10b3e16d42cd8abd157e149426f849f0fe21fb409b84f5094e117c2f587e511ee37223f2c5b5093e1fc42cf859b080212bc22380c90c8a3d52370c71f026d19461a483870c1b242cb0396e68b6b149424f8825105e04dc2c18f672a6d156e1c3855a8a4b127c2ce86e10e8e14942da882f106630545bf860d0cb23962306c83316fe2ffc1a48d888b6b166c2ce86e10a4a307c2cd859d069633a2292c49f0b3a167c2cd85251c0216d45bf8dd08b6b1494370849f0b3a166c30685b51c2a209c4118da9121638422dac6e10ca2257446b89511166149424f87ed0b3a06b40d9859b0fca36a42da96e68fcb127c2ce859b1062384426b82af17111836370865112b224e4292849f026e1bd43f487e10b3a06cc3ed859b0c1a5cec708460d904620c470a860d1b51194609b86f50fca1f6c3ad843d0eb118363f6895112a622cc49587ad0b6b0dfc1c38383190a35d49b59693056e3fac6a345258a4a127c41285b48a4b127c417859d0a4a18345bf8dd28c1b127c41786e10e8e106cc0d894b1cb2102c3284525893e20cc37081370b3a2dfc2648d891116183430486050a4a242c7ec8f19204618dc791490b826e1bd43f281ad0fb61aec6bc488b826e127c41286e10e8e16745bf84c91bae20cc6c4882f0fe23ccc3418e5f111e1944aee85251f2a408c17986371fb23c8c78c46e1893e222c419890b0dc1222e24f888b0fe216742cd8e1310525fcc70884c91ba1242e2ce882b1b5a30841a28cec8dc3127c370888b8b3a167c2cd8e0110563812370c6e1093e1fd43f887ed026e16742cc859b1c265fcc9c687671ba23e4421e8f888dc3127c2ce882b105e385c5bf84c91ba915962b28349067a2f4a2b2cbf1068634a22adc7af29ae5b9a292c1370dea1f940d687db1e99137e3858136894f12a4485888e893f04dc6cf849f094e1b9437085252a660ffc2ad84df0a41156e09b85d10b3a16642cd8dd10e06381c72c862f18f9149609b84a70dca127c2cc8e07094612b2253c1370e3e127c253855b1b3e16642cd852509ce12b41ff8e028ab70fb41f583e92aa914964e0860b1532516c2f5845f111e073c2ad8808894f129c24f8d9f026e16742cc859b15a22b3c27a84ad07fe102c6e88e59303627042f585250e6e603a292c5210392072c44786751011129e24f8d9f026e16742cc859b094e2b3c29285650816128c703888a8acb127c09b85650dca12b22b2c59d1b3e166c2538ad1159e127c2b289c1095e072429281373022222e7278e308acb04dc2ce859b0c0a222c2238dd08a4b367c2cd859d094e2b3c568849f026e1574292953309521b944e04525826e1c2c6cf84a70aba166c2ce8acf15a227042cd84a71b3e167424f83ff111e3ca46e844a7893e129c2738564894f127c6cf896b0386129ca9e852492d7127c6cf81370b36397c4b587f70ff21b8c25783ff1702380e75082b31ce12e0609b8e4f1c0525ae24f81370b32139c2b381c1038a3ab4c0288090e6e25ac54ac6091c6125ae24f84af07fe397c22f83eb1b3e166c2f58a9d1c62516472c449f9b3e04dc2ce85990b3e) (ReplayFast.packedGroup 6 0x5c9224bc0530be610ec24b46dd82d216340d146c5868e4eea33fc7390ee9182e305917d090a4572332c7252b522544bfc46638c6e095a0a9c15303c2545a328c48b0912456a320c3ad0359185e07a95488c1b11dc24391fc8c17121c24693468b93121c24693428b3319b4236442b8cfe39d21e5d64d03a50f261e4913108e244ca1e4c48708ee4b0a1dac20704060a0a1c6c4850b310e2630085f525910d3e01e93a32ba602d21a6c60304be1a52188c48d090a4552187c3472be90b0661483451b6d0afebe39350857b0d14616425f8bae173c32942258bb6174c32941818bba1754329417f8bc6175434a41458bc2174c34a412f840e5ec2079d39726ed03c680486330e3503be1e2882f0d52202202ec7390661015e163832c801f1fe41bc400da9fa0672001c3bf07860ed413c8e2b03fa0f2477e80031f3a09d413f83ad075e3cfc7488fd710ee00f4330947d27f622044448289112e22ac13180571fba003c0068f7705da3b54075842b0626089410e801113ca286451a817f079a1e7cb4e400d8cc251f4440889704c6221449b8887117a222442a88ab27f60a1c14485fb007a0904006400f80ae3f741e48efd00063e74748827f1fae51f444085fb04ea3cfc330803d10ee09e40fe83c107863d4caef86411f820f9c36a955300b90036330836106c61b5c18682c1001e002c0778617001a03c40ed81d7069903c605a81e51885015e0018f9d04ea3cfc13f8fd70cc23a4443b83c91dfa51f4440889704c6221449b8887117a22ac13c93fb050e0a242fd803d075e07f471583b507860efc17182fb05de3d4c76a8f7706c20d8c0758241061a0b042e486db106e015c006817f028a4e42006c1b511aa24940068d31292a1a12006c813101a0d3a001c3c1078a000c79f960904ee3ee47eb84811d21000e1e48efd04f20f041e1800306ba3d4caef80a11f8200f40068fdd05ba0ba47bb8ed50482083444488631eda3f1a006c3c900060d747a980a11dfa00f41e183c12bbe3f0449e888910c63fdc76a82db1eee18347e3400387923bf41e083c300063d4caef80a11f8200f400682db01e23b5444488631fed00361e183c100063d4caef8fc107ce0f2477e80a1007a21dc13c81fd1c560ed47bb8241041a22044448887112e2154464825f04c60a241438665001a0894188830f002203cc07282d50dce3f740978181036a24941e587a1071504be1c680b507121e840f29410801b0f2477e82791eee09041e083c3193d000e1e48efd04f200340978f7704820c3410785bd000504be00683c91dfa03c401e8e9081e30f2477e83c3077e4e8c49e8e411fba01f63b48358801b0f2477e82791102225c455812f1eee03c403e85c705860afc006821d04bd04be1869629000a0af203ec88101e216f403e40f19156225c1e4941904c6025c00682f50c160b0a03ec337110222ac44b8e2b04f20f041da83bf0b8e198c33282c3057e003409780eb01e20c4c12f8287195e01f45d881e12a9501f61df83c1195e3a441e48efd1c5609e41da807d196e0acc06d8b2480fb207449281b503c201f2320c3c10786577c1708fc101da3b521e4c6511ea61904715827907820ed41e183bf0d8a3ddc1868e9104f609f413986e11f3a3f5c79f8d1d2bae0f241e58289050e226c45782bd057e03c407786dd0db65042362c6511ea60bc476a80eb05e63f7436b86511ea609f413986e11fae3cfc44c8e908c831b1432082d91ea51906362827b1f3a0bc476a83c1037a07141e286e10c823a42362c6c50ca23d4c370c27b04e62f347ce4651814209f47eb865105be3e72362cf7707820f0c1e283bf19fa33fc19c8c968ca30f041e195df05ce0b947e08fdd1de23b52320c19d0306310231ec6150c7d18361748f111fba1b3cc1d460b8dae3f722ccc487090645da2c2c1e103ca2c1a2b2d70f0f9908b630a830d04921904496888d115608b400582c08abf3d6c041455d803a60da2adc4d919b5044675781111fe915662af855909fd14960dc85b8893f1cdc28e41b38e261c0c2f541b1878a1ac440441ad83d6068a0b6c61f082104de0b693e7093e04dc37a87e10b4216740d881ad0fb6167c0d98de51b2a15742928df50b0a56446f9856d27ce365437a949f09ea4e5c63985650ab5149609b87c30a4916160f78c7303e62ddc2b683870166137a2aec5a1093e16740b693e71b2a04dc37a87e1035a1f6ca5585b1181631cc415882f104a37cc6f886511be906ce0b6863d02da06dc0d985850b32153c2ae4599826e2a542c2c16d0dc21b1424f85a10b3e182c31e859903721614638944d18c51616273816d0b0a4f9c24f81370dea1f842d081ad0fb6167c6c98ded18120e1c2c185b11bd620bc1a4860d1bd1182e0b681370c161b8c37285832cba16ca370c5872955182e0b6849f0b42167c2cc860b09ce2aba305c13702da16641f6863d036e160c2da8e308b0b20942c285b08b3318f40db81b38b06159c3f685b082db127c09b85a10b3e166c6f386e10c1631d40d987e5080e10140b685a10b363034385859b0b422acc55a85eb0b3e379c2ce8def09ce4e5c6a0862f28b61bd43f087db0f7a16646fc957d12a2254c459892b2b920adc3f481730e7635a438e81231bf613fc1c2856d0f5d1fa655a8ab328b615ac2b394430ada16241be8dfb1ad20e143d7459989ce)) (q (ReplayFast.packedGroup 6 0x2bc453c81d72a5d006e212841b07d2008c00d929b087202448444a1f85c20fb450f8a27147a142452a4a3d87d228f255ec3ed14ab53fc8ea4a3da9fe4742513ca1f07d228761f5841f143a4a9a50fc3e907da4a74284929a8cbf138ca284619aaae504a271c4fb05de0b8c1f6865f143e142430c91cf224a465c945803d2e423db442d886111ea221c68484e28c33287c1f5861921de11f48e94a1f87d20fac953929b143b11f4893465f87d20fb494e91d52552186620f94fe8bd3071c40444dd8c0258ca1efc739065d09861399286844b059c1ba402980520fac13e82be841f1074219934a841b0f7454741fb83f617ec32f9587274500a6014841b0bd2008c00d8090805b2af4992847722a900a601494ff005907fe1c08992805b0fac9098471005328f49008029005a22040ff93a3007a45520ffd2010bf617d42ff933b26724cf436382250e220512016c3eb264a287490085db112e00b42fd85f50bfe4cec99c933d04ee1b1c8aa9281278e027413092c5050a517c973402d87d64c9450e920103f60fb499783e926360f7c016945f24be4b9c30c92c510fa1b5436f933d05ba4a7a016c897050a07fc9408277267612048aa402987d64c941f4931b0052381424c8a1e8053517c92f8a55258a3a4c9778029250200b4440820d041e5bac2ff82f5267900b61f5932507d24c6c2f2802d112e2234a068ad906b60d7418582d5253d00a61f4931b28be497c30c805b07d64c9450e81fb07da4cbc01485e104ee09c499d9155298e17ecb3d803d013a289c26e8880943b197c3338a1d26753a4e1f682ef1c070bb42814a558bd250ec1f5932507d24c6c5438499285128f62f482af287517a61f48f050bd1287613b92808fb70b14197832d0fee1f6a2f4d739147a17a452a8e030ba65ce42ed8a551d262872701ce03143a49ac12382431d4a4872701ca1d04a2094c12592431d5a46ea52ad739143a295483890c9048a092482f8ead212928f651e8e0294ab0fac86083e9217a5ce42e985db1d4128f6b9c83e907da3b7c54b8a3d14aa3abc75c835106a6264c4e18aa903c204b440c872507aa234443489551c5a584c3ad4eb9ae723abc50e83e907d64b4c967977b28be3814bac4eaf943a174c2ed83e907d609341299213241e4874750c655141e5d6252aca1d04fa3a8452a92dd1d5b0bc417994509d4b0fb496d82f105e6140a52ac3eb04a64d3c23d9356947b5ce485a8a1d147a4b141298ea4947b28742e985db138601d44ca8a3d06a62aa432b93390c6e0acc5534a3d943a29542f4925f043a0a9c51e4ea5a6723a862e985db1d273bbc4ca80751385380e1f590b5218211f481e4ad98c325cb2545c7f70f992a1e1f483eb2db129fe327844693270fa453f89932d662b649ef8a8a932729fc54384cf13252b661f483eb1c0529fe1f483eb15b229fc5078a8b1c071344b6c899295b312e425b89932a2a2a2a507c3e907d6380a500ca0115b2283a704c2a71c113a46192823c9d1314dc2958ab91c222ac2738d7b304a25eea72fc1b707b939661f6812109fd0eae0f683ab285d38261528e0895b32b645734e4187da1c5c27e4ad98ae62b62718c35727fd38be29589ae9c57205431b9620940328042bc857f15a128065028571140138a605988f69c130aa47044e17858a0c02708c7372cfd38267028a7f151613144c94e0787d208942234e058d660fa41f580d30961380e35384a89c030b1402e43a38c9e60820d0c1ed074606826fac34b068e2fe26f9cea92ec937c63df87b710111c5638a87729bdf59646194ded8c4e1d0caf24deb898233326f2c383188d3756249847d1ff936a631387372bc9367e334866b10113656241848b22a9364e20287432ab536263da87b70a09361641087749b071c543074c938faa03ca627d56d1926313c1c38d8299270e046494d79aa9e440a6bac5c90e9e182a6b4ccdd098633c26afc4691455355eb0483972afd2ace3ff87f10ee91c360668ab28bdf5e7cb4092070bde4812380c7010e1a17aa6a3c3c5019602b40e94511825a14ac0aa93ab0a210b3eb3182ce9a53209c7b0463d907618f267fc48d221d325e4d184b9156d17262e48c9722f133f62428c72992f1724242915898fb10642eb846e98e711d49944c438a9e165a620c5970a9e140a60acd850b2d302e25c8d9697ff0fa420296750bd52fc625c8cda97a701240464bcd8192030c2354b89890e44e25c3c48721e12e068f2874f23d12af62388abc96ef0a143194abd890e4592131c35d1ed2098a559c463111d2abe3009610953b1f0c7894a998a6204b4b2d8514952b1a9cb6f4a6b8e6e148251ac26505452866322844693cb06ccbfa422d8dae08b24b5d479022525a63a1966892b705346ab495380a6254a079c0f32881256613982a292a7091caf6494b8cea155423649398aaa5da249bc6d52b6524960958fef2b91242e1c0949691ef05741c2818e832715e40c948bd867653ea44cc2512c75222e00184871d492216aeb8897110251f243bc5a729e121ae37582d490ab174434a415782ae4d62427c505203e140a3f4c299279d146e28d84188fcb0e5c7f247e1877604ac42740bf817e308c25b8c0c817f12d405f47db83820de23dec81302be15e47b947a18e7a0b2419a479f8702525c0ae95588e07091c125875c8dc71e44b4146e1901e) (q (ReplayFast.packedGroup 6 0xfb428f81c909623844286887509c6239c57184cd15d5239e29b8937156921d64c6818c8a1b0fa40c6967f07da147c0dc87ef270a06341f4967f0ffe0fac1f6851f039212c470884df09c614341f483eb0a6e2a7c515886d8d8e111a3cec4b5138914960dc81c1075a5592286cae3096a2ae226fce1109be14d429c8ae289bf38444e9853313b90c661f483ed0a4a147a0c9c59113e506362f285d30bc2176c18c88e7031a2b243ce8acd101a0dfc2b683eb07da16442c189fd15761dfc0af850d13360764059819309be19f437a87530a060bb496b450d87d614320c6c31911ce2b341bf856d031a2afc2c8882b0b0627f455d87af02be2ac422a94c3276a2b0c48a951510ea251c4cd418d86320dfc2b685e50ba617842ed83ed0742264c38b89ab0a0627f4085818d139221b446794831445239e1f587c914550c664dc899306322b242f285d30bc2176c4e4853711cd26e652289fd06322b2450e8acd14aa00142b68a5d1576160c4dc4a5d870e076c40c82b714ba3d1419b87532ce2042c17f4a5d82be0e1c0ed83eb11aa233c439892b031a063caa380eb1eba5ef252ac38703b620642b6853706922afc7a2858311aa233c55d8873119624ac0af818f276a1204aa34a1d86322b242f285d30bc2176c2c7879c863329144fe80050ada0c644c98a1d159a163c4dc4a1d856e0e1c1f687170a060c040858337031a540c7a24319855e0c64473d3e7157d0c662f085db0ba617944e48535143a2a5a002c319000a239c4fe8a458b2226e655f8a5d096a2ac24d0c769088d239e00288e7134222e44dc852b13ba001447389ab134126e657189ab82421c5ca2849a78b2a26867178a04813b0fa41f583ed0139239e2c889af0a6214bc50589f308bb505450e409da69a14249a44005800a117404e400591ce001404e852d0a6205ec059858f13c226041c394931066264a473c005013a22e6294853113a5027600283190bca174c2f085db013a1e7655f85371391027604e858f159902761f5879b013a266c286d515093b0514515409d8f3a283c25c8ab0800b0c6400283eb013a1274564882b0b1e160c5668abb0a1a1ebc55884552986450c56180b32a2a266a3d7d493141e266c3cec4d1158514361c38e311325142e2469128893b117404e80050b1e12744c993ff06ae0ac41578aeb09a2269a24ec38713722bc4297882b02f6524c05989aa88bb001445c8a4514a9027618c856d07d60fb44d0809d157e2aec0ee94c70b1229bc5668781282620441c2952f117e042c4b194510dea1eba04ec9a1000a2984293809d02f70fb40bd850921f653fc8a9417b87d2453ca7f90f6813b149c1f483eb07da299404e817b29fe08fe9918509262d05ee1f483eb07da482c2849210813b060c29383e9013a14240bd84fb230e53fc8cf417b8a120fa423e91fb047e4c8204ec52707d20fb453c84fb013a4834a7f9318813b05ec0ee859f0a16143455e881108fa02741f691ff1f7e4cd401e879d127a56cc44085c711ce127422e4abd87da11f48ff9335007a17fcb60893c94f3060c1f691a129fe4622532c8b9148b11f41f483ed148929861f483eb07da2b44a63858914e62b9c1c288b914aa11f4522d2ed0a124ba24d0c3191342291455f8ab5143f274c2978a1f153d29761f483eb14ba5b644cd4a5d89b2283c5614a45863226845224a5587d20fb48a0850922892916513852b0a4e28f64e28a1f1385289e2f285d30bc2176c55889c90a6a2a5c50fca87143b0fa44f5d43b089126e61c389e0934315040bb8319000a165c25a8ae3157e1c3c4da899306ae5ee425c89a0936b115445c838114e61e34a278937896e2b7245cc3e907d60fb497c850925fd0c6618c8e1107d20fb428f81c907d659fc3ff84b1157206e43f784b5270a2b8a18cc00507d20fb476f8e112cfe1fbc28f81b9041a07044dc8537063255944d743198a6e0fa41f6851f03920facb3f87ff096227140e087f70ad6272c39081250cbe0c6445988cd117207740af9471126e26d24dcc005131a59fc39083e907da3b7c70887ef0a3e06e410681250cbe0c6445988cd117207241f587ff096207043fb856b13a62b4455a9565140a075c0af893728e229124c6d67f0fde0fa41f6962b0a3d24de4748e088cbf0fa41f6851f037259fc3f78e111dbe26e4532853714ba16e4a498a6109a22632106c337041902e632f83e907da147c0e483eb2cfe1ffc25881c10fee15ac76f8537140a29745688ab503ae057c1dd859d124a02e406089a1054e291232fc3e907da147c0e483eb2cfe1ffc25884e3938a12d44e943a58e721dc20c6c3eb07da51740118a6f298e2aea011c1db02be063200dc77f10261eba002c3eb09c6197c1708005255644bc23e92a4800b197c0cd8a1f05da006c1bf810b0bc2176c2e985e5139227f401182e107da00148e79125253a08fe01e8936800b0fa450e85fd157a1b5437d93f7128600141fc402383ae15b41f58537157e160c2c78abb159a057c3bf880d297e59c433e875325ad006e32f84e3033615b417682e102160fa41f583ed1dbe384400d8023141626bc4f583432516448423e928c804738441f483ed1dbe28f401194ff2399008e01185db151e0f1c1c883a51c1208fc513875323b648f41208aae947b38441f483ed1dbe4a2c9528a8f0ea60e441d28a2793ba) (ReplayFast.packedGroup 6 0x272c51d4011949608944f3818d0036291c1cb8a3913a60bb44d989b51476076c48688d112aa20741048205002228dc4b48353147e29240a28a10802326d451d81db121a233445f94df28261e040ae88cf1256235443988d1116a0e1c40e897b03f20ae415d812b13ae04342c0818f0f624e2c04d93831a5e2274396801104560c6a4ebc9b51476076c48688d510e64fa4a2e49d3936a28ec0ed890d11aa21cc1048203060a042c4e5c58128b906364da8a3b0412081419b89b306920cec0c68a48873b1a0c3d642258036082410183ad1371006e4da8a3b0e3a292c00d83870706279c1128a388037291c38e8a4b0dea26d451d881d0036279c11283ad14721a0c3c087ad12de235caf0820904060cdc09082fe831b0f7c51b401b8e3a292c37a89b514760634520839d003506364da8a3b148e1c7452586f5103a1ebc51c87810b0206321cec96f11ae258200dc579003508961048207073a08924e2c08d2f11270e10485d50bba4a5c94c86c70ca526fe840835d211526e60908306936b0abc1588987148e13649f38a42935f496c8fc824321591ebe0b987ae87370824103839b232526ae0f994a0934f1ab415148c586a25faa24ec1d7282615fc462952f123a052c24e499b8fee1fbc1c88e5f06f1055e0028156932b1accb5f40078dae001c37d4993800a1c3c3fb97e90f052636125825123750ff6bfc83fd0a2926066ee8c690af237424a3c7350c5924de40994e1079d21fe43f8f048103165c04048e7800a1e443ca981291731a44366487f886210fc21290ae90eb493c23b910c8f7b10c4a2547af8412081c3cb837c8f3b076c0ec89908efb15fc3d8477b899e26423adc4cf1351197e5bf93cc8bcb389c1e645e189a212dc58044238c061a52210c421213e10bc97944218846108485445db8bfa0fba2e9c42f258115ae4148f268ac7424c21090988a4b108c21d92d08a1b0e841ee44e38ff21f3a26fc7390665127640885ae87e71df43bd887e87db1e341cf944e867b1c9c19e875a87d74b5489b43e98fee1f3a18cd33f22b211fc99442fda6a645b4996848122b90bee0f09756847f19f4a6e422791ea56fa106c0b301b907fe1eb9788832715fca23418da9c225820a2c6372ff102e60db837a80531a84113400580520fa41f583ed000a02e476f967f0a3e38443f787f7037216dc2b184df09fa13fc0a2871d05f60bf417a8a01041a05ee96394ff23c502e60028e59000a02e40bd8abf29ee264c2f085db0ba617944e483eb07da27f427e84ff1c822b2438e82f505f60d24566838725664ad423c92b882f70014720849d031a14c4297817b155106364ee852d138605ee2868e06828b001472c40b9800a051472080b8828b00142f285d30bc2176c4e485371c822b2205cc529028902761c387bc800b17942e985e10bb6027405c9657017202740028ac9028b14ac4ee4005813a00141f687170a060bc43b981450a56149c4e1864f13ae130451e4145813a02e438b800507da140c17887730bca174c2f085db139214d454b864f1586130451340b9acfe1fdc1f583ed07d2147c0e0856b1c22027405c853715aa1ffc0e484b11d12051476f87ef037208342d580052aca282c22a85970e3a140c17882e507ba4ad41bc944481730fa4b3f87ff07d60fb428f81c909621e7404ec17b01722afc002827d013902e60bd800507d20fac1f6967f0a3e384432f87ef0fee1ffc0e081b903922b8c4e983430ad612c45688ab5031a11545738595140a02e415b871d27ea140c53982f705e24ad41ee81fe831b1e6c0bd83e92cfe0fac1f6851f0fee07042b585250b2d05ee0a281930b06163c2c880050bca174c2f085db07d60fb40c6850305e24ffc4c9823f02f638444158771139227f455d87af0e720e1c5588a5708aa0cec95a417b8b1e064c00283ed031a140c178814527fe08fc4c9859107d20fac0bd8edf151e09f496b423f8ba617841f483eb07da2b3476f851f1c222a3c0dc92d70b721a520c6c1450326163c00285d30bc20fa41f583ed0e2e0bcc9ff818d159a2bc44f08edf137e14e496b8aad0a1a1a520c6c14527fe264c0c9858f0b22174c2f083e907d60fb40bd8edf151e4b5c18c869482f717942e985e10bb627244fe8a551591051613d800582f6063411f849d09c605ec0c6809d047e001415b81450f9216542c48ad1140a287c1808ab506ae26d44c9414587e6063404e83e914fe0512271c17b031a08fc38b849d91722b8a1f9c17b031a08fc1f9417b831a14ac29389c3031a027411f85d30bc2127434a89a7031a149c29584e3130202cc0bd44e3950e1e7224ec3e9088e0634363809c88bb10f498e43f3953e14bc4e9423f8326063204ec3e907da027422e823f090212748a9409d87d20fb41f9809d08fa45bc2849160893b14248a7423f87d20fac1f6823e88bb124c23d887487e70fa41f693330a124c7a0c9c3e907d6117450795150b22160c0c9852f135e272c4e2898107e61154059915e8327117428685832a2a283c54d81931526265422a80b310e9117624e84e310561174473852f154e524c268899491cf275ca4984d11301117624e845d09c521d61f483eb07da457c2849162893b0fac298852d1386163c24e850d87d21432271c3e913ba14bc554858f09c61436a8a89ea89c70fac24e418d87d20634b3f87ff07d6)))) (q (q (ReplayFast.packedGroup 6 0x49548f981ad048a0ad4363930e845708ac57281e9146600441018207050616f4576869b0cfa080c2ea820515da5774ba0924f048a47b2115c4e11026199c467892b04561a7c2bd8a028d3f204c33388cf125608ac2b6972a8ccf0f4ca47964a8457204c051822b143a1ec22a6c4cd140d08ae10182070f0229c4141867d03d2204c0bf84cf056608aa287c4cf131d138605189e7002205dc9c7854d0a1e13840d7815d14d2285453889610afe511c46688a10cce1f7c149821d13962932333c203040e27f451144e193ce028c0bb938f0a9a143c27088d512da2584101820714d22a143c0881113fa1df2270c87313ce028c0bb938f0a9a143c2708a8510ae52c2270c8730412080c1038961119e24ac3338a710afe138408582830cfa56143d945a18b3e5502287c54d01461a7c4f044a18b4223c4ad488410a1e1282333c5810ccd1d6ea0a86528d3f279c0bb938f0d3e2854159854a8d3f279c34f87af10ae16043ad8a1690af279c101820714820a0a3d7c9e705661e723adc8f710e2215c0088203040a0acc4c880b701ba443412190f28d3f20bca46866792c2233c49588130406081c4fe8de48a9b279c0518177271e15322dec2b30eb515362a68579856627822a6c01113ce0a1415a8a330a97080c10289eb2f12080c10386c70505028e4f38209040e1ebc1bb837514221de43f68159036e059c2a68a911466299c56b8a0d0672076c05185bd0af2152a2dec91511ae4eecbab8ae50b722bb2051c0110a9a28cc5088a67043a028c23a8a388af315b42b985b715c9028e2a68a331422299c104820706ea059c5068011043a0814051869f2219028e2a68a331422299c104820706ea059c5068011043a0814051869f220d028e2a689e715220824103837502ce28345198a1114ce004410e8339040a199c05185790b7a1a7c884910b223235c417a90da8d3f17542f18695056602cc4d445bd8406081487691b32386060c17a917e8af30d6ca0688971102226c457854d0412081c1ba8167141a28cc5088a67002208740db83770fda1ebc10182050af243b40c48a3d147515e61048205127a4e0401e91088a9b279c104820706ea059c2bc8a1f1422289c52189ef067200443d7821d02b20ddc3bc835b04060a0c51b820904060814103854d21da44248839111147e442c33380a31136225c6b888af1102436c17a9119270224f22a6c01113fe08241028207148a291c01e8a49245e48e404d94190b7a1a7c488834f0a9a210c454891494930814103940d08fa48b2523c203040a081c8d8940d2371291644b88810baa178c1028a451cde4e9493186c70d2929161018205237211f48db4a438022279c104820706ea059c2bc8a1f1422289c10e87af06b6080c1028387050628dc5218a4121d9290e1028a43147e225c4408e6f221d290e1c38a418baa178c34a80b30566264251fc205040e441ca069110947b4e142cb4a3b840608148de8e6f24c128e63d7835b0406081410391c1246628dc934940d112e22047379264946f00142f385d50bc6177468a46df8dbe39ec4884a27949e0e1c4f44a1f942e0e1c4f1457993ce00442bc8a1f043a289a2bcc209040e0dd40b383770ef228443d78203149e29642bc89e8943f279c50f8a278412081c1ba816706ee1de43d78203142e28944f1857983b615e44fe94dc943f279c3d78209040e0ddc3bc837502ce08140db81590fda287c4f789ff10260ce41e788d5119e232c4958a270f62528c23d924c944f15b42b885b71405287e0028205040e08241ba81c306ee1fe43bc87af13ce179c2ea85e30bba287450f8a23150634549278455111e29f2511c1db29b9287e104820706ea06dc1bb87ed0f5e15b42bf85790b6e2b3a50ec203040e27f24f9c209040a27ca508c209040a081c1bb83750fee594a507c32f065a1fbc505c1b907b928164c386529403261426c8a2c93fb19f414149f386aa0f7a4f5c021003202324f3c2b113c3080c2ea85e3040e277634a8282937f082410389be93af5674b8c49d3848e46ea0ffc203040a07fc82849878412080c1ab89869397179c10485d50bc608142ee8969138a0d4c6e649c5841208144b485e70baa178c2ee83df1b9926e601082030baa08142ee80192ff6194c4e249b58e3a0ec24d9c829300508ae6f294310455265e25a8ada930f1c5c180497b94060e0453849419322263c1c08982921b4924972824523cd0636ba289412bc104be0f297568023004415482a7025e063464b489d84060814396ce712f6a40ba15dc203040a442c878824320650ae60e482a2845726743d7898e844b0e0cbc5418d896e13444cb412f81a61acc09740238292534200dc2452291004600d89e7136a28ec0c68a4b070e008c00880210406081400c82b314220ed436389c4831b00440118203040e04363488282804700441598023136a28ec00d89e7130e02cc1d78a4b10260e5cbae8a388047006c4f38581075e292a00dc0110566261c9db84cf1485004610482030036004401189e7076626e2011c011073628e400d89b51476291c40e82090406076c1c083af060e0c04085833707a22354439945d0ada004400d8a47099a15dc5218a41104a1e2c3e74011949626d451d822513ce0e1c0ed801b0412080c0c6890d11aa21cc00883070216043451c87af148215e4011410d936a) (q (ReplayFast.packedGroup 6 0xef418a8985146228944d880b7102a1c9c09b81610f0a077cabc431580221a6c1de821d09a226744bf89a50b3a1e1445d41ff804200640468011077a268c5168ad313aa297c57480b70b3a05840ef892506ba07fa148c4cd0b2628a2086c011050a043434f829105690436051948902190a4e008828505690a3603a828c8523028ca73810c851b18dc4df41ff80220814103821d00ea41a2086c209040e028c8c98011077a0814146810d03fe0a44157829314e2280c514899f06be0d740ec821d016e3c7c4c38adf124a273a149c4cd102e166c14882af0d3e07fc086828d0412081c051919300220ef453a89a306be0d7405b898715d224944ea42918d3e0a4454484cd15090a4610482070146464c086897b0d3e0a4c10482070146464c086897b0d3e15320ffc209040e028c8c98011077a08140ff8291062a0ac434882b3149e27bc3be899112d202dc54086c513960d841a989bd151a04b4b0e43618146082410196ad05fe0c0427d94f4852307fc52d829115090c560ff84cd14be2a24148c351052107fe0868209040e028c8c9897b03fe153410482070146464c086897b03fe0a4e1c0854a83ff028c3488209040a07fc4f489e30d8a272cb1c8337068e0f7c50441ff840e028c348810d0412464c1c08a4d142a1b142de89cb2c6d043610380a304060da427081ff021a0a2e2668a5e83ff138410482070146464c0ff828b052629a415782b10af10a4e10482070146464c0088293043a2852149c209040e028c8c9854b0412081c051919300220acc4c780b710350a2e10482070146464c00882030d36043453a41ff89c2205c2cd828d014600441de820904060814103875b246a0d84149869b051607fca4788d5036a04ac08689d483ff008400c869f15120abc4c38a2d030202340ff4293841208143ad9235051a0d8c1b0801109c2205c2cd83bd10ae0ed414988a7062a06d43d7812b056226f218ac8a7114a06d418a87ea876b13840518011016e0ed43488871099a268a438c2af121d215e10482050eb648d41468363002213842cd83bd0406081c40f948f1036233405b89230e420a0c05186910a9a08147928279014615f426692551346031c6f8481ba91e4f54149475b89c2004410e80a3076a1a443ad481783d2079c0ee89ef055e260a3d7c81f102e206c544898715d113861b48a5b09c20044102910d043a28a2270c0a300220814514821d091621d492a8589146d0da610380a30022080c1b484e1150a280c0ed87af133e0acc56d869b050619f451497410c5e18dc56f87b38e7248c23d7c4e1040e028c10182830d22134456d477d94d205744f744e186d2028c00882850406081c270810d05691b16051856d2ea513861b482b3121e13842be854c89c3272ca234369804200644f982af056202340c081ff140228a2148c0a30412080c270428d851a0ac41468291145228b415784d913090a46146820700420064157836915b6261c046829115be060431b908086d30a3410482070146464c15783690af329d426c898e86d3008400c808d0406175410285dd040e0a44834905320f6091450289be8523080c2ea82050bba081c50291ca851b0a34542869f121d0a362bc8209040e028c8c9801106d20e0450189e3103e1ebc41182b30d22250405b84c313ee1a9c45c862f09aa27c4c018a090d8a0d1c46888cd12aa2284148828d0fc608743be875c8f5f15e41b483810a9a280a3bec9cb13d10da62bc8203040a081c91591c50efa280c514815d03b6090412283cd119a22fc34f836915b61f7cba0848d22351df61038203238a08249398205245617542ee869f0eb60904122927524fa194c9e3911b0e8e49fc3bdc03d2b691d6e2668a2c8af3082410380a3232629c42bc8011050a0ad434fc2070146080c08645bd841208149dd86c5066e0f7c53b45798412081c05191930566152e2668a7489c31c74180428990265e2c4b0898284570a244914225850e2102051c22b0146279c11284e1142e28cc512869f0af226140f284752abd138611580a30af2279c0088285056a13844d484cf00362b949db938e89c3279c270938f0a960e0c4c884cf293e2a122a5c98f099e527c53844e180220a1415a801b88a611dc101820705061b1c00d4225814608944f38a1700220a142bc8991056a133c5428fcf271e152a112c2030baa178c10389dd0406081c14180a304560acc112802100321b1c23b808d1139006e101820510ea006c87942258406081c5198a15130a204c11288cf12560a0c33e84731bc908ae05189e700220a14270822b0b7a1dec4f745bd8b7a279c9c7857900220a143ad45bd8efa16f450a89ed0af200144f38011050a179c10185d50bc608142ee82b513d63f3c68a924f23da090c851477d93ce00441428a0d0ef715e43add3b7056916f62bc85bc8ccf0acc2ea85dd0eb516f64f38011050a0ad42de854b13c516f600289eb0f02204c2f382030baa178c10285dd1f9e345492791ed2146090c51289852f1615d446a850f919652ea115c0a30456199c2878ae5070629c2287c66713c20acc2de83830a1d1a7e51983831429199e4f382030baa178c1038a8505061dec15986948457138405189e704562a444f78a69150a15ec4f38a9110221e0450b8011050a080c1028207050619f4623896d119652ec54181690b16) (ReplayFast.packedGroup 6 0x14bfe45cb800a51fa2d0c0052995166e0029754879f0014c094363800a53121b0c0052d910d7e0029686857700144e04293800a405a145c0051e590a260029598850f0014ac0422b800a5072112c0052a3d0886002903e841b00149f94207800a4f420fcc00526f50616002937c805f0014017414f800a17aa0a2c6ed0aa213ca093d109091a48ea04dc0412b69023e36b8faa8033006c13f8019040a023c88b8485221d023e243801b04fe0064102848d24c9006600d839701360acc008821d0032049c047801b06fe00441de8209040a0ebc1d683a114ce29ec50689a92ca22a444b4815d016e0f3456585a111a9049e00d83af13bd0066008821d0036006404783a1136e26f41ef834713b5023e04d834505620d8200cc09b0562026c047801b04fe006432788290d9a1c5cb4f40198036026c1598011075a08741de8209040a006452789ef13221df44de8a8d12d21e7405b80751502167c1af40198022087404d82b300360eb41bf83bd041208141448e2711aa006453189db134a29dc5048969016e05742d08ac68033006c1bf809b05660eb414488d510b223444aa88cd1c4e204c1048205003225a40a289ad024e27ea0a2c813028a22fc00883bd0bce17542f185dd139226ec2cf87250f0208aca6f41459026006c1bf8011024e266405b80750419049e09685310e4a081a00cc01b00320084046827f040608141ac97cd091a0aea04dc011050a006c1d783ad07420e5c15a809b0022088410e812700360bbc19b837f041208141ac896903f2051457689df15962bbc31b81e10a625d6a0a2c181026e0814104896903f2006c1bf8813079e2344466886912aa051439087dd066a0494b9f8073044a1c944e389fb102e07843a4814f0e9645ec0c28936844b22fc00883bd14ee2824384815d044a537a0a2c813028a006c1bf89d515822ba40968531040f1c0c90c414580221a6cad48a7714da05144dd41f980222a245488a69137a2a34540869b102a18dc2cf8664824f0cdc00d837f002207e43a3941507be296c4be8a4f14ce27a45268a5f136e166ca47881f0afe59643c0869b0a56233451189370f3e56a433086810da2172a04dc011050a006c1d082b5043a17542ee809b0ca6199c1ef828b14b5026e008828500360e8415a8397075a0ebc27c8137040a080c8df8011043a0ef41048207052625f44db8a4f14ce27a45268a5f14c6255c485881d03b6057434d8637251e44e493c91e5119a026c143803d2b52210436d81268527006c1bf8011050a082410285dd12d20cb4b4d81250e421fbc438885106c60a4c14686371511214600d837f13b62a341a288508527006c1bf836305262a444f78a89101e226a1b1c9bd068e0d8a44dc01b06fe075c149834b12ee2a02047c08f04fe006a047c5d50bba023c32a8eed1135023e2ea85dd011e226c32b83df056622721efc209040a0d4c1ef489d8022087452984cb1315023e01080190566023a44dc203040a5ba4246889c90eb1a9c4d94871a92627121b1c18100360dfc00883bd0412081c4de89db1376275440e95e10d3618dc466892324f20d8c9474857a3965e34829485183c2521240bc01b06fe2b2cb228a808fd725a41ac47af84f23c541248ef48eb7442c12291388bd307142f443b583ba0ed21a7c5d1069d1c9e0f283d48e1b204c6f246dd848e3d1a362c78b2939087e10f906a8b0b0d4c700451b8c4e146a0f4c1e90b0903be2d180ee80af04d402b469f8e665f822dec81f2dad1676355870c8a270014142801128c1143e2d58c9489c30e14b9943b59022246a1a7c5d92d69049e100812686275a8cba542938692568a148c25127590a361a4960e84bb0eeca72421f849a491a0ffc1d7273106360b196f6821b0344b7e40a39032144a00dc0a3021a1654002825d031a028c08685931452179c2ee85d50bc6208c34893c51a2a07fc00d821e84bb028c0c68823021a1a449e282b105660a340ff825d0f0a15bc2678991130a523c46a801b0a1d0976267899c843f07fc9828489260506361488293076a07fc1028875040607fc0c68293076a563a0c6c011043e04341498203040e0a0c33e80a3076a348418984e101aa0a340ff81770bce082401581f9040a0904122818d12d20d3c279818113864c1c93e914907ce03d412e803d10a106360088a4f14be1a6c0c6434f821a028c10482050e720cd42ca937486270a34008831304ba0a4c06a81ff021a05dc0518203040a1774148821d236a44341a785f50bfe495c9e4925a85230a44516431389c20a4c14681ff021a028c00883bd04120814103922b24e63cf410e8313061a285c51695e1076a1a6c40e88cd1a42248c3c28a2489c30abc149c4e1021a0a4c0ff89b914591386268810d052607fc4dc8984851b1a7c10382090146464c146810d0412081c05191930566164c270458da54615e6246912483ff07fc1da80a3021a0acc2c980c70a9615369958997156d152e064888e89c329d42668a70876b0014051810d0bce17542f185dd26e634541b4c58d03590a46086829101450d8619b8209040a0cfc1a58a4f07be2a321afc531025a54b20ffc69f03fd0c56158835883ff07fc10482070146464c146c98f09a229d20ffc0a3021a0a4c41381ed0dba008400c88c5130e02340c081ff062a262c4db8a13051a298a18ac0110d36))) (q (ReplayFast.packedGroup 6 0x16a41f38f20926b17443294847887e169c2d285bf0d9e1b5c36a8847126a052449b84f301ca50f44c34937908e5a1249ac5a70b4a314a423c985022213dc16d8f5e8dbb0bd436e8f1c8b8326140888f0d09ee3b0a22bc747087e115c3b485c1006e1b74a7f89872b651b76a7f8fe08b8310fc02c8f1d13461436bc98f0088af10fc02c87f310021db44f48149130a044427a8eb505be3c0478689e90be651da0e8c7f3100207447d089ba83a310fc22b81d10b46169c0df80db01c62db45b4852b15fd115e22b8e9489cb168c2d385a9126e370222bc281087e26ec3b4874700b200e422b8f1d13464fda22bc43f29fd0a060e881cd0fe6168c2d381bf038e2004723828108363e1c082842d0eea26dc7bf42818502016477b84571322071c0e881cd037e3e1a22bcf7b130a044430094771f0a13d4b028f9b05ee3d3a140c2811d9d0be601b82431ce50b7e75a8119108e3f8a140c9850222016477b84fb05023dec0a3c41b29fd016616f89ff00b2051c140841b1f36261408881d1039a06fc0e384f72c0a3b3c7a78f871ef6264417bc5fd28d90b7e4ff81471c8e01640e881cd0fe6168c2d381bf038e20043b88f87059e0bdc74c8f7f04960b7c75a42f793fe01640a38e470502106c0e381d1039a06fc7c38f851f363dec28180390bb60b9446d89cb1e9d0b7e30388010fe61dc47cd861f0ca6140c36382e505ee09cc7cb8f4f1eea098c79d428183a207343f985a30b4e06fc0e388010ee2277a0a3c05913fe1fcc40087710502051c80c8996828f0a0440089ff0fe601643b882f9039a06fc0a383331e5e255c12383dd175e0b7c1868f62828f27fc02c82f9028e181c40087f30ee241342d385a907cd0a0614089ff00b20be440087f30ee2168c2d385a90ea6041416782471e6e0f9ea208448850320044ff87f300b21dc417c90190502168c40089ff0fe601643b88c250b5230440e881bf01c6130c5854281829a265a0a3c8010fe61dc475a828104a640140a38bc085f301644ff81cd0fe606fc40087711cc20be4198850d12ad0be671a80591cda1d4c0df81c705ca0b7c71c819d1c96052c0c18ba880b327fc02c82f91c8d016602c8eb5130a04444f984fb13b613d44ff81d1039a06fc0e385a50b521b747c28f7b1f0e3b3c1f3899101da0454a1e885b0b8216fc2fc88f52c7a13947cb85092ade3a647c1805308ae20da3a5c5a50b52254c424884d10c223947b683ef0bf23ba4ab784711db51b764ff82f9837e07343f988010e2e0be41738fd48abf0b9c7ab4059930a044427a89ff0c5e016414093f90dba3f2c7bd89db1ca23f140a589b31eda09244c5855e8dbb01644c2811109ea07440e681bf038e24d44c5843b129a092c47286dd109a1d2c7c349358086391c72e8e61204224d47b64a05a8ae0cd24ffc2eb05e60bc44c281110ff61fcc2d181bf038e16940ce827d13fd280e224904c94032d5cb8e8b7293e7106c4db89f293ff1f342cb49fda96a0aa4a2b49fbab5a140a4fbc2b10cb127ce4d489f11fd127ae7f08e6d13d63fca4f8c41b13663ad44db8e5508723eda4f5c03713d6560a4d9c41b086e26ca4f5d3dd13d5211e42389ea93df091455749ed88722aba4f5c03700a6090c04149e9930a044427d8e6693cf2c1c58185291615279602980db00fd278e78685091fe127864c284fb0221277e0828f8693bb590c7ed49db93b6010c01c8e3893b73b6401a8e5093ab3c345e78ec2939f169c2d489c8939723d41fa49c98c3e10624e3c2b30125271638b8770932f07440e681bf038e265a4e1c6210ca927066ee899d180d26fe2dd8fa48dbf0d7436f49bd8d8e50924ddc5a30b4e04124dcc4251f6d26de2d385a902d9266e2208427133639824d9cac50b4e16a47e58fb708865404728496b808625aa4d6c3f1089126a620e84291ca126962ff979093471b5436b8f0d2c0a3bca4bfc97f18dd267e0758f70933b14ac29a8dce933739f47f4499984ea0a8a4cbcf871cc2051c77149918292052c723498f80825e520d0c121034126164c28473131d2616ab98984931f122c74e498b80a6015471f49878daa1b5c7e296051ead2616244848b1d7508fe11f86cc93071ffc3f886af0d5606cc3b847af9cf21eba4bfcc4918a925f6a548b9d07062e7a4bdc38311b125de1a8899b2d720cc43f68a0a92db1b24af349418c664022498c931126e193c49ec93d182214a4604493d8a56588a49bcdbd0a562fea498cde71b823034327925284c71b5c2fb87a50cc21bf44a188971156098a492c6011d15246e16a82e32959245616a82d72959243e00c890e9223204cbae490f930a006c1d683af07420e5c4f18a33142e28544b088d510e622ea47bc7370ee123c6298966e918b06ec9c248bb83b2160471448b989ce147a457c0b3013922a60368edc914b1934323814e913b05cc3cb83972d21226e112819e90e30344017485989ce55342c4969690a31314b0040018002002c08a481785525822272c0ed09c91e7e865843526751e7640786832a8d1df62c185b7037255323a5c0351edd188e31197d4800b00146ab4701800a1c023a4c0052e1d1cee00289e4836700140d945b5800a16d22b2c0050ac91c0e0028e0a8ddb0014a2d46db800a24c2340c0050e750036002800c8ccf0014a7e4665800a5de22f5c0052fd1179e002974e8bc7) (q (ReplayFast.packedGroup 6 0x33447738dea8fe7134c25e8b311dce336a3acccd319e22ccc25d8ee719b90e46162839112ed1d362028a188e9708ac37dc513054501ae0358067037d1bae0e193d726e61aac25746e9ab2604d427946dd8bfa51ea311c917280e176a308c0ab037d170639c9664872707b40b38393033916ee39b87748b5316a40a68149230116a682b814b208d016602c88a88b4f0164a8d45a580b2188a2d1c0591135157e02c896c8a5301646a3450d80b2367a284c0591be10f2e02c83ca89f7016443541b180b206c2272c0593011130e02c97c889330164374445b80b2601222cc0592fad115e02c973087fb0164c0a43fb80b2400a1fcc05928110fd602c86ea82030164080422580b2089216fc0592a3904ce02c8132855b0164a19428180b250d2106c05927d9074e02c820c839b01649c640f780b203da0e3c059101106fe02c81d2830f0164374957682f3178c3b8416181d205e408b405980b2121c02c85a50b52058475d956f08e23a720b0c48500b104662e386fc81db018ca5a40bb8a1e5f1202cc0591f950296159936480b302942d485a700b2106ca8089b8814b029402c87f30b46169c40085a50b5202eca808fb7020a1dc43b680932d620d4ca3a8f2b02c203b45fe8bd1176a142410e8fc502322f1a0b0c7f3014a20042d385a3017604143b680590ee20d4ca3a8f2b2d62024c2d495011f6e16946e48d3719a2142410e8fc51a1a046627982ad022317642e8865481db0d4c27285a70a56333c69a821d1a160ab47fd40bb817602947f0898700b201cc3f985a30b4e20042d480ed1bce30342988df90ee21db42b5835306ae0cdc317901b1bee336ca3a8d971f6e3cac40e81e107aa0fec46888eb112624a412c85ff0df503b605d80a51fc2261c02c87f30b4616940768ec11f6e07f49f88065139e18444898eb50be21d3c57086fb1c26250c4a2887d107611644df8fbd0d7655cc7ed40ed89323ef4ab98fdb091a3a5205dc0bb096a16a402c87f3014a20043b6901b1f6e1dc43a38fe1130e0d4ca3a8f2b07f623ac49486fb0bfe17dc4ee40bb8b46169c05d84c10986306415995f704525c0205dc5a70b5224f2052ce950e2e3f2c4c2811109f613d47e280590b52029480d8fb70a1202ec1778ed90b46169c0df81c7033a3e7c0c18ba5190614dc63f40bb9f96261408884f51f8a16a402c80a520363edc28485a70b4613ec76c8f7b0296305c25a8c08814b169c2d18fcb020a106c4c2811109f63b640e688011d6a04642dd821b014a3dec19987570296263c5ec8f01061a157a052ceb5130a044427a8fc509f63b6407682f31e0217d481582ef1f3d016602c8e5100b202ec7304059814a061c02c824d02c2053421f8aaf1fc2029402c824d155e17fcad382f900aa3b020b0c0a500b209340b08aaf1f95089e36a8924830f061c0b080a500b209345578fcb030f261408884f5014a01641268037087e27845578fc5030e3b6442488611ed9061e4a9895b1d81016602c89850222061c76184fb00b238f4787843f014a3c744d187530a19061e02c8e3d1e1e10fc4c281110216061c27a9605132e3c720c3c0591c7a0294787814d1e0200d4085843f1e1a275407694770e96216c2df89e307f10296052818683a3220c41d8e42830f01647878187111239bc7e5418780b23c3c7308161006e238cac18fca82c3106c0b0899b1d69058620d89b713523fa2052c0a51ca202ee05d841f13e102ee02c94ff1c79029621f828103a2016411386dd087e115c02c85a7014a306c0a482de814b10fc22b8059130a04443fd85a3038e16942d489db07ea3c747618f0109ea1c7417782dd0292061c1f089e313aa30b477d83791de630446108c2513b250f4029885b10ba20446bb8be706ba17e441b80bb0eee05843d5845b13ca02944b743f587ea05244c84227850210fc0e88457044e14c42e085a30a5227342d28c1f0b5230344e8872500b2261408887fb038e276c1fa8f1d1d863c0427a871d05de0b740c389e313aa309c77d83791de650f4029885b10ba20345f2835d0be620dc05d877702c21d6422d89e5014a25721fac9850222168c2d383fd09ea0b3c12194ff07e9170602c8985022213dc17a900d1e3a14244f54227887e01642d185a7044e305c0a486dd05bf264476142278a6e10fc22b8059130a044436e89db05be3c7427a82dd1e1a2754779822710b50b7e4c281110ff6168c2d381c707fa13d438e82ef05ba0b7c60e837917c60b3c12185c1070626cc5f745c19f3e3e8c769860128ed0ff67f08eeb0a061804a1e9605133d0fd67e285091d810f9e30f84488587112430f865283a30a040e8893705b60bb40858847087e01642d1812107ce17047798f011df603d401c90bf27ee17f446d88e10e9e1d3445588f512520b0c1fa95bf10de0ff42948ba687cf10fc01b83e71d6a16ec3a782512bf50f9e49b85a70b46115c16d843f059e090c1f389b386a226cca7f8f2a93670a94a1143e78b4e073440085a906b20f9c19a498b852a0a0a49bd6850dea10fc02c8985022213dcb028307126e262c4cbc9971de5262e2ff824305f22abc0a48ed8926f261408884f7087e016449b898b132f3b0c780814905ed262e49b8985022213dc2d385a9131605241f38ec49317276c22b843f13162646a7f8ed8931732ac185894d87ae0d6249bc5a72c0a) (ReplayFast.packedGroup 6 0xe0465d4c2f987e30bc6184c9785960dd264acd8b2d323252640c1db190132566ee85731901321e6138bf317ca1e04640c8131a7d00a63c0802891334c248f890a511324bea63fcd9522e2121c99b4c75974e14bc63f4c6f8b2e13dc633c6ed0de5314eb0486e3288531260c2852098430e046b34a55844229522f3c5e714b92986530850494ef0d7453b4c179cd242fc8144a398702297a4c0c981264e28e243bc877038d30562f192308fa3208c3e84c098bc628ec3da81c6815b02b42344bfd8c96053a5fdc475216128960b48a2497c718cc2254bd98c6641425e7c78b038d00a60ae8028978f046c08f802e931b5f2c4c6926b04864872512c1c50bd2059c5124baf975e093412391b4975f4164120906c97572eac5d791f5049a42a25d7c24f04a641625d5d2bb23ba09448474add95ba47748da824923e92b7656e824f0482495a5cec58308cd2da6242848d227d2bc613c8e4904863be2577c71714752bae13c8aeb048e090471d4aed85c20b8c2814aeb84f239141218ef495d34f8c8484ae7abb64e8a571c24d048241c2461c8c315c52b9610d8239050309e41404ae3a97a08821f2c6330c3e59f420b41fb87ca07ea4a0c94112d12b863f687f90d9906ce35281b294f329e45f58347180924ce2f8893293034c9c8ab4849a482092c84845739302212463785731bad11be9e7801d08dd2b7e0f980e295bb48fc12292ba95b7006c0d181a5008e199a56cc74115112b5e8f990a704a24c3a56ac1c1016207e20b7c1c102de1bbc19a4ad38ade15f461b44258af610921b8c37102060b52568c68d0d0e1b2436385e313761ed42af442b8856025a0b7c17102de1e62567c3c303f200bc0df810306692b366d4876e95970c1c18f81be95931a044044aad81825762306c60d155a43d2563c47122d12b16183956305a92b0e665833f1a612b0684b92e104a2478a55fcbbd198a0cec6534abd8936122c241911288e7122c239848322a1065e2828503032e154c2cb49bf855a26fa55dce712071117667485771871109e22796cc884b160461c420f884a083c98d842726711096218842508b913962729811029d2ae602190d8956f10c49ce4ab5a482477c12292c89563092412791b6955b1834afc4aa98906121c89b475b8eb643c2553c01b0e021f3254fcb9917862ecc04e8bba95272a4c220843525912a6e3f7900a952f0ccc16c8334952742442199098952300bc547c0f70202140a546c5d708312a261628334950f0c8c1ac4a8583f20d62499c24b12652a0e8c792291e824762540cbb719be0d2465f4a7faf3a499253ec34b068a317a203c407005d29ee16d833494f30d2c1a28d8e94ef05249af4a758786053c3a083f52d3529ce6ad8bf294e302ac0174a6f99a22ed42958cce94db1d0c09e833305b225a2534d31525ea467417b929894cf03c40824a65820a5b3420a896894c74874129905e94c305142814a5f92fa2eaa52ec8230f99296e22d83f5060d2966377830094af1d04198495b977a256c5dc4a558cf6053a276c4ed0b2d294e3ca87911149293e1fd93c6949b32d43c08cf4949720543ae4a498bfa1804b3b9228948f116c24c850290df21bc0e34a458e6e567a2b8ce190afe15c46434a438ffe1fc43b84a418c3e6042291c8030396148a51fc11d005d1e7e3cf843f086242e251ec8f92b7d28ce3fb8a329477178c3b64a3988e2459a51bc10109e528ce33d87408a6756346148c030a66308a513c7972b9d2896286879883671a8c0d9969e827f007409f45c1905a1702511c82d28d1287e02c84168f8301ac11b419f83d6067a3dcc7b90f8128763a081c694330d4c0d9876e942b0f140e3874313e1284e19982d7066928469de8cbd19ae37bc6684a0d982a00ba505c82107f9282619d8cac847b0a0411e4a0783ee0d6419181be93ff506c5b5487790ee1cfc0a7437d83c62bf2169c2d306fa1e540a749f1878a16949ed47c18f82071a3a0c7410e7a053a4f3c22913cd1ac626689f08d5b0a1400886b10d5a06ccb3349f38cea071a4f8c4cf2b4904fe012813e93d7500c0e344298852428420e909e885310a421a92e893d3006c10389d093c327844f493130ea64c224f4c7510eae4c324f2d5e3022d278e95d8441211d26ee2f1876e884310844dd92e893c34afc95d874f256d08b63a885f10459277e4778a2a93bb27443fb8d8493b702b47e849d98e721dba4eac6291d21274638889cf90421f324e6c7f70fda1dba4e5c2cb005d26fe09f81be93774bf421d90a083a7178c0e949b98f76116a4dbc7a106b124ce0298615126526ce9c987730c12178a4d4c05f2cc111be376846e934702b40df499f8bc6266e06381d2932f02c4017499189a612ec6a149878ed2195c1ac861d2fa126162ff947292ef06cc0bc496d92da14bc2938ba7184e0e1c5f9496d92da25dc1c38c1d133a38324bbcda309a636824b6cc7f09a632024adc5270a562ed24a9c7f510061dc24a2c9451bfe134c6fd4945897a12ec70f4937897a31d22b0c56108dd24962978e0c91d71b0ca6d446f8cea11ba473d16b07a922a6376856886e70dcc138489b8f1605d2437c6ed030d21ae1e088e7038d2186181827b060921262bf857118cd211e0b7881182d600ba404c0ad08d9200630195dc821304d408447fb81b642b23f9cee72f0d1d663ac87f31652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd40a28e248a8f16e40dc8359088a0b5c154827f0c662a6c19a436182be151a014c0650566514c1ac833706c20b741778028851b0704478402980ca0aa44a08a950c660acc00b84450e3e1c2c38e855f0102150444e80291456205c14140298836111415486331282019454a81370566023401880170aba243c039867d0d921a241b18a1d08023f44ab0887b2cda0a341678d5b28963134014455f9d260acc48786c90d120d8c3a09593144a3a421b0c0650566514c00b855d06b2111428285030e9a3a64183831f069e0c841b0875514c2157c51543618566243c34683612db93a6603282b328a6141413f83af1d2b3104515474d8a0a140c159890f075a162c183834f2b5a1d341ff83631abd3a4e54d833503823a460dc95648d1b1d3428b96dd10461a343664e8b8566381470c4e89898e5b4a73ec4ab1dce1aac46e45538a0a154c2814e3989764d8c71c83129cf7141428181970b2e39e627389be9cef229413682d485a705ac1694e738dda159a652cabf195213046524e718e2e1412649cc930c6539be1e180ff2a8534863ff8a3281ff03fc6904e6d8a32111a50bca3113620d2450b4d51867e3542733c6ed038d38be16e860e8edf1a94316467f905619fa23cc8030fea1dba0cfc169033d058e1e180250202058c27f43eba5aa0fac71784792265067e2c5819e9cc31ffca9d4e5f93e6119a3aac5030a0a213c2a7961882c70f0c0fc8755037e058c2cb45538aa613ca72ec9f308d919c63388675041a097a72dc8210edd37e63b98a431bf12f3e4138bce9cb31c3c78949f38ce227ca705d6bf1c1512eebdf96a7181e12ec6114e55ad423b9a728c2bb1dcd392e73b84cf099a2cca724c1eb2ac5391ea8095e50d5e152a11ec3fd0479390607d97369c7f0f0c39c850c9c7b173472d44e5a932139271cc4b52f5d38d674384931f2538be96a91309c531644b9549bb8d2626ea093cdf12b6a049a6f8c0451be1337626484b319b9386670084229c2720843e74a1d878628724cbc18d0cce265a708c34506722f6a5c0d55d13bd28365c094ff25921d3c9664319a9fe0c6234fc69f0e9115a6340856901622832705c91f038d24f6349893c9c13031cb8a4e078d161d04702c0c70a113726b5f894b038d0a864ea82a1038d28265048ac286db0db4476c8ed05a9352e1d789dc861f1ce414342c185822efc6e48cc685830c3c1604c25984a0cfc6a54e018bae173c32a4dfbaaf658b42d042bd857a36ea6fcc4451dcd37dec14808c92f736346f08dd912f6359255cc03f157137c601e804121c937bea3189d08edb1fdc3f6876c9bd73e6477f9608952f097c0768741152d24d62ec8934994b2edc652833b197d37961c18cb49ba32ec41c18bc29af735ec1c18e1e9ad329841064c8d83d606940ce81c50a122892645c5030a0a13cc2c48422926f4e8463489371915320e1c38d5298131304b79493d90423022428c4c11279078e6418c8d03c62ea22add6031ad2580c428855a9b9b0aec2574dc9869233da1dac2c5076928be53c8a2e9b7b0b141bc87f7151136860dc8a128f3b20643ce48558bbe215200bc0172871367628285030b0613ca5ffcbff201121eea7f8d15028a21ec6d0847d220121ee2f98d9d07de11f446d90ef21f623d443d4db5a43a36cea7f93389b434ca4a7f92169b2f17cc6cb4d9da3fa48448e985f32b8a0fba6cbd62507dd345668a8d97240611fc87a4d9788f211f487f4d15a1f247f42489214820f140c1838107122a13ca48dc2c506ed23c60dc819c8ae316ac2b8486b905221aa3cec34911e1003600d800c8c47010c3114161807605823c8c5750f390cf640c833c87371b9c48d41578736055a332c3ad0cc90d3e2ef834e8ddf1e4468a41dd83ba4eba1b8c6ef06e1364e2228ee08a3701b428d468d8d1a1a1c159890f029d0a0610d82808a2319b442741e383c614426b6cd932011115e33484568527006c1494287ad1e0a1a6acd25d08ee443a4c7c615131d303625c84cf2ac230342988de69aaf0d642ae890f009250fc5428a9697132e249644d5586962d8a698d39f04661bc2681c3112676121c8b940058cf22b240024c879b7a34c262dc5030606577ca5695ac94e7577c52bc26d0de12956159890f14a92606aef85029243140c282858b09e523e6a168ace8b5f21ec47c861687a329cc6ab43b594ae0814196428d9afe04dc1da96db228e122c14643b587a216bc49088d7076a4eec25a96f291b3122c241913e87a315f42bd84b518f500a66bf802917e50a366bf83b5190e00a41e8828d119e04b44958e0d188e35b2014cda11a0636cc6ac8d9718b636d4392812d077a00a21dac4b511b235546ce83b518ad11ce23989809b7b120c24492ca9b3f0d246184d7788ce11a42eb8d71803a4f3a6adc4b512792f2e1a38345179530461a38345182129ce5398345069636ca6abccc519e60d245de4b87970e477a6a3c5970aa6140a46fc32d066608243a045a1ad1e1682342c8df0d0934265548d09091644c26a1c4990a410a3690c828d2d8534fe1d789d08e03074c38089529a6b4af424292b29a634b8c24292c69a43040c0df4a39868a25f451c4d15859a0dda144c01b0511342e6198cd7070e32f266dd0910926426a617ccdb185d342655492c695872b0c5fc4a39868a28e45f44a0994122f0a66dd6e5070e) (ReplayFast.packedGroup 6 0x153424f81011cf5153606f80e1004e0d4c2af8397075a1534456c1011a8a26fa2a6ce030abd009e00280310abe0b5c1768027054e09d415f835901be12ac045808901c20acc804974d29261fbc2a68ad5037e0cd434094b70a06176451b454d803226c451885311441009e01383ad0abd009e2af8275282a037c00284ab01160acc01381c1016222b42a68184915b009c0e0835301be038454789be804f001404380df0112022c018855f282a03840df82ed004e0afc45680192f5922b6340802f020214041d78596804f001406f855f01c2009c1a9941505da111c456864d0c8e1d8c4cd455f81c2037c4c7808b0112006c2af802f000a00c405780df0956277a4c7c031050523c6090800c82c7175ca1b89a6806309fc002803106b2402400d80df01c200c42af82b3000a0cdc03984a304be24d43018dcd1916042c2118dc702c5128e002844684df0e1c6b5416389465744b1a881d2c9d00c6002801b088e0acc22b87630c8e19344cd8694800b00c438b8004824f09149324031800a058c3a3806506a64ddc137945311e20b5c032808d0062111420d85c90c1657ac09395b529fe263c8cb493dabe65ea49c148f1888a403c15a801705060c1c132834f05a909be002941501c2037c1a984450eda058c69f826f05da0eb45478e7a915b009473d426f888a1db404583530c1e019400d82830abe00bc13780ab0bc626fc0df84050a32053c379877b85b60d3a2afc0f701fe0c1a0b1c0050e2e001413f801b088a599c0b1868b1279058e0b18337088a001413f808b06a6038406f80650abe0b6c222876d0836022ca0a827706ee019406f80e10abe042c1598747024217b445694ff25224bdc3bd913e8bdb5b6c2668c4e8abf1db400d830701fe00bca6989808a770f54604423b890e2b1a0b1c27700ca514c13f8005088a0d4c9bb8163056a1c5c35683070eda140c15195df03865c4a0b1c01b10521a243478aee826b151c61780f59ab223c43064029944a0672003c1bf151e140c73689be800b058c01494930fda1fbc153863301161114003806501ea006c1418005145503d61ac82ef05da5dc450981351b3a1b3c681860b2bd635d46f895b28053001c0b18029088a106c15a80f5050609a42228359056a0a542af806528a6005c487823b2c821c2c4cb423b860e0b246ce40f580ca514c00b855d06b20c2c17782d70bde03d468185c92a7e2a0a07ac5ab02de22244848d03145635d43aa85070a75001e0b1802906b21114032841b04fe09dc00d823b01be038404582a7293e524ca5386330fde209456796f101be006c070835906160cdc4f5810b05b60bd427b833515aa57742f680f5115a313c6178007240248248e39205239e1d3c1ae8c511ab9001e2439101220a43bc31b8006915b43cc24388ac81eb53fc07a8c4f185e444c01e93a31102221c4558929140e4a8430b9330940f091431b92372b6e499a07ad2ed25224bdca25913f01ea00f47d949eb803620143368ac91e262b2a402c60d29fe35642a388f1185d151e9758477227d08ee13f801b04ee058c0148359088a019415a855d28a6151c34588250d2608ec3a085b104561422351cc5118bd151e14283590836151c35189eb0546269c3f8899510f63c4c9c2813d100a06dc6de49eb9c7a0a141ac81c30392034c9ed8dbd1fa225a416e88058c1a20144828c2e900b53fc97b919b24f63cd497546a383de0674a3281c30fe20a8a2a3ce3d00365e9c3858e4f192613d4239416f9be24e8a0b1c02906b201940b78163075e006c4f580df01c2022c141854700361a8c40249eb875e11141ac8065056a514c141826913d608ee164972282c705bc032823b01be0384045855b06b2006c14181630d4703dc35141638506006c0b186a38d4600ba2adc3ad05da0bbc74a8504847700a441a844502de08ec1ac8065056a514c2ad828304d20a5c52d89eb921e59044cbc14f0802277a2afc9691c5e35b22adc2d704ea25a443d82a30392564c9ed4483a80a16920b7c55b04fe006c222802904760d6420d816f0d161a4c3a08d6d1c0a120c2af82cf1b2a4cda2afd0730916444a241c48329fe121c87f44a3ae9a57440a980be864f1eec3da8a1c82df156c153808b01c2037c13f801b04ee1114014823b06b2019441a8e3d02de1ffc3348acf2c8e1ad401284a315aa265c19a896505b602020b7ce3d0116006c0b789411d56152c33695dd1e262b2418381bf06ea03dc112832708c227aa0b7c31f01fe0c840df802f0a1a05bc0e3455b80ca514c01482b504fe006c13b844504760d6420d855b0d161a4c3a08d6d0abe0a8c43dc6b32dbd157e15a835903920a7419a85090abd156e15a855d04ee09fc43d82a30d6626542ad89d58c1a2416a7f8d5911e3444c1228477265121ee71e8835056a070c0dd81c9053a28549ed819d0fee5b743a6850484770d64032820513aa18cc18e89050c5608ec15382990aba005ca29887b05060bbc1d683af072e183c50388351cce05d243dc20504fe5e9c3a697230e911d3678988350a191a8e0578a2a8d1b3e643ea455f85ba14122a3c31f01fe29c40df40ef84fe2a6c5094029805216e40dc882f056615741ac84450a8e157c54d8ae10d9a03bc11d86a3151253ca2afc5b9037220bca8980650566514c00b890f06b21b0415486890d1e18cc6b68741143a)) (q (ReplayFast.packedGroup 6 0xbcc13e8203287e04d41ac8d5714da0bc410c87ff1466005c2ae8754826b0014024808d00ca024c2ae827d0812111c10c876b0ec6193c15a955d1c1628aa002c00507860d6438b8005026a0bb40d9c003090e025a09ac005026a0a0cb058a2a826b00141e1835903660acc00283c306b21d1c4038003026a180cba1888b1dce10c43fa82b30ffa0a84ab795dd0b121f3a150c761000504d60018135090e10cc75841358006121c13c81351ce906ce40183c5032f024c2b582b4826b0114bcb8eb0804f1c443b68d3e801f497c90082452671001624f81970e3e1c2c16e82ef06b2001404982b30cb20a9cabd8eed004e0a0c09a851112d22274136846d029e1d0472395930c5a0704007413581260bbc141871f0e160a9c06f8eed0c661942013c0050126127c0cb82ef004e38a438e871f05ba0d64159865904ee06cc4b48f131c7a577407c95e5026a183410794fe83671c7415982a71c7a52da013c49f032e1c7416e82ef06b2001404982b3054e038406f957b106a009c14181b312d2041468141b380c62a1ca5b82a1037e175c1b94027893e065c38e871f05ba0bbc1ac800501260acc32c8277004e25a4082874d1e263824aee8ded01f23b9c107869f0945009e33e849f032e1c740028093056620d438f870b05de0bd41ac8659054e038406f8eed066e0c943198a872d4214346e696cd037e323450e8d7f0ef215641078c950ae6009a0cbc49f06b2001404980e101be5ac4abd8eed066e065c085804705b658bc176802f150a23e44b480650f42564c3f787f70ffe15943f981212926024c159865900e6041410784a32d3256f425d85bd02a5065e002849f064e0c1c13f8359032e25a40d94197800a024c24f8327060e0ebc1d6835912be0a9c07080df2d6255ec54394b7037e17640ba81972a523672193c005093e0d6416b8321063e0c7404980df01c206fc4af82a7064e1d9e1418511ac1228aa193c95f01265ac4abd85111c5205d4a9483268a23144470285048a230acc32c85110c1a1a7c98085471b561ef4a7f4761a9fe183234fc6590d3e5d1c26384c91af51a7e306890519ae32f41c18cb0893f1c5c24f44838906105a0d9d6b12af606ca2adca2704ea3bfa24fc49f000a024c07080df2d6255ec776855b008e0bb4112802f050601944ef8e7d0719156e24f80052d62156c002957b2d62024c07082a7093e0d4c34f941501be140c73885971a8e39e234fc3ad02420a0c0ce836d060d156e1d7855b060d127e24f87610ece143400280930566396224fc00501260accabd849f00ca36a404880470d3e144471e8e192a46599c2a5469f8d265d0c3c1455f870e3202251d73d2ed9127e1a9827f000a024c15996b12af63bb424f97110ec60834251953b008e0c1ca318e188947024c15981111c025ac4745842309fa1e2c279449f800a024c15395ab04fe09dcabd8eed0eda599c77389470d3e128c39b849f2a76021c02381c1060e5c4caef44a3841e001404982a72b5609fc13b80e101be5ac4abd89bf064e0b6c09083771fa22012193c307069e154a013d6392b7900161938027000a128c13b84470c8a192c36586c308b6510c51544a3804e001419382ef10da0a0a193c0270946157c1778327000a26824f5cc2f189e18dc62849a184ee037c00d8447126a1814328cdcd13bd166e98586bb26110c9e01382ef050600142af8359004e0bbc00d8609088e097cb4683270699157e01380051341128e0138005056a55744d084a30a9b09dc4ef44a3856a0b7417783590506182422389bd28ae5a3415c959283671d545154027800a06cc013900906b10e361c68650853b1344b8d40278366009c00b855d121e00141a98737093e0e8ca9d8087056a011c0dc81c91cda564432686470ed60a7425183af075a39ea251c2830a9a0c1a14ec45704fe5aba0d9c29d09461b2c36381b3004e00142af80ed0b364e140dc81bb27fa27ac17689b093d70d643d080171b39265e16b82828b37009c487829d09461b1c2cd864b03660d6400b89eb132e14124f5d45305da54344d8c9df0505166e2cd83af14b9265e36186c714c20fe4190830704ea0eb46208a3292bf0e5cb2f44b592be133c25a8b5892bf302c5af486f981a279a328c651268212348ab455f85520a760d98027000a128c12f829d056a55742ae83b188d628aa14ec1b3094624d412f8027056a0d6400b82771916005c2ae890f008e515416d81f90a265e820d9c02703660ec46e3829c8763243c327856b201e1ccc39a8362853b06cc41580270aba001415a955d088e193432387631c16263c51541b3853a193c4148027121e06cc48986cd0ad61ccc1b1429d8abe009c00b855d121e0ad414e8821075e0c1ca2983b103ee08944c987cf12be29421d8c3af121e00c41d887cf04ee1a4ca008206853b009c15a855f002e243c00284470c9a191c3b58763131e0a7402382ed0a26265c09084fd03ee0a0c14b886e932f191c326890f006231bc141826911490a761a9830714c20eb410681f7053a39ea2afc027000a157a4c7c50d0845157e00b890f05ae0b6c1a9834f088e39dc083455b86a60b5c6f7454d9cee0a5c1fa4031808e06640ca85a6804f153401380df056600140189493294e1fc4257844704be2e72018c0310abe0ebc2ad454d86a650542af82ed01c2037c00283af075a) (q (ReplayFast.packedGroup 6 0x255a518c16d0ab64b744248daa940f414450386db1429281e96d9095258a47844e2c43b155d1b6e36d92c90886424236dc437087242622adc16d08a1142e159890f040e35ba24fcdd1176505b60b68c45029a193c034882f05520ac4319887f140d05b60a68069105e4e140dc84df029a193c62280690562349c3cf887f105e4e140de81bb036e16c436186430c921d1c159890f12ee371c4e285830bbe282420b816d003a007c44784f30ab6252c0e6860b0f4a5c4c16a850b2bd609ec24f450b9d3e56ccada86d50a1517e666a8bb50a62333a2d4ca41029e1b6c6a1414d80d220bc2d88583270a06ec36182a9029a18cc2578d7714550536034882f0b62160c6e393850372519415882b30bf20cb416285a905ca0b846228a71185e251c5188a87029a01dc9778aaf23e12a1e8558685890a427a2d4c5f900d220bc9c281b9065a16c42c182b10f421c6c02b84f30666371ca3282b30d0a16a46814a3194ea251a2d4c2c50c3a1c6c51885a8950b2a141a28d54950b2bf41a38b0a950730445f645a993f62bb43028657083629c42d488ad14eb2e640598a9e94e32ebc193834b12f91a162fc8069105e4e140dc832d0b62160c3d0871b00ae13cc3428a3185ce140a342c069105e4e140dc85f90b62160c3d0871b00ae13cc34248ad966a2bd42988b2c8d0b01a4417938503720cb41628dc728ca0ac45768a31185e34d22fcc2b114e109b613697128a370c04783830884bb17e434283ee80db02dc12e40699a060acc48782a90562146c53a86490c861b2c4bb86c3188a281c43f8633138a05b4456841700da01a454184df111e09cc13d871713d2117c1c6877118b64dc42cb4a83abaa0934120843120dd271639b89c4940f281c6934a7594ea4b741e884c7145d29d608280f114e3255c6224a6f98ea31a2536c2e505c20a0a531c27518a5298624690ca8b3b5af45f88b308ab7510c40b8f992c160fd42ad451b8c8a193c32586c30d960ac415482b3121e11243198c4507a2255c0788a750a3629841678d028a37177c1e184490c9e1b0c365821711a627cc33a859d1392146c00e832d08d20b9c172855894c3078c26789e694bf5b6c4be8537064d25f64be8a5f17f20e045f4432798a20c9a504cac31c2228224efcb29199a13146694415882a277a52ed41f0fb529563fb873314a92946aae84be946f28dc8194a3f848241ba51bd13904a243c2424d5450ec2212466d8493049649224f8d44113e2269a519c4af01a252d2518d7cd090a2ba2512c3fb029d078e0f1977a94431d0419949df8e36104479886270665274ebb789df13a641c24adc6b312b5285659484cf19a1281e39c89c493d727ac8648433216927ae22084352671277e12482472191274e129824724d520464088bb493a30cfc1a58d3a9343036c594469f94c6093c34f495b81a60a8a4a3caf5166a0d24593481199460d0c66a459d8566243ca8698330b3a204402b802e8ec31d84482d03104a6091c88a45178a06141428b96dc91f319dc1fc45a9829a052c2d48aaf2095234e3638a2a915b29bc4ad85350a5e338244ad42f036e5652436cbd106823012408c1c70b4a1d12402c01d003e595402c47f38e820cba3efd69b284519be337882d07ba38fc05c84fa807300e403f47bd8c0a194a3b0d1392066092c885475583860a8a37fc63308911be61a08bd48b7f1bfc2df86f88d47048c51f469f849a4322328c7df1791078e57181e28b87492c8f445bd8576152a035c06b296915ce9bb94cd010d147e9cb93770a3a147c31494cc8acb03c411b8633047204ecc08453b8c3e19520f1c9d320bd073e41885c2839720b42e141c583e220b41ee4197ac36512a09ac2bb0951001e00282f304f609f41058337000e0f1440183c3037a1fd40e788070ffa072c178835913a20b6410c888b2b5e4e140cb82b32e86021c2578e3900061d1c0de81c5033a106c09a8fb11da254947a84135878a200c0cb82b32b5e1fd40de93851afe18bc1e080732db6313c61785bd04b22254469853a800f001413982f30092080c09a82b301be0a9c003835905e208640f1865904be24d42228a971b9a15920f1c00706b204d4153800505b2250417880e105e6012410181e32af65ac4c11962d150a0ab43d0855283c7001c1ac8135000a0b6417880e1056609cc024827b04fa080c04482a1001a078ca44849f0b9215a66178c4f13d618dc19341e3800a09ec09a800705e20d6416c82f3066e01240708089001a080c13982a1054e2504159827d088e0fc428184db093e01cc6818d751832078c2b484cd1e1115a61c084cd1af9159656a84670ab3140c2a7850489475d5c1ea96351c39001e09a80e10566001417980072d62608c0328061055a021c25182f10222154a251c005000e608c09a80e1055a5644179827d094605a417880271a8e0e32251c005009204d4003982300ca0bccb3387f301c20ab413e80ad1455001e1a98006893f2da4204937e800f04d404480e101be0014179804904f609f410182f1093e111401384a30d02001a24fc005009209ec09a80e101120bc4006821905b2564406f82b304e60bcc10184470ec6191c4cd849f09461a0437685690ce23104452856709e222b2251c00d2b22165c282449f94a60dda204c48725e90c9e3518d5d070a36ea150d6f110220dd209ac00504e6) (ReplayFast.packedGroup 6 0x1d3472797150cd60c943a1813508b204149b6898d2ec9109e07e8e3d284a13a4002827f003609dc13e8337084e0a9c62897470a5215b42cb94ad2a5204144f58db512f658e4bc28a108a53141416d8941020a31fa213ce3d284a0cdc15a84270a520484bd38aca8a5315b42cb9529020a27ac6054427ae56141427e8c7f03ee0b6c213810514ca5f7ca9487d50a52166243bcabd05750a7614e8b79096e5692438cb9109a2387a38ccac3066906360c68ac48d6b1ad40e340cd819a21c207ecdc701f91266adc85be83630d5c15a40fd893209fc00d868b0d2606c42f1870f000a38dc07e973f0e3204444758655148208342848d890f1656ec27e471980361a2c3498c1481fb001471b849904fe006c34586930362178c38792310a760444475820d0a1236243c584fd01fa13cc04381c91b9a12fa24cc27f00361a2c34981b10bc620843878005122638dc4cd849889c74934121909e893309fc13e8277000a1a4c34581b10e1e2084489801b1326069c2ca8749089238dc0e985e306ae0d4c24c877b09c607dc15a8c5b100a21ea0d8c71d036113a60028c5289c71dec27486f289331a2c349801b07821bbc8c995950e920b6c0e085a509ca041a0d8cdc7000a314c53d82af036212fa15dca71157506c653d8351054a0f6c15783d9000a314c32c8e370d161a4c13f801b04fa12642ca87b70e3206c47408abb131a0414256887709d20aea0d8c7b70b2a16240028e370d161a4c13f801b04ee09f40d887490dde1dec183811d09ee272c56886f289330fa4b9584e309fa14145f48719179e18b407e8499081613ca53dc00518a609fc00d8ca114f60d64608850505b6299463f4a7bae7e0a9c345869304fe006c1ac80c70e82304477385050c6629ea650c00518a609fc00d8277056a12fc4ad955d26ee08cc191941f2c7e1d22271c7f109c52b4e74f85ff274656e44d2445d95a6117264ad0f3155e44fa1f4c7ef07d106c631385a503623282290cad10a41324e5a984cf1ac514ee301853a95c710fc218843d216d06664ad8ae2832b06640ca81be8d6b0a0435a4c8d99160d748e5907c9917421c91b8243239d32068378245216d31be26484cb1665316e34985092d4a494255dcb2909a2334a07ac0f5090e11c455d4c5388a250ac2244c51ae7e4f4c46081eb0cca06fa626c01d0b3130860018aaf1df1151e3068aaf0a8d30461e186931c0d06160588184981b090c83e4c0bae8e58e47594c098e9e5e5a602d32908ee45625f8c3fb28492a5e54b92ee97d3006c34982070f9d2f460fc8334979350941f3865886ef0ddc1ba87ed2e0d2e7637d82b491ff23fc28a4aefa3e62abc9784aedaae233e2571d78913bd28166108d9094031d04502491592fa30bc03d8075140111fe23f849125d51d2e67a8de519890dc6b13837085970b2c3a54561a41242ec121926686e308e43e083710501001600293e7000d0016564800508360b7ea408006800b09f416f82af00090b7e13e8ae104fe006c00380930aba0efc1ec83db122a514c16f806500be111c30189bd126a0fec6e6856108e61edc1a64915800e0a94ad583d9002e024c13e8ae1122a182438e95dd069a2754725491584fe006c13b827d060e140c282834f2bbe041c56289150b2e1d24a1081c128992b861ab800488af115c2114ad59a0232ec10e8d2495a31fdc3ff880310ed20263368808959f55749bb895a9597256c25f4ac986a2001a54bd4ff21fa124490d4a838b4a053a2a2c77f0a89287e81782532201281e1a38ba892371e5448d489b9822366c1a58a828e3308e4140878d043609e411c82370f820a0400e801f1135184612682532445156e242847525d503be10387cc814f029c30840698e3203bc34786890d22156c034882f0566243c36082b104fe255c5038741065e0ccc50e82c903721e642c185b69397105c50f801d02e9104e1588a2e88231044209863f8bae3b222b1d13d090e4b322adc9cb1526272c077827d0c7d14962ad85250ac52a1616487f2928f2a144a3414d95a21c3c23c4135911e04d4068841680d305340348a970ee5295639a8a54958f43541249078952f1c5c0a6413b82762a5a034c6c700d12b0e0e48ad5042e5f6a52cca590a352a5e06897028ba72c9c5878387166d156e96485d32121053654b8a950ab60ac40a68a2f01de1b1c4f5414d829a2a4c31f414d8d8e053254fc4cb098e2cc254bc27d01dd2a564e584508c7f414435b8b89170e17d431f8e9f04212a1e0e48ad48c7f220c41d863f0c2a299e9208487221528c605481be940f1f6c4ab49d38fee18b2277c4ef1f4d272e36380ee8ab7156c38cc0ef0566243c36386891365156e07786c708a2041438d82b112ae03bc3638451056609f4503416da9a6272c1bb40ef988a05b407782a90e3218cc158855b041e28ba482d2c9212209448ef471990522acca0783fd15c91b6e15486328a331c1c38c814e8a2f140c28c851681df03bc0b6852d90522acc36640ef8db605b422882b1145e27ac15482b10db6255c159816d1462114441794650a5a28bc482882f270a06e407749058fb65b4461788498b1e5d4a296c9d3120a255c5178a8501e202cc53e8ba50a5a2ea236dca31105e05b4228884925ba0acc36d8b2909724f346664a3182da0aa41588a310ab6299c5178a719b5627aa533c9d314ce)))) (q (q (ReplayFast.packedGroup 6 0x58c43b82d486331c7420d891b272e13d423f83eb1a2a093c18c447f985e2bbc23f8c94810703cc0ab86090e3a020a079c90f09f2193432387171486254c0e9827d06120474bb386c706021a5433780f283a71a2c0e940f389f21b1c15a890f0c9a191c38b8a430e0209f413b87d50e2e0c240918a43023a1beca2a844901e65f6406247018cda1c04aee460dae2e344a11dc3c90c1a093c11d8c048c231844866824f20c11dd62f187750c8e25da4d9c6c7136521c62008dcc9097112c319806881075774438400b9096002c041487f950e137a3cac68b0f7e26ea25fc3df13d504d6b51813486db006c25f42d18afa0b421b4c0ab06d90c3e0b4836885a70d4c187402b80560b4a14fc067053d1cfe39f887e89df162c27745bb905616ea136c79504d90e561ca8d28942315b41c64a0d921e0acc5514a05921e0acc516496d883625b2250c3b90941261e302898688df081423749eb8e7228622dac6090b69272e698871a933720845534741a7d6519a15cc2c90e820ccc11582b8859b100c2f94185838207240c242cb859a0b2a4bfccf3194e0d0c5de468d8d1a256a4bdc4cf2e1920264048a310b31055e0028156922b176439e969a82af34ac090815691d71fbc5684157800a09f40ab834d113122565ec844c82af055ca1781b904ee2254349827d06120a9447587f714b20ccca2b945517c523ae0ab882704fa0efc5f8889986120b0e0918df708a1055e13e8156846b565416a417b975a326c1a48c9882af00140ab830882db0b0c2284157856a106c44c815702f6001418082c502da4e9c52f8227a3ba53fc959416d82ae001418082c901f6243c091816c82f7251c44c83d109b20b020b6c6930e9208ac11982770df5055e15a89571132001420d815710aa0d3428d8fe50b2e4e9c5068e1b02f5055e0918005060203ec487946304ee089c377815702da1d2411a86fa844f1e6c180851b2bbe24d41138a0d0cb5089e8f092df258a089c96c48999132001469548999b8e0d3448788990aba005c0239829005d22666e3834d08a10b462c082d090ff101428e46318c6225e243dd72f2e522d541c08b2090ef070ca74480ba7b65104151474d90161d346304871856a1f5406247fb95920d620b2c165016112ae3fd914c882f223c25586af082d116622c8a6f18ca14ac5d040d18faa18cc068480b8aee16046d7474d8aea31621e6cea907990a7e14f82368b6716cc07a46e98032286a358c4c90966132c5bd46ad90e213342678b948be7033425745cb904a522a270c4fd09c213ca2d9c97d0a720c9a2d6d19b0292427a2b4c3a703590b462bb8e1481730b4405c452994a60de2261c7b50f76130a270d6ff0a0912fe2e580a8896307b4006446d80ea2a62213ccfb19e615fc61e43cda6ce13442668b6c86ef30f40598b34862720ac51d42a18376564214ec5d92b5a1ba20ccce050f7e2b4209ac313099a5daa07ec8551c7a182472797150961034625584a901a25e6a062c6b1053902e66b98bd08153070c0dd819c804702a47e84005800a03f409a80b9031a008a05ccbc91056115ca498ec68047008c09a80fd000a09dc13f93e708a2527c07a80b905ba0ddc07c8a9c817304d4a4f800508a2008c07e93e701ea09dc13f80c52b221db405c40f592fe28140cc8c82818b03f4011813527ce0014228949f1c7a09dc13e827f1a160f342c1835905420ad46968adf2ade03149e780f48543006c153842712365bc44af82c508da048c150823101e9109e2b489152082121c85b43cda93e11449f394a70b66141415a81b705b6259c2b489152082122c866419986b60e144bf41079b1a37841c38c6a81e74ddc07984f72f4d008e07e800504fa09fc270845704fe09f400280fd020e182416e82f5057657741e684f500464c02083c13501fa001413f827704fa0aec22893e709c2215425f874710565054bfa97d90eda599c1a982b50b06041c0cc82db047a313421344bf897e5a548f544e195e23082011c02323d641648c191ef0be60524a3b43cd952e563c011d4ff079a427c9488023233512fea7f83cd25ee4bbc3a78cd4879b53fc128909e857747d4a7f92f2826b0aec1ab81348577001415d841b079a14ec43f43cd857600140c642bb800a38dc07e8457026a03f4002827f04ee0f3425f82bb1182006c38b8c510eda0dec2f642bb88a20aea25fc3cd04fe09dc00280fd026a006c22884bf054e23043198353116e1c5c6288ee70eda5a641bd8c4f12fe56f4260826e897f00142288135056a0d4c9bb82a714a10f3633e827f04fa09dc00280fd026a006c22884bf056a5cfc46083530e2e31443b6837b0a5235fc38b96670eda03542288337043618cc11c8281010e3b9c44c85d91016041c49b84bb2b7a042c1e688cd11421ab44ce85ad0a5613846b046ad9a1a3e2c6e04529af125d92274cde11bba13046e244bf800a114409a827f04ee09f415386ad06a60ad40cc9377053212bc25f445998ea14d42938ba4884f563c74f958f29fe4bdcada929085772b2c15a418d95c627aa09ac4e901fa001413f801b04ee09f471e8855284a04d41ec82af054a0d4411c818d1c9e03d46f9418d831a21dc15d85972f121cb4a568ea9090e324c07a8c8d05b631020c6c121031904d61ac80fd106a38f4a12885509d2001413f801b04fa0f0c21386091e26) (q (ReplayFast.packedGroup 6 0x20844e4413f866e02b413f827d0612011c18080fb12a60acc301899301c2564400d82a701da09dc06f887f08e606144df96a90336065404486470d02074c2cb4133856602fc1a295d0815b038406f838d14560f2c05680ed0e2e181419b82b30cb224d412f818113a6194c6e688dd08d613d439f88ef037e04fc3f982e705c60a0a056c60514560e3419b82b3050a0f14155955d1702004427a80ad0a3a06fc403825f12ae5a34a2b81330fe5201e49c828500220f14302875f0eca07346e4829b045604fc373832e87970a9c515833701c2037c15980ed079624d440389d5055e255a4eac0f11cde156476548078796274c1c68a2b0566097c46e818101da0cdc07080df01ee201c11293e7292602bc4ab87ef14da0cba403c2b3079628ac1c68659066e037c4ea84af100e118406381210b2d27561e58d030c161d4c15980ba93a70efc1e18956879728ac1c6833701c2037cac8895314863b9c05682ad07952726521976712a623dc1fe89be879702b419b8a432ece254c1598e8f017e0d14ae897fb105a5ee462088f707fa0f2a2f5c5eb139d26ee1eb80069327290cb46451f8e2e254a28ec51f29c614724c8c00308e23e024bbcdf11571201e06f84af011603840448807056637e40c08a9092830abc003493399ea32d461c86198c3225822a2c3ad15b512ee6ea8f7d1d350cee15984bb2b7a0cec2a289911a65151615984bb06765d442a28d3692370acc54e85090f9258323bec8130f611aae5bf97f30d5e0d7c355873b8c9a1cea2dbc58309ce1df42db87f72cb912a625484af0392202247ccb6716a62d5c4ff8b72864b0c9411c48ad96ae0e1c5b94495998e58e4678429d9a22087469e41a38a06162414e8494823f18e4711411b83d6068c08d811f032903be00d882501dd22666c68c6b1ba602746f0487798da31942988ba0900b00d449942898ab23e62047c84b011d066e32c8e01100a180cb888e190bc614220cac19b05120652425c7f10ff21f3224dc1e5093511b6861846c817702ecb274023988a008c1e4483f861a327a3cac24f049a42da2f4c7c30f290dce3c689ce815702ac2f4867706e520162ee85d50ca91fee52493e08f570814037802e8c23184456047418036081c70944ed98d6133463440f981f213b2393c727211610cc8434727888210d4950466f856619ba2abc24124c502b62ab80ac89c3165c27047199326273a380c01d15191bfea0f82a312b65b2a377c5fd107d1b7e9449179235e4d74958803b2c2d19be9f281348cc31da46b441e983d249122dac6610dbd15ae63585811bc1151625e8d408a173a24bb244ed8dde053a275c01b0dc656541368e3d029d07a6911824124d9079e0f481e6880b07a420281df16bd129e678868319e9129607686fe892b201420c44098d9627ca0c3cb4d030e2d0a202c1e903ce2fca1f8cb6908110c562429042830f087459a40b989361cb424a96e8811f1f344e980ee8057023c09182ed00560204487828305620aa416180070c9e1914325844906b21b6c0c394432c121cf405c4187810228aa047c2b10056020420d890f000e1144224864f0c8a192c36586c306b2142c1e18a47029e1b2c36182b106b20f0c523830b0db6001c154890f030e09d416b894109d615641d6850309e6039404793611a0657ac30588ad29fe3ecc53a91970292421a047d5eb0c1653fc2ff8c8b011e05ba0c3c3c3060e0a0c19088f88057086418a86450a16193c31782f10a06136c28282eb05b2082c040833709da156415882a904e61b2c36187fb06b211241e1894107e2291c2798025003e00ac63e84a5030e0754202949f0c16129c2428b69091a151481b44a7881215148218487094d1026204914a8a8b03cc617440588a615b468182cf13ce133c784840510261c9c46888d51126232c12c80750a8a307a276c3150c9e020448782b109da1fec2a3c6db08910c560408451201e2b2418a44ed8562001c13982d9043213ac1ac8a550ad513ae6908718894f42e4843909f091f098c83e447fa1ae123c868446d97f642e21bec02509d631220f3c1e706f910962868a82880b3884706846d184d0fae7138b9e810309fc0404185830a021a168c80d0f55058e2128163187d07961688c89191e15d464240dd83ca524406e439b97fe0b3a18cc35900d1058e2be8cf482af165c2768c6681fb272422440f392fa01d443d4081810203cc158800481e7020400286c70107001c228408181060ac407981570e3a3c4c335834d0c125c54aee8e3d0e164ffc152827d04ee243c0b1831905fe05b400b80fd09fe020416a839b29d213cc0e081c329360312040ce3d01e2020475540fd89ea165c1cd84a72a523aaa040ce3d27fe03c404085b5036e07040e183dd01fa1fbc319833286331c741a682c282c70efc09080a9051a0e4cbf581ed05fe03fc3f782d506661d049e74083921e020c363868905521a3c36480f3109615740b185b90b6206e422385830c66166418c416381060aa4363884b002e157448781630e160d8c34486910d1e03cc13e827708360fac16184470c661004202846b010252b401689d514be151a1f5c1212e560a342c58599088e18cc18cca2112ae0f220b1c0830d8e09f444c4083810638a413b827d01e6055c38e834d0c121a54aee8e3d0e160ad40b687d50586005c75582ff0632) (ReplayFast.packedGroup 6 0x1c94096958b155a136c3bc87810f0a1ad46658cc3061e2094340809518620f442b6891881ef022c04480df01c2109405780ef05660b044ab83370692078408081590d02199c6768c3d0f0a0e0448588cd117e0d9c15b939f19ca04b407b410183c20d2406f80e1084a274c0df812501ef0acc21282c1103a022c04480df01c2015c057821b01de255c19b82a7074a05eca5b85cd10e2337c7c588a7114251c4466815d07a630f41c1830f19f502be05780f7197232bc1a48bb081ef03bc4ab89d3108e06fcb7881f8815f03bc4ab89d302ca0b14057802f01ee04040b58108815f5bc44ab4057884a03bc4ab83370112022c02b802f2de20b44057816582ca0d141a58d5c82cb2f9c1a38bdc815f0b440458337084a255c02b808901de00bc057871b05660b041dc8165102a18dc1a583471bea04dc5f787810e4a06a4491893b0d061af20d4c34706961a6434d889b178a1f54230868c82cb0b440578425057a0a9c212895701160cdc02b808901de00bcb7880af01c205941bf88f1064d05961598425058206a4683869b0116022407081650dc215b42c0854518bd059619b89570e3636942cf878105660b04407805701de00bc07080df12c622fcad48721065e0adc1b294132772096c62f81651b5906a63c082b3084a0b0440782d1066e255c38d834517960e0c60d869b0b3e0e744b1896f117e56a446b872107a60cbc0d494d4873b0cdc21289570e360b441a28c1b0b3e0acc160869b0706203c1ce8249093e0f44a4f8ba909571604370449f87061e04a47881b119a06bc45f95a906ce1c84a64439d85661094160869b07061e0440780e1011212ac24f839c89570acc21282c107061b8224fc56d0f461514384974085a310944ab808b066e015c04480ef005e5bc405782d119f632e41538cc905660b044078bc103c20e0c1e988cd117e1e0419b89570e3633942cf80e101be05ec34d95a90e420cbc15b83650c324ee412d8c3d19da05960b285450b0e118428783d085a3022c19b842512ae015c04480ef005e02bc38d82b30582038440a849f1982332c2cf8725054e5bc40bd8caf0d361e04ad4893b12c61a0c25586bd185e1d442a2856d05a112ae3c088152b5224ec4b186bd0ea21eb224fc2b3084a0b0440a808b066e255c02b808901de00bc057871b06922ee42cf872503472f0c15982c112ae038415396f102f6127c5d8869b2b5223344b1890b173215142b686e081df006450b40af815e0ebc00d40af884a255c19b80af0bbe174454240af884a255c15982c1015e30442e584aa815f109406382b3015e0ebc06f82c101c200b4077871d0a3903be1d7828304320cdc1878957065e0b9c17287d3034603bc255c4cd07a1068e19b89570db21c6c4e98871034618b2057c08b066e10944ab8057011200bc06380af0a961532212c337005a13e21d2c2c9122904ce0998e8e86ab0a9c319802d088d0c963e195dc863311044d042818fee1fbc1408324862720b41aa83a4857714e4864423f8e2214344ee41bd837a1b1c159890f0d121a3c38b8312837b20bc9c281bd03724f9c159890f047e1a3c34886890a4223ac27282bb2c7e0d8c212862b01261e645448318857713c42a88424847f160c6e3882f270a06dca3293e70ada1b1c159823f04fe09dc13e809306ea1afc43b85f905762eac1ac831d2f110aee5178093115a02cc1628359146d08fe363882f1b8e4e140de81bb03aa51949f386bf0b661a2434782b3121e19f42fc80930d8209fc13e8bab2f120d64a0f8a1d095e1de43cc88f908b612ac15d874f1bc608fc6c746bf8d8e0acc049818c8d0f558425a83470b3917ae5438d210665178e15980048b27164c9524599805a1114bc14593890e44ba29dc6c70a7510be13f830083a317d41288fe3085e0742297c35300b90ece0a4843912d50c3e2ca8293936a178c14986910766164cabd809303d60c3c2cc8135135214ba2f1c5930d220a4c1e681eb076616549b780e28a5f165456d429381020ecc2ca8292880f54ec1bec37d080d14763f78a8a8a1b006c2f5450984e62e72239c2b3209a1036049806887ff208c36643cf879e1db20f4d2452dc207a20c2c8230c0a1ed434386bf137228920c0c181030900ae159802a87971b5c07589e487370784298872506923d62155c12d0a5e5f020cac35501e106161ff8b7f118a12ba0c0c3ff0fe21ffcb1841719bb258e46c640fd81fa1142016c02d088a0b7c01684452036364c2068091008e0acc32c97430c0a3804abd8a43109e152a056c983095d00b6056802d1282311209fccff24c902b601682b30c0602b41a689bd2d1a001430e8d092fc61422056c2b3005a02b44108603000a09fc3458d090036178c54e8770815b0384ac88603056609dc01680df02fe108c42a8e192bba5c54335808b01120014153818501da21fc0568991039902b64a98a8f005e26fc0b2817109c100b615980ad0c06060409f95dd005904fe056827d03020654155875f027d0aae410888b066e0acc3b8850d153a31fa0cac603066e0acc49a825f069a26f4b46861d123631fa0c0c0ad0c060acc06f82af04fe006c0c08659126a097c1a689571b9a5224099839a830302b413e82b3027e1d7c3b28711131e000c243842a827f0acc19b80ad0c06264c773827f04fa038406f8301061203ec09f89db2bba))) (q (ReplayFast.packedGroup 6 0x23d404f90371de20464859409f892611ec81c8f99013e15049ca903a82630004046827d06ca0bac17990d7215642e4101908302625f7448b87a710b6433c47a846d1f32027c2a093952189080e179827d011a435c1b2800105d642ac2a990428263060c8214119813e11b2072c7a50bee0004046827d0cfa0d92021c03b03060f2a01cc3650002411410186988003023416c800100721214843400185b2000421a843f253d0006000803905b215e2000c365006a0b641798593007217dc0008607011a0bac1f788e1120e010c07281190c3e4a540a4853d0e8e15c208cc0350bee0fbc46d883925264ec4ae692350b8a5d843a38a0281cb0d9416c82f30b2600d401c85f707de236c02188390f4a16cc2e280e52b9a124c89340e586ca0b64179859300721e948248747006a17dc1f788e112520004303861f0ca61adc08c404385b20bcc2c98365006a00e42fb83ef11ca2194175804302920ecc4ba947701ca04c424391228263141c16c82f30b260d9401c827d05e21e940c185b30d9e44a427985591455010e16c8365008604c40c1912a82630b641759294813f153c7cc404386ca00d401c80010c5e0b641798593066e010c16c803905d6124c89140438bee25ac1f788e510ca4e6c3d290490b661c94ac585c711f62544525825c807309f416c92ad04fa0b6495182d905e6164c2fe8365011a09f416c908d05d61a041d9400185b209f400092a300020234021818d0071010e16c929e80730b6400082eb25220b640468001210e0b6417985930f4a0bac1b2808d000209f42c992a108a21aec3a7868d109614741ff87831bbd000616c82f30b26023413e8365090a1c9c36e88e1120e24a4472884d10ca010c958908d255a1d3c0a481310a7e00042e2803909b2365a028c051013e20da35ac8c72a111a6613990848d1b110c0a48c06822f023413e836505d60b6497a90b9254600d4075811710b622aca84835d04e64a1208cc11904b91a0694c8183225919f6bee83cb006a42e4131827320f919565768cd68c7b31ec1c18c4a8bb7176c8a3462d92b20ad20cec1ed033917e63f0895d2c9117d62fb85fd25e9176e8ba87a522e5154e0c1803b01d61b5c1ae9027022d080e075803b0306575ca958116811b2504003821900920bcc1788203077e0d5c15883d907b6024c2e5808d002e169c2238061126a097c27285528b9701240328ea70b6b00f404645b38dde176a2cfd80d1631161e142823886cb09f41788365234e121c874436585e2123417983650b0e0b6486f826304e643722c3c2f105d6466c17582f1090e438a2b8c6570056194a2abc03d0121112e0b6860708a10ab6156982286470c8c3e042578e1e1c62087c633296a112a05ac33f043a095a019c35309bd0026019810f10be2174429877700fe002405a4551925225c22a6c5fb0b69002e02089852b96002c444454581d61b5caf840ef8f8603ba166c73d2df1008601082cc880b00f4c19436980ce1fa20b5c16b192d079e20285ab03cd040e08183688a5300b404942b98d1e0012104c2090571128e9dd84a2859708241654523878e28e2272c52309c90b3600982cc8a43006c294417382e61e5cb89450f8d4e0acc040936489e3075c0ec81db15f913a65d7831682031c7408044c38c8e267a24fc2b1055e4f9c1e64497928a13a2212c03d056604d20b0c7130c9a1dca074c0e91e860582204cc0115fe136460143b98aae48121cec87b2db6135407a438987424ffa1b3c60713850d968d4848721d50a4631084a50ca9092e20486708427092c4e24053888217d401b824b00a60a44109888309a218f21aad41f12b65e6437f43438ae25b1a197d441065d0c9609c832c85a3367c61e42bd857a2f0c656834319f50af615e8d5118590af61a5834117b506a6414877083471e944d241858c120614261417ba8d656da0acc56f0aea33d209ecab115690496092905723ca477c24b91b2824b0e24557909112f2490202bc82700ad04261e884cd0581040615980050202208413f801b0d16180c01e82b304fa09dc9f589350212288446095950a35042601e973e820303bc13f801b0d16180c01e8be90f9e18843c6827d14b25cfc51040f7981a48b2077c7bf0d261f2400d868b0bc61dd407787b7007a0acc71b8bf1089d03be3e485e30036037c15986030c3e264ca12895303a5037e01e845080af07c41ee403d9282015c0168b8901de037c13e80570566106c01e90f12262011489a8c09227a18245548325079100f607780df04fa015c159841b170e121c1e48d09007a4b143368a9d1812158a077c35500ae299a06fc057188902be01e97968117081407f8329134600ba044d5eb049e172202bc2af01120acc21282c101be015c0778957066e0a9c1d294b70b9a21c425b889a8113022c04480df01c2109405780ef05660b044ab89d3066e03dc5d9810117721d0c9cf813d050e0adc0df896502b2199c5dd8b990f0a0e04485955706cd0406153842501ee2f04392859f05660b0440a8bb30116022406f80e100ae02bc10d80ef12ae0cdc1d2817b296e17343148871050e2edc0d18f8b061e22845cc88cd121503de045808901be03842128057015e0ee410d80ef05660b044ab89d3066e03dc6648815054e0e940bd94b70c6617342eb862910e232fc0608f8b114623f48048cc10a62) (q (ReplayFast.packedGroup 6 0x9e60018a4e84c7000c2d44031800600c2130c0031cb903fe00180fe84bb000c338423d800627ca116c0031cbd0896001823c8447000c3dc421380061f0202cc00300b1084600185a4841b000c2d14203800613ea100c00308b507ee00183fa839b000c1fc41c780060fd20dfc003044906ce001820c834b000c0e6417b8006071a0a2c003037d04d604082828267000c411878b07f502a6aa684e728dd029e00180a704e1025e0f088bc80e318ccbcd8ee680530acc099400d80061a4415980810d12243c13f82770d821b2413e8097024206940548a5b06c604d400680a5200212bc207840b26e616944a58555004a120c0a283751c4a01a2006c0a9051a07bc026800d0052189c038413580060acc487827d02421b0413f86c914b60d8c054869101021b6c31484af005207bc05240978566025a052c0a50269050ea8891f7155e4bd2098c3492dcd0466023828c822f16440d241158e6e5532072cc4f09a221ea06dc30700020c0a050c6a72aba28ca04bc081012502168718487233501fe38b974880fb3374bbe40538bf60be201fc4f12ca20faa001c03f0006036c758400380a6000c04b807d04fe222c03f843713de09e203ec08500fa0efc0038e32810b0214bf1409784f6014a03ec05304f6000c029803f04f201f4050842b012e3ac475e8e83087608b41768e8680fb000c01f805300fa09fc072807f89263c5a03ec27f2c3d014e01f807d00a601fa072c21304f1014e13c80db1cea014c75840db890e000a03fc00300fe121c719407f800600fc03e807f02321ebc77a8f8f1e46222a03fc03f066e01fa042c03f00ff571c4e9407d84fa00fc001961f00fa00fc00183c1078a01fc173808504e6036c1398e3509263eb47a48f6b06ba09e41e083c3049220fa06dc27907820f0c7468e831cfe3a1c186835d0492327a03fc07f050501f601f800304f201f405080e51cea011406d40e58fea1ff43e6827907820f0c1e282731d1a3a0c75b8ebd1cfe1e941ae8ad481b73ac47418eb71d7a0a0c30a86d704b607ec726407d80060f041e2807d00ff582425d407d807e000c1418493010a11e44e98f92807f01f413e803f000609e410d83c5077e01fc15a80690126193c4e98e3480fb01f401f851e811b0acc034864f012501f603e803f13a63bd201fc0010006023401f807d07860efc1ac87470ed22b844458f1b1c7610e49fb86d50dae227a046c07d011a000c73a8e8d01423a0c00082731cfe0d7413c83c10786200c1df8e87061a327c68e8247068e085c7198d230b32045cbf68e97083a347a03ec08d041601f421580a1060201f400182790232036c719407d87860efc08a807d022a03940018279043604c4034849308fa12447348e571cc619b454e4131841602341e083c502610456105808d07820f1408a8131822e1b1c3b3411584160454072800304f2086c5758e6b00d2391426e88871252124c23e8e691cae20043cd888b0ea616fa08ac0e50006046408a888a82330efc00341159cd63f7c44494ff11c6106c20f84931ca614ec60b40e5800609e406dc24313da222a046c00301b61804022808d01ca0bb413d811715d6084444488e3022a124c001842b1d7a38cc85f888a822f0f141df802d0569045600180db01ca045413f8e690872222a08acaaf04f2090c763827f005a39a2072c0030d8e03942438eb681cb121400140db84f6000c73a849304fe3c5a046c27b036501fe01693d280d757bc035404f8c421f7a021c02d156a121c3ad40398c66395201ac0632c5e00f4a294009800e0f642d3400185e60bac1b2827d000203ac01c804f00fe002401a8183070a5424458886312ea176a01ac0db0086045c03f4009808601fc02783650072000413e808d006a09cc0048183223e29dc8b9400981d61ad41ae911f250e0524004408d8086023413e879e81b701fc0278365007200d400084350bfa3b32021c3650002010c03f409f85662efa042c365000201fc04280438bee00e401a804f0f4a15140a4804304c609cc88e408580fe013c1b28039000209f404295fd22e6154c1304085809e00e41b2827d05b20bcc1789357029209cc36f400981b6002203fc27d05e6182a027c2eb04fa0bcc0279315091a4532027c03905d6027c08c8493009e01fc974842d25dd01fe027841b05d60d9404680010072027c13e85f50232124c01a976325de187c0a480e51079013e1758365000200e404f81190926050c9798131006a03ac06d8115195621741858777010a01fc111804f300e49320a1c2eb06ca000401c809f0232124cafe92ee8263046417583650072027c249814925dd046601c827d06ca0bac16c82f305e24c2c97a8149087229a204fc27d05d6027c8a5405187c21b5c01a80eb0402188c17b86dd2ec216cc0a1814911b6203445580512a0e54240ae85f881cb03ac3a3817b0229027e17583650072027c0a49146813f0bac1b2800101d600e404f82f30c0e17dc01a808d01ca187c08a8863129256dc3a3883d005605b2072c42905ee44fa04fc3650072000417591472bfa452201cc13105d600e40468684807304c4000808d05e6027c01c8485091d027e098808d04fa0bac17982f1013e046481680e4823311fc85d409f82620234179809f2176124c822409f8262000436b85f70f4a027c4a186fc813f04c4046827d06ca) (ReplayFast.packedGroup 6 0x7c01040e98bb2055a04cc09901d1023e00d808e86070e5c27542f98c9a0c0a124c4730cb108361e384a28237046ca9c40f9803603e20b0c1610ee9067e2ec8870827f255c162832c82670fe4099824f049245fa099d18d0482465202cc5ab02660acc02c84c70afa13b202cc133056604fc2d580a50192109c2b681690aa6118402c8ee70ff213bc106413f8b565dcc09f4059884e16ac052856d026603242a9846102d20be402c878b26f213bcbef85dd041901662d580a50ada109c09980c90aa607ac0b4805908c20acc2609773033d13062b685ab014a109c09980c90aa6130428c4553911e1fe4a57451983d605a402c80a508c2067e5e3819e898315ec555420d83d608345c54133884e16ac052856d079a13043c586a72a6a15bc22f890f0a3204cc34885528adf208c34887ca8983133c2bd84c716e5109e26384cf099a15bc5b582b31ba50dde1bb8593098233cc1bb81f50b72134467b437786ee130467985991b8e109a2ccc4c1293e33ca1bbc377187a13049db8cf286ef166467d82b302ee0ddc66484c119e602741e28cec8b3313046e38cf28b270abc59a44c18982133c59a44c18566133467b4427884e33dc67d8c3d0982134459a44c199920e1c4b088cf1256529c3c8858319d9109e67b8cfb199230f41c38cf3084e136459a94471b560b3c260840519bd0f2e01e83ca8af30eb4b9545718b065f620b3c167058a259a2b1c1211c91155e39b88588aa7230c1ff454f814a3b9c1e64547837a544a1b2c68306c9151614294b68a7f2d242698b4a8a770a0c09a945885d70bac7cc82828a4f0f4ca4a84288a3f19cc33b81b289f720ac4ec44f1adde1d2226ed66b072e2972261c64517f912ee3e68c4089671b0c08c44a98e6a190c3b7448f92ee123a248cee70849123e6f890f500764612241c6a90d4a1a9c6b896be88ff1ce41cb82c50fb65ae4153804f281d11f60c582650ea911ee39c85a0820b04149d3447988ce1c04234445b875a036a22bc633116e12ba221cae115921d12005c1490886002a048c5b5012110ee024943f00c6155a1f7c7b507dd07ee15282710269074e2f1808080af1f2400d8c110f6e1efc07781d303321f2402b801b0bd2255a0e9c2b303f65e020ccc43b01de163c9d3843b0f92074c00d85e90d261a2c0cc810488ab377c2668dda8877020421d858f079910f62b1874f171110ee3e487b70f86513a0e9c6c70f7e1edc0fd87c900361f0c0e94439a74e2adc21e92c882ff1c3c0bf4435ae7e00ca044c583011110b641086c4885730742938c268227052c08944299032204c711441f9b0e12e45ab441d883a2d9c5b58b731632027422a8387091a197220ec4b918c636fc4578dc48733184413d90a7261e094c95c42d5899212cc6f48dfd181e37fc4a78d9882b305641cc8cee81ff0c2406d80ff063e0b5220cca9f1429074e3a486931326074c49a440f8bda4c4423a93028817178460784b916110fee51e8616806300c4383885487f3466424390e087eb0a6cb5043ef8f7605ea1d9c27b07650c6e10e88430fc60c6a197d39f0832189c19743eb855203b42a343e18c1a2afa0a6c2b3121e0f8472d814d0a390f86159890f0d8e179a1e5d3c108a219343238702878b160ca8941edaa1e07b21e1c5cd0b9e1cea1d8c2b3010221d20a9c8190a72054a1d5c27512b5002e2f8825100150e662bd8ce88727235c0e742d384620b4a1aec73915c90ab61cc972a84c30f5c16b87ea845705ec3768260806f00dcbaf4221905e160c1164125a0a2049209bc2b3121e0882008c285002208aa028c13700a10a2e09b9410847704dc42241ed826e21e20dac137036907a609b8840839f04dc4934185826e248a0bfc9cd1c2504fe2668a0c82331814100814e806300c43e280a900360a2a018c17f1c7a00c2054c1850f6a0692018c28b0c0a5ffc018814e811316dc3f787ed015100c633581a4803320ac47b4003823200641d686070006243c19b80930aba00c45e9805f0112194c12f893510e20ec2044cbd300c20eb419b81cf12ae1e840444119abd60904046c35d027d00c60e5808d0569006619b801904f60c3200cc00300320cdc0e7803112ae0e9404482ad0279022619b89570e36005c5e9832505ce0b944904031866e13e200cc003056a0064191833703da0e9c1ee87ef0006157401885a102320cca018c003002e0cdc56e81cb07560af43d481e900620bfc18486e707260b5200cd82d00070f0c01e957b2d6200b400c81eb066e000c13e823b0cda4dcc0df827f2a71000e1e1803d03d602242e580030dd628aa044c337078600b404443c3803231421e0cc07068a36420a8c2b302a20acc1a2833917ad0efe8ef849323cd0ee61d393fe87674ffc15a430d861a04f20d4d5c1095d0446088873303510d964079588830b1f1400d818486c71da432c413d827a2ad21aec487090a445a09ec13d07710c8e1ae8241049e49ba186c30d055b0ab4191849306bb489c12491c08647440412490ec861b2434249875a855b09041279115092649ba044c089188909169508245246d000e00182ac860f000c19143038006130a004c00300110be60018e648117000c045424b8006092a0c2c0030309046e001811a85ef000c254419b8006066a179c0030cc1074e00181d285d7000c40441998006066216cc00308ad))))) (q (q (q (ReplayFast.packedGroup 6 0x73e40983b72ff214541cd87250be2390c30986f7125a20ec41c887d07e624bc34e81ce86330ad4a5a979b07fd0ae615a83d70505074e0d585490a8650c20e8c9c10856267449241bd85b2151a0cecbeb0c322f7a002c005056209fc36386910572067441786b703a6178c00382a90b624e14a32827d0c6609dc0de81bb27fa083c18c90a523e24c240e892fa863303d420f817308390ae60ce882f03a6178c48782b90d221a2400385b1270a519413e8277037a06dc0dc898d05ee30bc1ba9713037e0b743b642f7a28e429418c9308837f2b641ac419d8bc602041a685e3079a1b1c0ce85e3012506762f183cd0d22143c158827f001a0aa4364827d04ee1a2405282b9121e07dc0ce80d100ce1b6c18e8a1d05ee289c2aa839d11b22b5a0ced789037e52b40ce4385ab7a24dc1c38496869b164c20c42a18d9612ca0bfc0a92ece273a054c82102fe5e04b88873501521dc20bfc90f04fe17a40bf427984ca256a09bd04d284620a41d2813707f909762a38daa837f21ec26580f4833b165c24d4067846e019c22b419390624f32076c63326ee507c4e59396819b20b40bc40b5850a03c2056cb9f140e2e62018c02d0aba14a422280ad27ce00b415a955d016a018c1fa803108d611a412f879310560892018c031145502d60188a2b0a52111405693e7005a0ad4aae899508d623bc15182a104bd00c60168081000a00c2056c02d121e03141e684452aba03b40c980b5010202347258017048257ac3038049019a17cc056968c8327001c1ec802d0aba005c4dd84ef079a0b644878a2b071a09744a588dd04f206fc0ce84ba816b0204622409f816a224445088b3063500c632c8e0108465e0401888210e6a1dc2027c09f009e392a04fc045013e527c61d409f9b8e33e49f38193013e33aa0c9c04f166602cc663809d19f1027e02793e7198e2ccc04f8cb70fca0ad204fc0b31221013e1d4804f294e0e1461d8cf1069a027c67c83870325027e678834d009e0e1404f8045288d027e1e3837f2efe1e340d382c1008a1252027c3851876027c0f083c70ada0ec4678834d092a511c19b82c119520dfcbbf83870fb61ce416282a719f2013c6c243b18b1e160c67c8ceb070e06ac04e84812abd0e161878563196e15e467c83830ada16446789447069b027c29b8377282a027c67883b1069a4e9c2958ce30e6e0e121d8c3c7013e0cdc6548739070b567c1c28cf887530abc663437d8e6e0df21c2c045070a0ea42958ce30b56101474743a9878e4e9ca238ca9070611fc65b4385878e334c29a93a7195211fc65b838306cb0164a23434d86ca0d346719415140a1aac7474365a82a142a1a6c337013e5054678852b008a58e219ec1e111fe23a219dc01d08c603f218bc7330de50c56009801d04621682103c207104e0ea2050c63301410c0e5d38be5070a309a17cc2b3121e1d8c43542d981de0202156c2ad09aa135c61142ad9612134c583429382ba1e041454235849e0dda0ebc77306ed06b62fd97a2834b24dc19d87592b7a125c1c3831682330acc82881018a1634b403e40ef81be040407782b305b103be301803d04ee0acc0d280ef018e1a2c1d7827d00360be408c83ef06120c0407d893527d65cfc4608a210469046600d87ef0c3a04641f441a5807a09f413f82a711825cfc301827705660d3434a971510aa0c0c33581a50a36129426f41a19bbe0d246c6417d87d2015c28e4163856614ca0acc621056a0a5429d4131943e093c126904081b30c5481b40a3869204ac051833d012e55d44028e2c812b0764059836480db156c982847125e90116022806d0ada0a4a036c56d00da53dc022806d0ada05640b481a080db15b4022806d01b215ec09881591c96167420c848907622ef46628813012a0ab43a54131a93e011206cc045293e01b459b84cf19e901b615989ab00da33d42668cf880db26ac0ac80450ada15ec159850b02d215a41598cf1101e2ef42538a2902d23314036809507963a3a04ac3770262234446788fd1256139cad08a4d0f5a1bd4090850080db0dfc0d640458ada01140b194a7008a025461f857500da30da04ac0450b0215dc677806d808a058c0368b0f09a20f1461d406d808a058cb9380450b02058c6658b370a8214642b68bc300da036404a815d197622740be40d99786332c59b817d01b213ac1bb40d981b21e720becbc314125f641bb83590a624e9a04ac12d076e07640da88d502625f641bb406d83b20dfc617817d1fca3bfc44e8c9d056e32b4504806c808b0ebc6e385530afa15b422e80450f1602543e88e4a812b020420c4045855e2ef40eb878b008a15bc13b82b319e2331440e8bbd06ee0f4404a850b007a230204accc5012a56542739775120101165de81d70b2600f402283d106ee33145de82b30f16083446888fd09ce23042b344e789b6139cac58ce08b270acc285457d8aa6371c61c45538afa164c15985528b27133461d456f84fe069a2a9c4cf161d1466677808919cd13be1ed8006835725840d594a489d71ce438b83532b35047e08f8de2898316047a283872a09128e4ab8359274d11ce12f8a0088c309cc13a8308885b1e941c74167872e059a1e1c5d507850c1e0e0830684af006c12b419f8b9a067a214c64f0a51109e40e8428808b1c3c2164037808a00da0abc60728ad04c60f081308043) (q (ReplayFast.packedGroup 6 0x38f438d839c808700b401e801312825204024819d04020a9c02180630791010e038802d007a004c4a094810092067402182f7012101c6016803d00262504a408049033a0a9cad580710085067651784fb1a4d01264a08013005a1dcc024410592663312024c049007a5204070c2b3062501261538425007200f477682011282004c0168773274e04146d580e1008612440248e6081e306745d040e19206172c02140139282004c048c425282a024410094a70b0611a41e44091855e00f40168a2f12ae10541074013928200f407082a7290206dc0488013008e012407883dd0796505462283eb807a0acc51783e989920b021eec2b30cda2a7427f40f18072032401e802d0a96105c3f88ab301e24e141ee41b7807a3bb437281b707d2182472785bc87d313d41c6439d807a57941ce41b78dca00f4776820101920acc2e685d70d5e37342de901f0c4e06dc1c643dd807a255c25180431b550e7601e948101c200b41078ee70fe22acc9c28a2f0209024610082a7007200f4a4080e1005a0244032820f095a3b9c1ce87f115664e1408243cb807a00b41598c450b9257ac127850a8777342402b8c44873f20444e8886c860f30041a58dda85ef00f402485cb1bf61ffc77342d18292021212ed2f3090e45220ebc9e103ad09260068a9a847700349e64215938e085400682b30aba09245154215905e00349e684450b7206ec9fe41378552129409b40ad815a29f4168406d842a01b444385c70aa107260fc8446816f20cc05b946518d502de6ef8cd3055e2dbc0ec81c907423ed460182a51a72343c1dd812b043a55d405b823a81570c1c05581448393057cb938dd2837b03d456e81bc81db03b465841bd986632c466b8619197903b666b86191865003616c86c7001a0acc48780050d1226cc15880ed037a083c51793a681db1b2436080050566243c34489b30d1e1b1c00680a5095e03b40e484e5073d03b6107800d85b21a24347800501da0acc48789b304fe0ac4363827d0126414412e84a305ee1f6c00643bf855a10221d8c53f09aa135c6a443a993be12f426b8b2a810302041e642a1a1de121c8e741ad855e3632033c5ff03590096aae8066802b009400a82a0873f104c08242df96ae2ca41a28afe847722d411d406d8f4a01b2120c24120f101c6024843b005a0abc16f827d0b9655ec622820f0739018e03193cf00e257fa1cecd2708f628ba1cdc71b12d200044cb4399800e34b21b9c39f06e503a63bd80e886f71fc433488b70c4a12fa1a1c04f0686313c1cc42fb856630046c58d0d1bb2370481282fa86e357f491443638c6a18e41bb432d8cfe1ce40fc959a864f0c741ec83db06e10c661eb80cc801b0ac40068691185d0be6002882905f24f32189c2c107a2134c51741cb82ba0e6a0dbc3ef1e2506661e48d0903321b1c400419b988a106c68486c703350586308848b026304c451b40cd85620d5c066882d03f205841848e010036181c0bc40cd86ae0a9416c8313105a0f740db852103f2058432681cb27fe006cbb38a430a0a033428884bb0cf50c4e0fc8319064e0c4caef432783f20584281431986ae07e43268647105a0f740db81610036294c1bd8a570a0500de01b93a2838f5edc2e14161838e0bc413e81f9063214340e582b104e620b40e293ff003623dc0b09767148619ec2ef84e108be031218cc1c705e20ac430381f90036380406641c783f20d5c158882d07ba06dc18080fb038a38c400d83131486080c0e3826d114a0f32173c3bf21e106760ce8c0683f307e401887170c0a05b432c42a184ce1bea100c01d002a02420fcc8d30566243c36586c3040207e42618679047a014c54a86450d8e1c5c15482b1094a0a844ab87431a0602341738325065a2f4c0dc95eb270a090416742e785c60b9c29d42a180a61b1c6224249878a11a20fcc71700a618141244143875a0a0a07cd05f219641fc81e4053800a340c02982b1073901b62fd8ae680a707e4029870b06c61814322944311a5014e1b181f907d61da400081f906b20c2c16e860506c6191417780f90e3a006c15082f50566001c18c800512d2014c16783a900d9014e159841b2a2613d40298c2f064e25f40798531028643141fd908c8287121483e8c8b20b615348594053828612142d6909f23d6014c92643a9859e297ca88886f0912117c2cb951883f307e416e86050ed20bbc00d835908e6001cb9f41f98c0a1da4a2b800705de006c15a82f506b21ef4b46800105ba564c0e482a304ce01340fc43638ed2181482683b107520d8c417962b130d0ea61d480a487631da44fb43a986c61da430286570c3e176482682ef00360ac46e681c9130d0c663b4860505de0bd418c904d073a0ac41468986873b1da432c83198ed20bbc18c82dd0002001414182a91bd6234a18cc605006205b2036c46d01e601b20acc485212102f61d780bd0c0e0c040ac82a506a2508a0acc0bd0c0e0c04301839d0b9e05644c58319003a53ca0acc621054e3a8c1d440bd873a3d94301851d2b3e02f415882a502b102f605e83a985660a9c0acc4a50cb102f61ce86070c06173c0ac828305525b1405e439d8b9e0fb41cf8603072a18843c6899b0cb2181c0ac82a7094905fe153817e867b0acc20641cf84f6419a02ac33d296601540e741d383c20e1c0d5809d0902074a1cdc0b30981) (ReplayFast.packedGroup 6 0x52c0a4811501ba015c5b7406398d6012404e83c70f3622640f08813020e0f4c46688bf11a2255445a88fd10d2235c5508aa50112160c6e597d91bbe06843ce80552b1614c403a84db014656842d794131ac901260f088130f360f1c08383d311aa232c63580491ba611dca52404980920784409879b078e041c1e988cf125623344508c6b091a15ac0598c4716de359400982a71a5a343c6e194ef04b605ca024c1e110261e6c1e3810707a6235448e8c6b1bb207fc0ee8ddf0a56372c0248dd3022a0f3402bc0132e7d012646581d28037002c00d800d056a0b64006800527fe37ca00dc2a500360b64006807c8037557416c8005003618ac9bb84dd09e20124304830903ae04846174049801a5774068402d8016001482882d904ee003402780051be64ffc15a895b0751009e15989370026071429787b30b0a56f415b8385092e108430c97768017004c46082b3054e012401680050506002c48180270b9a173c1b48239279e2b7c18e801d04e20de43fc84490a9d009e4818005003639444d8400b805a0014024801300ae009c048800505060a9c288801b000a0a0c00580630a3e22943b18053004e0d4c00982a7055e5cfc460811b05660dccba3807109da0fc40468387053901c6009973f1182046c00282b30f3e0fc41c683112dba25b2013c063000a0a0c00d80270a3e229404b40278566013c0318747000a004c013825d0d7642ac8fb9259229611040574027800a0abc009973f1182046c00d80272a42360c0a74027800a009c6174063800a004c157973f11820d646de8062801700141418013054e0abcb9f88c100e20244005407183e60acca0a835904be36f4053400b8566013c1cc800500265cfc460811b282a524ca4483590fde23bc6de833500e230bc16e82db04ba166c85591f7262a002c04240718566013c35d8cfc80af00b4002828300260a9c157973f003617342eb805700e207cc0539415037d01c6002801300e20246b74848d0e5901c600d82b31d1e025c064819e80af175c016800505060cdc00982a7055e5cfc159862f0c3e186c77380572c12029c0ea81f30a9e5744323820d11a2255405f95d130220afc60c8851103a12dc05d97f91bcd015e30d861f00265cfcb6a80530bae1734157801b037e09ac0d9836f0d46036a016c049055e004cb9f88c10236006c01685cd0bae015c0fc86210c3e186c510851b00e203bc13b95952e261fb4a498ee700260acc06a81a480e3012402b81f9005a17342eb801b00265cfc3108a210a36187cb6a8309050609ac351405780ae004c82880df012d015e02b8283005a175c2e68013054e5cfc46082b301aa240c312809103e601c4226875880e3004cb9f88c1054e00b42e685d700ae0a0c04881f30c4a240c773862902362eac22782af056601c41c24091814e0ed41094071802604c412d82a7055e5cfc6a5948901c2149415995bd126e0becb7a81892c71015e0168013054e0abcb9f88c1023603bc13b80711206189410780e91756024402b816081233b9c00982b301aa024407a81f306ea0b1410940e981de025a038c0ef00260462016c013056601c401680ef2f020462016c02d002601c421a8049054e0abcb9f88c102360a0c07490510e2a0acc02789dd0036053c53185bd2a4230bc9b49415194903a6141802d0026006c038843500920abc46081f90a360dcca90826b114a505418480132e7e230408d801b0d46029409d80130566025cba381e303a211641c383f081c7004c9d3843f212101c60168013054e5cfc159890306d208e49e78adf0b0a0074038828304e2173c14884f881231d641c28baa80e30acc077978106f6153a016c04900260a9c157973f1182046c06a801b00e203bc13b874928b2024404b9051175608e401680f4812f004c1598100812351641ba82c50472255c549812480e3012400982a71182006c0319521029e01c411c871f1c2d01c615780132e7e04fc6224063854e1d9a024c013054e0abcb9f88c102360acc2ec85d10dc6012403883a50472018c4ab865320a20ddc64382b30026414402780ef01221324b8f40918026035412e908f23ba48fc4f1863080c7176400982a700e20e9411c804911821b8c2e885df055e5cfc08d82b300361c141808741056e1bc4739806301de5e040de83f720a20d0c269810480c7004c15382af2e7e0acc14180a72c1207cc03140718092004c46086e30ba2177c2ec82a7055e5cfc08d82b30036001414180a72c1209c40f988a9003a4f3c4db89e900c7079420740498026230437185df0bb20a9c157973f009200141418271003a4f3c4db85d900260a9c2ef88c10dc6012400282832e7e029c0f985d10236006c4f487050e66174407440498ba2177c15980490506015c34a404980260a9c46086e304ee1442021d6e302e100f6319820e805b106c01682b30cb200b420d801305665cfc26f862106d22b7c07181f1069a5d1c159819b0992131c1a28c22805b00b410780398026240cb9f84de805b004c54982b3055e0fa2009c02d007a004c4a080490072083c021882b1599010e0168039007a52044a083eb087100e6024803d29022504009802d00e60acc0ce8043009e2ed465e881d03c20f5446888690072328c04b8773087a0dda01cc043005a00f40098941290201240ce82a7056601f462283bb0072))) (q (ReplayFast.packedGroup 6 0x11d492e41d9980e335c03a819e833b121c06c407d833a30cc0ec839707420ebc6588cbd0396335a005c00b00f901c600580708103002c04043b380160efa16fc00b05bd004e00984068763002c358437d80260df2054c00b01510ab600582ac840f004c10343a980160ec20fdc00b03f50e9600583b282f3004c0bc422b802608aa09ac00b02690e76005840a81cb002c072403f801600fa1ccc013178d0e16005868686f7002c3164009801600221bcc00b0b3d06c600581b086e7004c5e84369802617aa1b2c013079d0d86005850883cf002c0f340f3801603ca0c3c00b030d0d7e00987f28587002c161435d801625ea1a1c00b07990cd600586ac8627002c637431180261a8a131c01304c50bee00585d285ef002cab042d58016167215cc00b16e10ad600589468567002c43d40c58016031200bc00b002d0abe0058e4a854f002c25a429f8016279a14ec01314a50a46005945284ef004c452426b80161792120c0130ccd08a600597048447002c114421380260d7a102c00b0cb507fe00582b483ef002c0fb41f380162c220f8c00b167107ae0058988805f004c01741e580162cb20eec00b1645076e0058b0e83af002c59341d580162d420e9c00b164907460058afa829f004c0a741c780162c420e2c00b168906fe0058b3a837b002c59f41b780162dd20d7c00b16f906b60058b008357002c5ac41a780162c320d2c00b171d06860058b56833f002c5b9419d80162ca20cdc00b15fd06460058b6c831b002c5c2418980162e0a0bec00b171905c60058b6082d3002c598416380162bd20b0c00b1679057e0058af682a3002c5a1413f80162c1a09dc00b160504960058af88237002c585411980162cda08ac00b169d04260058b96820f002c5a3410580162c5a080c00b162903be0058af281db002c58940e980162c7a071c00b169903860058b9281bf002c5ca40dd80162d0206ac00b15f903460058b5a8193002c5af40c780162d8a061c00b163902f60058b1a816f002c59040ab80162d9202ec00b165d00e60058b048047002c5ae4013921e002e05b80230002002c011801300a6140c282802300ba02ac0028c431455002e01182ed0015004e0098451031a00e205dd0fd015f0524817405d8046000402e4039856600e2055c0ab294d00e601c80428157008c00280131a5a2b7c06185831abd00e6055878f007102ae05580af017a02ec15984b71b7e15d403180b718ed02f625b8dc4815f02bc01c40bb8072008c15784b70732361a055d489007302942668013171600e40118337055e35fc6c59757119e24ac634800100160ebc1cb8ddd0b021b846b1403998d20abc6c5801311820e04b4c8d6300725652013c25d04a6025a011c2af004e02ec15982af004e132401184c71846106c055974681774e9c21880e28053181c32940278052009c0778c44816f004c460973f075a046a01cc27304ea002a014c027016e13e4011802901760f7c05e864d0072394205ec2a7074902ee15983e1099a054465440b780460acc08440ab868a142a02ec3af0015009e02e8027001609fc62240a783f202f202ec02700265cfc0118a2f1a4e01742c2800b056e0eb41d780f1014e0d1407640a79b1631546c8849d1aa5009e00986e911825cfc01182b304f601ac5178d2709be55ac01c811b04320d9c728802680d709f46224023a82a01ac05780ab04f64ffc0098adf014e008a057c0131a5902ae03580130566505422540a7856628bc16084bd11362a02035c0a7002607cc15388c100d6240c22780a7054e004c56f83690bae002c2b283af04fe08143328d2d055e50541598c77179a0b5451792d6814f02aca0a82af12ae524c3f780a68157004c56f8d2d0045029e009973f0665012682881f90092427412090668093492c0e3401980920062051d0e7091a46aa04eca612079024e0098092812f427c243903480fb001415c8071852a0a0415a835107b20f6c14f88b7015501664149393281e0aa41ae4057a9da08da024c1f90b75010e04b807d00ae01c46c6809d2dc631ac60180131bb2374c02484772e7e013c1a280432776058c29588d51b96232c53584db06c101260518c0300ae374c04e80491bc231ac0af80712dc6376440f80592eba3dcc6b2837f2b2a09dcba940a38026230204ec01300e2027202cc07100b2378403e80131806025c6c68049013b07ac3374097855e01f603883cc80b3165463580711bb215b402c8b6f1806025c3e3807d02c614ac6e58737018e088a04bc07100b22dbc601859518d615b46ec871d00fa058c2958dcb148a0004005405980e2016203ec1ad078e511cb1c837f07020cdcb0a8d6502fa5aea038c071012e3634a4f807c80ab078447488d112aa23f443488d7296601d402a4097816e015c6e9948718d65f642b6858f1bc2018c9f38d8c80c7076c04e81ab070e1204a18405780ae018c038cdc71bc1018e03180711b1a01f60248c0280e3015c2c181f52f8602da031d49f00af015c02cc4cf1bb1015e5b782af1b1a01646f0948900ad01665b78c03009205a42c5864080af37642c4878b00ae0abc031837f034e28bc02c817080c70abc6c6805706ca376202bcc031bb2058c29585571b9501260f088130f360f1c08383d311aa21cc48e8c6b009222640318dd903fe07742bf94b11bbe14ac0c881af1b96) (q (ReplayFast.packedGroup 6 0x36da06ec00d1b61030e0068bd68183003468c40bd801a038205dc00d01bd02e600680dc816f003470740a3801a345a050c00d1c3902760068d4c813700345fa4091801a368a046c00d1921020e0068c2a80fb00346dc4069801a353a02dc00d1a3501660068e2280ab003418c81fe807753fc8d2402bad9a1a7a006c02b001a28aa015c05900760aa40508055007600ac19e4059807608ec02a803b0056024c03486db001a20a4418820f145e311202ac05500760004015809304660d3400685c901b20944af54055856218bc19b803b0056024c353800d00aa0aa405080830002016c1bf8261075a0b5c01f80590e42036404695eb048601f41bb84cb0145020e417803b0d4e00ac0d986430ec6192433a9385045606e40dd801d04c606a202ac05500b700ec00680010506205c7cc8207113a0d6202ac053001a09d413d814305da0ebc620805480b32534bb88a1307ca5fba02ac00d071900ee00688ef00b204dc19b82830562050c1bf803f0106106c02a80910076016c317864b0c9e1914365891f039a16c439082a71262565c17b405b80b60154041800d11de01641588137000e0a0c1778249013602e416a409b82fe1cc46d0894c80b70aa404d846b003a52d402d409b855204dc140824b00b50246041813711de0164006828305de0e8c130894d0db6402201dc083001a23bc02c82b1028600fc09b800705060bbc15483af072e0cdc01d862f0972016c04880bd03b6058c0eb811903a607740a8812d076e204c35080c10525016e04181370562001c1a1403b80b6114c09b800d11de0164158814305060e5c1d7837f05de020c04e8055007e001c17682a90972026c01d80c30e4a1cbc074835301d9026e06887250e5e031c1a9810680771f9c3f187dd0fae0cdc13588cd119e22fc495803b02c207c40e281eb0e561ca40ae94df0b021df49c58d2f1ee500ee46a88f3119a030401d813b034e07440ae84a080b7114c09b800d11de0164158814305060e5c1d7837f05de020c04e805505da0b5c1548337097202dc02d815f034e074406a83bd0d42204c7a287810725016e19b80b7007e003402d81bf0156075406883bd0d4203042c0878102ba04b40f6828b091a2034912935b235a026c957405b866e02dc01f8007076e09ac46a88cd119e23cc45f892b007607c40e280bb0f020574a6f858110261df43278f7327f6488a01dc8a101823a147c583e300b6086c048864f0d9616c4111803a816f071c08080b7020a0ef4350878110260e4c135409d807e0cdc05e815102fe02720a8c72502fe0dda05ecce71982079465981cb186902761bb803f01790156041800d11de01641588143007e0a0c1bf8137066e24e410a862f0c9e07344a687210e8601541bb809d017b12e4051c16303ae028c0f2409d997e2edc0518cd880ab00344778059042a24e40418283026e193c4a681cd0e860aa4390862f08360ac40038143007e0dfc1d78397066e1adc04e8055017a2fb40d68c1303962f8205ec64f0c5e02f40d581af014606da05ec00d00ea036202acba318f2315c63d8c7113f202f44fa8054813b00fc25c80bb013a03bc07481050146030a05dc161037e057c0a880a38a62565a04ec4b9007e0ef435080c1013a031c06a80ab03aa0344406812d05250276229826b11aa23cc4d68e84807707f400680a3013a090c01d80ba842b085416a8249044108560418059026e0ac400383430123003404840b9801a02e2041c0a5105e23bc02c800d0506020c10a824904da120cb158a12842b04dc0418353014a603c1e284668107029409b88ef00b2003414182ef129a0854af486430105085600688ef00b20aa41af8283026e2534177841109520b3c041c1370d861924041413780b204dc11f82150562095a10ac82f042a09b42419050847f04dc16a882f047d095e09b830d070a0be211fc249044216c209bc13700d2003410a82b104f904de310823f0c96247c09b423f855208fca5a980f1d91016600082b104ae0cbc17c80690db601a4740844d00b228ba1afc2390c7e08da1a1c6db089d0cbe12b821501260ac412482f92fda0e1217cc00d1889095e00682b104ae085413ec429070a311212bc607055201a4310846f026d08fe41482a900b2508c39c81f90ee1022e0fb808a83d30cbc9bb419982b2024c16c913b259505668488159213609f40ac909b274e415ca7f8437033242620a0c25124c500ee0a0803b03d105fe32782ce829b0ebc054c70f04ae053411f80a913ba03340bf81fe84af0014424870f04ae273c3c4878706ca0d0a0a2c3970289018e2bb8062840f1a9c17c41938326081a186c00d0a5908fe16c823e859f0034807425785b2095a136c00d0d9908ce006981684130004bd240998a625aaa01dc03b013107d6104835e833b000422141538692054a088c1111e15006e13f827d0035064e04081f5000a20cc9e5402d846607fa00dc01b005902060068080804b4ddc01241458dc609b40a740ff81fe0512087c4b70355020e48f81b28057003401580830cbe064cc0b8875021e111c2e586db033a0c34167419d801a605c0ce93a6810700ac0068193010500ae015864b001a21d4353802107760854158819d18890eee4fe8068833b0f4426782b4821f1a9c01080690552043a015c1f9005503660ce80d9091a42e21daca7f090a) (ReplayFast.packedGroup 6 0x371c0b0809903e600b40f0834502b20f541ac88d510e601041b1811f017a016404b83ad072e023445d813a80b30e1c1c1808d02ce04ea020c41b0126008c1bb809900ee00b41a2815906b207846e381f302e2239c10d805b0082016202dc34503c20f5446888690556063426b80b680830014869896904c20b7404b87a521a900b601c84d70259008e20d809300ee05c4016804121aa008c0ac80050002434c831805b02c202641ac828500d2020c3d2825d04ea5eaa041c0391b8e020a034c30b1032056429c815303c224fc474888111a22234455886912aa541c0aa875d211604a4391831d045e41d202dc02d083605c4049802302b20014869804121aa01dc6e383d706a2025c3d282a5015601a402d81df017604644b981c4815700e4041c4d70105016e016853900d204ac9c481550fb22054433805b01762284421821d009d01a603484d70229008e03b833700460f1c0dc84d70569010603b8041015600e419b838909ae06e2055c3370692008e1c48022808300b420d809302e20564002800105ea0b748699063209e422c2fd804101d64e8c444886305763d2a02cc05909ae042204dc1bf00f301e403d803880ef106c049811b005a05c41028539219201ec03b804f09a605a2017c795120900360908337061e255c1d6828d022e05740b0800d06661ffc1b681dd025e0c2438f88de801b058409083ad051a0b6414c8295001a00bc195845b05fe07b404d402f846255ac1d68331058e262c10b802f048202c410c823d029d029e01c852b0201026e0cf84508133072c01180dd09a20322044c0a702f901f651a81608047008c044807c812b058414a828501234fec9414089899213440d0407d8046010c26580e88047527c04a808900fa371c16c81810e9a054401f809109a20ad408280c7015603440d48023007218dc341853101321dfcbfc91730306505c3d8409182a203a404d80e1012206e406f8075016614c49d380072079025604a8136811301f416c808914563e640b084eb159d0226044882b00fa0b640af891314563aac23c8163806211220afc2d9145611e40e4408980fa1cdc4158181045a0b64515407d811201f2087c03108da35e412183b48023193413b8011299d0256268810e80fb15c4a4f8dc70b06088c16c8151012a03a40dc809b01c201f404880750b0214c411590c71592128a04ac15102be05440b087e502c600e45ee8095173d058e0b184d101a1058e3418e2b0a6204142c0935482bf2fe40558e2b1b4d054602784d103ad04fe4c58160824b0c8c0cf9076805b1d1c016411b834a028426a80bc81df033427c40d5819a05c201cc151046a371c0d393e7023600e411f80ef00c6035208dc11b27ce08ea08dc13f034e08fc077811b01aa258446688a102be07440b9889d04b604920afc13f034e08fc07780d512c2233c495838709560542092c12502a2057c34d8163043a0a3a08dc11b034e04fe6e3823a8237054408d84c90335046e124813f047e03bc0a881eb0d0616043598021054a035401f83870236537441587790f02089413c81d0823708fc01f80d502c603bc0a8811b056a18dc328855e849313340a8423f82a2527c11a423b82a208d6266813e8467503c0fc9766845706640ac422982b206640494213afe62dfc1e18212833f067c049402d8c7600b2111c0c709a2037a01dc03b033e0b64af5403b8332106c01d82230ea61d5ca7f9344844736cc1278751155e4cf201dc1990ee6106c01d82351b6500ee11181990ee6106c11a803a8447066416c819f0836052c0208773060a019c9d194ff1112218c4848f6d0a7a141c11a9343266256b42ac8c7283db188438b81ec84434e0c1d080f4833301cc110841b00e6066416c819f29fe479a110c4850331085606184d9024907963a3897f06961be20ecc09d067e04b2071c11b067e038a0cfc5cb0062111a09bc137097203a2076c07501d9047e06981e50c76047a097c269134d034e0698c0681eb0a140b040d381a6088410a8ddd01a60cdc1c440d3833e010c1148d91025e233445f88d11126088c66b81d9098a37140698de306b238ac3318dcf043654a40b0827912b625a46eb8d6704b60adc1b540d384460d4c10a8ddd1056067c02182291b2204bc0ec84c51b8a024c66b88cd1142234445a8d3d02560c6c68886b301a651940128279133203d404b4229842a4f9c6ee4223812607640ac42218782335a10ac19f09b2010a0d2c4d709a60692016c363009d0036006802c80530034014400b801a002a038c00d00e1010e0068042841f00341d9420d801a1152103c00d076100c60068030809f00340274205801a0ab208fc00d023d07fe006852683fb00341d441f3801a109a0f8c00d074907b600687bc83d700341ce4157801a055a072c00d01c90796006865483bb00341bd41d5801a0d9a0d8c00d036107360068360839700341ae416d801a05b20e3c00d066902fe00680be837f003418941bb801a0832062c00d018906e600682c0836f003449a41b3801a0aba0d7c00d04bd06b600697d283570034be741a9801a08a20c4c00d189d05fe006820482fb0034a2b4171801a19620b0c00d03fd0576006883482a300340f9413b801a360209bc00d1b3104b60068c28820f00346114101801a0622076c00d02f903a6006817081c3003462e40df801a)))) (q (q (ReplayFast.packedGroup 6 0x264023804b03f2082c0b880a914861ce4196831501020054032824d00f200ce0798226802b0a944c58015006501ee02380a9013200241058079012e0564504838700fe2e6a032c0970a46056201ac00900c2094401a404b808a01ec03282dd008e013c15283590eda599c15282db05ba3904281834f2bbe1f940c5804b09e607049ec808680f7019418e8353004201d2032c0650ee601ea03ac0750486050203ac0091901013e02781b1000a0b7416d800b02c20f1c1a88327008a002410587fb006e221c464804729fe158403e80910f4a01d41c54091801242e4121926480fb0024271407586b62602034c103028a23b2027c04702c2013c03480d52846106c03a4069809e01a417481610012011410f8239144601ea027c04702c201a403e80d508360114a7f84a5009d01f617485c100f7002c02294ff005d01d60228073a9fe013a037d42f0a3a5bea034c04704160c240fc8065808a018e017805f8e2e0082023c2e105c6011a027c00904162ba49f18a3e808f0b5c0238147009d011e027820b008a0b643fd816f1102225c023404f841609fc3fd804504ea0e840b7816111022224142889711c6013c02f80792b85017e004827f01b1013e004820b00c201e402f804e80c340dc85c938320f9017e9f791a2809f0e841d78068808f011c1269131259609d41109276808f002481b90b9044209d483e402f8012082c01740098012011201ad34301224562010c00b29fd003e04c82b3031213140374009812601cc0078035052200244dd82e10452030c19283a112ad0026049841b29fe003c01a820b013e0084007803501260b64004803100c500860078035041600c488940098416003c148806500c2011c01a8017040251f444388c9009e00840b083c7006204f427782f50012509c3d2838b071e0d6c0bb827129d65b3c0ba85d70bbe05ec45c819c8043082c027800f0522017c01a809300e60a5c1528099000e01f4114813d004204840b283810159013e0278092801f024c1058075013a0c2404a820b00ea01ec007809f8062512a007c09305b201d403d809d001e082c1848007078e00c410587fb02de221c4649345032e10b4031400f841618bca13944b001e4644031874f0f4a126449f409d80f601d4105848f01260b640fc809d027a065c8c8806305ba09140fc820b222651f444488632765027604982d9041607e42f7807b00ea01cc0b7888910c6027412e91a526864ce48ac8183013e044c114409f83f20b7403892a1110a4a0a04ec075012601cc105824f04520256038813480f7051c04940758126106ca7f8073137608a4127809305b2082c03a81f9027a4d0c8ac83a1012901d604980310075018e093934280b301640558c2509b2038a02ec35700a900960b0802500ba133c05e80a700c60d5c9d34063866e01561d080ee804b015402e80a30b56011401282f7023602f410680750d2e542c02c809d0c5e04ac04f402580aa028c2d5804500c6024c052804300f614d40b0819503fa009410e907080c716ac10980c480ab01742d5812d041e02fca8580550105017602e84cf0071017629b85ab0102340a027c20b026901160d993e7016e01140d99487013206cc060811903b60114415846500c60172022c161016e030405c83770366527c04c834903c2013cbab88cf1256046417d81db008a018c370805d0fca074a063c2c50b0a07041ba40c3810613e200ac28d065200541cc40c19b8e06ca05dc2a5014502e601c80b789a2013a059c093180206446688075068a0562050c0a10696041a058d3a7029208aa051c0b109a205849f380a2816305849f381bd099a02e2051c4cf014502ae0f2834b06820852046cac704a6091c938408381560084041808b87420582041c08d011600c4224808d004209d40fc8a430466191c16c880b0faa2b3c505808304ee0e3462182cc8107177c041408d804200c413a823303f219349f3882b065a00640b0817908922b3c4f8402180620084224406f84de18f2025c16100fa070caa840218156008402580fb03f2290c11980cd02c2191c32681230a2601bc3d5837d054611f423d8a73040613f4415808c80df008402582e5019a058416c82670505012e0fc8a43019a058401082d90602012c08e81cd26ee01bc0f4832d0d2e02341c640ab82420082046c0a902c60a940fc8a4300420b642cb84f7011a0b944c580150622100c062408d83f2290c119864705b20c0418b827304ee004422f880a8107117c2704021804203340b080830032022ebf380c4810707e401080db019a058418480310892290c10b82730c8e4f6c405888f03ba2b3c16482d3067609da010c03103f20534430846104f60e841d6804d0892008400c8516804300c4224816103f2290c32393db1016223c1518acf00420cb4045407797ee2ea4616861917cd01a618282b706123ce41cb80f0802b00540b0405b80722f5426c80c280b3013c020c1d906960d04061403d835a09cc0ea82a2805b0e1c5cd40238c6e0ae2005c09b00ee00b41c4802d054a106c049802d008205c41a880230016061c01e90748017106c049802d008205c403b802309ae0ddc1d082a507123ed40608001013a08740059074808300b401183770836024c03b836307420a941c480c11f6a000404e821d0866002c837402d80460ddc20d809300ee) (q (ReplayFast.packedGroup 6 0x244249807c802b14142c1822d0149003e00e83590006014c06d831f058e0824000895f008a00fc16c87fb01320edc19b862f083614142b6802503ee06ec46888d5112601d400780f30b120052007c873010a005c023800f007225ac0ad80e7031e035c0da40258a0a01140db81af0b0636740c08467021d00760018359008a03d404c83370c5e0b641bf827505ae09ac468889300d2086c061839b01ea007404d80fc803b027c09c80fc801f0214a1e804680070b0c01a82d9001e007405d8045006606640128002806700d400e8033074e085c258828d001e0ee401b810d018900ce0078035017602bc022402581760e8402083910155007601a800f014613e41c483a1003a1c740228033033e0664012803b072202d4020813315ba275c0a5829f09b20c0a020c201033e15142eb81fa807701640224037806e028a019c00f003a1c7c27c816c803b00d4051800f07420b6401d801d006601bc01bcb77089d00960228025014100ce007801d006a0e841848217043211841c482d900660da462085048067028c5bb800f0076113a00ec035001e0e84184821910c2028c1c482d9003a209c1ca87cd03261e1c02b808f0802031200ec00f006a0e2427c80a307420b6400e804500761d84020822b2d160fe40c18037006600e426c8ba6808301140928027057a1e94046401d801e00d405183a10612085c430846100ce161c00e85d90c52004c02b817313f500de0228041004a00dc11540a3817600d2007c2d9001d00d616c8034804b0a1401240118022028a01ec03d0145015e14280568013002417340cb862a028a064c28503e1030e1d580a280070a1400140c186aa028a05ec285036102e614284a4816f0b2c05140b183ea028a057c285112902ae14295aa814f144c05140a5801235e204fd7a101450276004905c8137033c05140958196028a048c0092309022e00491de811300248f2408784ce028a03ec009231d01ee00490f080ef00248ee407580120962039c009231501c6004920080db00248f3406980120952033c285046d018e00491d680c300248e4405f80124882027c2650145011e00491ea806f03b40834035801e030c228800f033206e426882b4806702c41fc402f801257aa010c0090041003e0078044804302bc86c40178012011c8f8401580120bac6bc400f801e00540109481054a0f6c01782c30002005c16e80091bd635e200bc0011592520400b820101b6183c476806906de0844223402f800200541414021800e003a00dc98101b500564dd800f8012000400780710e5a5ba4249978e801f0004141800105ae0bb4177827501160a140078009205e073c07c906520c6415449e9052801f0004007801b091a005200dc009091a489a00ac009243e0a841b8918e801f002486c910521de4404afe90fc80130054002800f041600240fc842e80130054002800f0012082c00d827f005e017c1804015808a00841058015001e07e4180808b050a09d40048e9f0ff64e8c4408897006653fc04d843101f100ce00a800900c20934027913080430114010801500c500861058015001e0c0404582850066011200ac015008a003c105828300e200d41ab81b101520994010807300a6048406d402180123a7c105807300a61fec9d180e51112238c010403584160a0c038800f00e6014c06d812104160a0c038807300a6002474f87fb274622244718021110e24a40078035054a37ac01b82fd057e42fc236403780e2003c004820b191602440d18560806b082c141807100e6014c0048e9f0ff64e8c44488e30042003c06d816106b2099c13280e50a3a048c1b940218012082c04b807d1a0a42fc4d7401585da0024105936105de1fec9d18881112e0f5c0b0828504ea011400a83ab0042081ca7f402180120184121806c802b008401a835305da0f5c00a8160806b0bb4105833705de00249b087fb2746220445583ad06fe0f5c04c826b119e24ac007800b29fe2534185858d0c1628445699507305e1c3424690e480430f5c0b0828505da0024105936104ea0bbc02280672746220444b8037006a00841a993771d0253fa010c2ed05de09d4004820b26c2019c9d18881112e0f5c0b08285004200d2039c0750012082cb7484930e5900ce13a8032806f0024105803680db002407b92652706443a01bc8572dd24e0c39640338012082c098803700660562032c2851bd5013e93b93832595012e0798064808f0b4404b40378012093c126908127f6434a019c009041604c412892e527f649e200fc345068e01da00ac29b0c42601c2b9801f05e5003e0258015008e003c0fc820b000a0b6c027898104ca0a0a007c009009607e41058015000a1fec16d8037110e24a4022804726c20cdc02782c705920b14190831f063a0d441a9809900160edca7f807d0ac202440368971103a1b4c368800f1b8e079c0dd88cd0d720612007c07d0012082c2b080910f4a06bc0b881c7001e0db40f780ff26e6043a007c00f2786367200ac04f008e012c0fc820b002a00cc04181b70a36099409a4033802a01140278009054a0264023804b03f2082c0b88111015208cc28d973500f6349c069815906f20e1c1134015809e01141528047009607e41058309058a005420d8083024200cc044807280670264004820b00ca09340194015858a01140278009054a) (ReplayFast.packedGroup 4 0xc0fc800f000e00341c483a10022000c04180450026055c1728a0f00b1004e022800d0176003c00383890006020c05c804903c61d4c0bf400f8006001c04182d9001e0022008c007001a000c04183a10612003e1f38028801b00340188002801b000c00380830022004c0068217035604740e6400d8026000c0fc800f000e020c16c8009013201140068957015a0d1427483471c2e5122009c003001e001c04182d902ae04fa008c00303f2003c0038083061221842308219042e055c0d780f5016202dc00d400f84f6000c16c800f02160dfc0038083075a0e5c1d7803f013207fc46a88730012011404c80ad02ca0d1c1a2945d0b0230b2007c00303f209ec04c83af072e0eb4001800701060c1415b8045003e022c243807a800f000416c800707ae0a0c05d800f05b60194052400f85b2001c1eb82830006014c14480a4800f001c00782d905e200ba007c001002a00440018053001e116c07a804d06b206dc163832105b224840098087028500561d6800f8132003c00a8011817a000c02980db06a61934323876305b2140c00d877b0de20a741258010802b000c0298001008a1dac3b183370c5e0b6420d837f05ae09ac46880bd04ea224c03480750436030c00e8017002a02fa00ec07300e2017c031805100c1005e16c80210292))) (q (ReplayFast.packedGroup 3 0x41440048a79073e0e2405d8b77005500260218171008a08a40118088800b000402a814d0002000c04c80050012034c006800f045201dc1c3948706f1003e0068003001213ac693400d8006053400480d300860264000808101660034341806c801b000c0034009800a02640a680450006024c00080790452025c00484eb290e00b45044009808a0264000807904520d1419c80050006024c04b80f500fe05344be805b009e031a002c0990002000c13f8005001a02cc1968d270011003600480078086136416f400584ea03d404c80450006024c000807904520d14107801901820272000c001000a00ba001c0030062) (q (ReplayFast.packedGroup 2 0x1ce40638bdf01960e0c1438027012a00f2003c009008a0004001800700ba0c1c2668042800f026400380b28013001413d800b00ba002471480450016017407a8099000a085c13d819f00f2025c05482730002000c025816b09f2029c01e4009808a000c04c8345041d001602280030126000400281710016) (ReplayFast.packedGroup 1 0xa000403580030012001413d800701a602a424f8a2e800f001410b8009008a09cc13d819f0002000c0038389019202645178d27068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37368 : (runProg 6 (evenMask 217) (s37368,get4 s37368 0) p37368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h84 h86 h88 h90 h98 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),(R Z6654 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4172,(R (R Z7252 u98 98) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1797,(R Z5017 u76 76),Z1797,Z1797⟩,⟨(R u49 Z2551 49),Z5853,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z164,Z3488,Z6790,Z164⟩,⟨(R u86 Z1120 86),Z4530,(R (R Z7448 u98 98) u108 108),(R u86 Z1120 86)⟩,⟨(R u38 Z1934 38),Z5180,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2764,(R Z6044 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R Z6914 u70 70),(R u65 Z447 65)⟩,⟨(R u90 Z1336 90),(R Z4743 u76 76),(R Z7707 u108 108),(R u90 Z1336 90)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5453,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2992,(R Z6196 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z685,(R Z3976 u76 76),Z7041,Z685⟩,⟨Z1503,Z4890,Z1503,Z1503⟩,⟨(R u38 Z2368 38),Z5705,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3128 63),Z6462,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3291 127),Z6702,(R u65 Z26 65)⟩,⟨Z924,(R Z4230 u84 84),(R Z7286 u108 108),Z924⟩,⟨Z1821,(R Z5049 u76 76),Z1821,Z1821⟩,⟨(R u113 Z2624 113),Z5871,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3536,Z6830,(R u1 Z207 1)⟩,⟨Z1168,Z4577,(R Z7594 u98 98),Z1168⟩,⟨Z2003,(R Z5236 u84 84),Z2003,Z2003⟩,⟨(R u63 Z2826 63),(R Z6079 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z3764,(R Z6959 u70 70),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1371,Z4767,(R Z7740 u98 98),Z1371⟩,⟨(R Z2238 u108 108),Z5594,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩,⟨⟨Z720,Z4036,(R Z7131 u98 98),Z720⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z4911 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5739,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3190,Z6500,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z6728 u70 70),(R u1 Z43 1)⟩,⟨Z972,Z4350,(R Z7333 u98 98),Z972⟩,⟨(R u40 Z1837 40),Z5090,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,Z5970,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z320 15),Z3591,(R Z6858 u108 108),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z4682,(R Z7643 u98 98),(R Z1259 u26 26)⟩,⟨(R u40 Z2038 40),(R Z5262 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2889 88),(R Z6100 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z567,Z3832,(R Z6983 u70 70),Z567⟩,⟨Z1403,Z4810,(R Z7764 u98 98),Z1403⟩,⟨Z2295,Z5628,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6312 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4081 u76 76),Z7186,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4935 u76 76) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2513 49),Z5764,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3219,(R Z6546 u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,Z6760,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),Z4460,(R Z7358 u98 98),(R Z1046 u22 22)⟩,⟨Z1912,Z5147,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6012 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3637,(R Z6889 u70 70),(R u88 Z396 88)⟩,⟨(R u90 Z1320 90),Z4715,Z7682,(R u90 Z1320 90)⟩,⟨(R Z2105 u42 42),(R Z5299 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2940 113),(R Z6151 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3868,(R Z7007 u70 70),(R u15 Z634 15)⟩,⟨Z1464,Z4856,Z1464,Z1464⟩,⟨Z2341,Z5666,Z2341,Z2341⟩,⟨Z3101,(R Z6430 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z764 15),(R Z4120 u76 76),(R Z7233 u108 108),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4994 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z5787,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R Z6568 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3263 127),Z6668,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4182,(R Z7256 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1801,(R Z5030 u76 76),Z1801,Z1801⟩,⟨(R u113 Z2572 113),Z5857,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z174,Z3495,Z6809,Z174⟩,⟨Z1142,Z4542,Z7486,Z1142⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5186,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u86 Z2783 86),(R Z6055 u70 70),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z455,Z3730,(R Z6919 u70 70),Z455⟩,⟨(R u90 Z1340 90),(R Z4748 u76 76),(R Z7724 u108 108),(R u90 Z1340 90)⟩,⟨Z2191,Z5463,Z2191,Z2191⟩,⟨(R u90 Z2998 90),Z6204,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z691,Z3991,Z7047,Z691⟩,⟨(R (R Z1521 u22 22) u26 26),Z4894,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u106 Z2380 106),Z5712,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3152 127),(R Z6475 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3295 127),Z6710,(R u65 Z30 65)⟩,⟨Z936,(R Z4238 u84 84),Z7292,Z936⟩,⟨(R u40 Z1825 40),(R Z5054 u76 76),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2635 113),Z5907,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,Z6836,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4584,Z7599,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2024 u104 104),(R Z5244 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6084 u70 70) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3773,(R Z6965 u70 70),(R u15 Z517 15)⟩,⟨Z1381,(R Z4774 u84 84),(R Z7745 u98 98),Z1381⟩,⟨Z2248,Z5603,Z2248,Z2248⟩,⟨(R u63 Z3030 63),(R Z6255 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4046,(R Z7136 u98 98),(R u15 Z726 15)⟩,⟨(R u86 Z1541 86),(R Z4919 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5743,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,Z6519,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z6737,(R u65 Z64 65)⟩,⟨Z979,Z4362,Z7341,Z979⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5128,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2684,Z5986,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z335 79),Z3602,(R Z6875 u108 108),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z4688,(R Z7649 u98 98),(R u90 Z1265 90)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5266 u84 84),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u88 Z2900 88),Z6118,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z580,Z3848,(R Z6989 u70 70),Z580⟩,⟨Z1413,Z4834,Z7774,Z1413⟩,⟨Z2318,Z5647,Z2318,Z2318⟩,⟨Z3074,Z6342,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z751 79),(R Z4100 u76 76),(R Z7197 u108 108),(R u79 Z751 79)⟩,⟨Z1618,(R Z4963 u76 76),Z1618,Z1618⟩,⟨(R u49 Z2521 49),Z5775,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3223,(R (R Z6551 u98 98) u108 108),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,Z6764,(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),Z4470,Z7375,(R u86 Z1053 86)⟩,⟨(R Z1919 u102 102),Z5153,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6022,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3644,(R Z6899 u70 70),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),Z4722,(R Z7688 u98 98),(R u90 Z1324 90)⟩,⟨(R u106 Z2112 106),(R Z5303 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2952 113),Z6164,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3876,(R Z7013 u70 70),(R u79 Z648 79)⟩,⟨Z1471,Z4862,Z1471,Z1471⟩,⟨Z2345,Z5683,Z2345,Z2345⟩,⟨Z3112,Z6438,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z768 15),Z4138,Z7237,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5001 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z5825,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3244 63),(R Z6584 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3267 63),(R Z6676 u108 108),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),(R Z4194 u84 84),Z7266,(R Z887 u22 22)⟩,⟨Z1812,(R Z5034 u76 76),Z1812,Z1812⟩,⟨Z2594,Z5863,Z2594,Z2594⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3508,(R Z6819 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z4550,(R Z7578 u98 98),(R Z1153 u24 24)⟩,⟨(R u38 Z1942 38),Z5190,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u86 Z2794 86),(R (R Z6062 u70 70) u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z481 u42 42),Z3738,(R Z6924 u70 70),(R Z481 u42 42)⟩,⟨Z1350,Z4753,Z7728,Z1350⟩,⟨Z2211,Z5472,Z2211,Z2211⟩,⟨(R u90 Z3004 90),Z6218,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z696,Z4006,(R Z7058 u98 98),Z696⟩,⟨(R u90 Z1527 90),Z4900,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u106 Z2387 106),Z5716,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3163 127),Z6483,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3299 127),(R Z6715 u70 70),Z35⟩,⟨Z960,(R Z4246 u84 84),Z7304,Z960⟩,⟨(R u40 Z1829 40),(R Z5062 u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2658,Z5947,Z2658,Z2658⟩⟩,⟨⟨(R Z244 u70 70),Z3560,(R Z6840 u98 98),(R Z244 u70 70)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4628,Z7630,(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2029,(R Z5248 u84 84),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6090 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3797,(R (R Z6972 u70 70) u98 98),(R u15 Z530 15)⟩,⟨Z1390,(R Z4780 u84 84),(R Z7756 u98 98),Z1390⟩,⟨Z2252,Z5607,Z2252,Z2252⟩,⟨Z3042,Z6280,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4054 u76 76) u84 84),Z7173,(R u15 Z734 15)⟩,⟨(R u90 Z1545 90),(R (R Z4925 u76 76) u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5747,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3201,Z6530,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z6748,(R u1 Z89 1)⟩,⟨Z986,Z4428,Z7347,Z986⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5136,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2694,(R Z5992 u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z344 79),Z3616,Z6880,(R u79 Z344 79)⟩,⟨Z1274,Z4696,Z7657,Z1274⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5273 u84 84),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u49 Z2914 49),Z6126,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z588,Z3858,(R (R Z6993 u70 70) u98 98),Z588⟩,⟨(R u90 Z1421 90),Z4838,(R Z7810 u108 108),(R u90 Z1421 90)⟩,⟨Z2327,Z5652,Z2327,Z2327⟩,⟨Z3086,Z6406,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z755 79),(R Z4107 u76 76),Z7218,(R u79 Z755 79)⟩,⟨Z1629,(R Z4981 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z5779,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3227,(R Z6558 u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z139,Z3455,(R Z6774 u108 108),Z139⟩,⟨Z1075,Z4498,Z7396,Z1075⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5166,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2738 113),(R Z6031 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3680,(R Z6905 u70 70),(R u1 Z423 1)⟩,⟨(R u90 Z1328 90),Z4732,(R Z7693 u98 98),(R u90 Z1328 90)⟩,⟨Z2121,(R Z5307 u84 84),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6182,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3880,(R (R Z7027 u70 70) u108 108),(R u79 Z659 79)⟩,⟨Z1492,Z4866,Z1492,Z1492⟩,⟨Z2351,Z5696,Z2351,Z2351⟩,⟨(R Z3120 u108 108),Z6448,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z792 79),Z4150,(R Z7243 u108 108),(R u79 Z792 79)⟩,⟨Z1765,(R Z5007 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z5829,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),Z6596,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3271 63),(R Z6688 u108 108),(R u65 Z22 65)⟩,⟨(R u90 (R u86 Z908 86) 90),(R Z4211 u84 84),Z7270,(R u90 (R u86 Z908 86) 90)⟩,⟨Z1817,(R Z5044 u76 76),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5867,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3521,Z6826,(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),Z4570,Z7586,(R u88 Z1161 88)⟩,⟨(R u40 Z1978 40),(R Z5211 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2814 63),(R Z6068 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3758,(R Z6931 u70 70),(R (R Z485 u26 26) u42 42)⟩,⟨Z1364,Z4758,(R Z7735 u98 98),Z1364⟩,⟨Z2230,Z5506,Z2230,Z2230⟩,⟨(R u106 Z3008 106),Z6227,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z710,Z4026,(R Z7108 u98 98),Z710⟩,⟨(R u90 Z1532 90),(R (R Z4904 u76 76) u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2401,Z5729,Z2401,Z2401⟩,⟨Z3175,Z6490,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z6723 u70 70),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4322,Z7324,(R Z965 u84 84)⟩,⟨Z1833,(R Z5069 u84 84),Z1833,Z1833⟩,⟨Z2666,Z5960,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z309 15),Z3578,(R Z6846 u98 98),(R u15 Z309 15)⟩,⟨Z1247,Z4644,Z7639,Z1247⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5256 u84 84),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u40 Z2862 40),(R Z6095 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z555 79),Z3823,(R Z6979 u70 70),(R u79 Z555 79)⟩,⟨Z1399,Z4801,(R (R Z7760 u98 98) u108 108),Z1399⟩,⟨Z2262,Z5614,Z2262,Z2262⟩,⟨(R u127 Z3051 127),Z6302,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4072 u76 76),Z7180,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4931 u76 76) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5751,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3213,(R Z6538 u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3397,Z6753,(R u1 Z103 1)⟩,⟨(R Z996 u24 24),Z4450,Z7351,(R Z996 u24 24)⟩,⟨Z1885,Z5143,Z1885,Z1885⟩,⟨(R Z2698 u84 84),Z5999,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u40 Z360 40),Z3620,(R Z6884 u70 70),(R u40 Z360 40)⟩,⟨(R u90 Z1316 90),Z4708,(R Z7673 u108 108),(R u90 Z1316 90)⟩,⟨(R u40 Z2050 40),(R Z5286 u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2926 49),(R Z6132 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z618,Z3862,(R (R Z6998 u70 70) u98 98),Z618⟩,⟨(R (R Z1445 u76 76) u84 84),Z4851,(R Z7847 u108 108),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2331,Z5659,Z2331,Z2331⟩,⟨Z3093,Z6414,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z760 15),(R Z4113 u76 76),Z7225,(R u15 Z760 15)⟩,⟨(R u88 Z1649 88),(R Z4989 u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2531 113),Z5783,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R Z6563 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z160,Z3462,Z6778,Z160⟩,⟨(R u86 Z1109 86),Z4508,Z7431,(R u86 Z1109 86)⟩,⟨(R u38 Z1929 38),Z5170,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),(R Z6036 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3704,(R Z6909 u70 70),(R u65 Z437 65)⟩,⟨(R u90 Z1332 90),(R Z4738 u76 76),Z7697,(R u90 Z1332 90)⟩,⟨(R u106 Z2172 106),(R Z5311 u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6190,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z676,Z3886,(R Z7034 u70 70),Z676⟩,⟨Z1496,Z4879,Z1496,Z1496⟩,⟨Z2358,Z5701,Z2358,Z2358⟩,⟨Z3124,(R Z6455 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z811,Z4159,Z7247,Z811⟩,⟨Z1786,(R Z5011 u76 76),Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z5833,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3259 127),(R Z6656 u108 108),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4174,(R Z7253 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,(R Z5018 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2568 113),Z5854,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z165,Z3489,Z6791,Z165⟩,⟨(R u86 (R Z1127 u70 70) 86),Z4534,(R Z7450 u98 98),(R u86 (R Z1127 u70 70) 86)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5181,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u38 Z2767 38),(R Z6050 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3725,(R Z6915 u70 70),(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),(R Z4745 u76 76),Z7708,(R u90 Z1337 90)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5460,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u106 Z2994 106),Z6198,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z688,Z3978,Z7042,Z688⟩,⟨Z1504,Z4891,Z1504,Z1504⟩,⟨(R u106 Z2375 106),Z5706,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3136 63),Z6464,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3292 127),Z6703,(R u65 Z27 65)⟩,⟨Z925,(R Z4232 u84 84),Z7287,Z925⟩,⟨Z1822,(R Z5051 u76 76),Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z5872,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3539,Z6831,(R u1 Z213 1)⟩,⟨Z1181,Z4578,(R Z7595 u98 98),Z1181⟩,⟨Z2015,(R Z5237 u84 84),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6080 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3765,(R Z6960 u70 70),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1375,(R Z4769 u84 84),(R Z7742 u98 98),Z1375⟩,⟨(R Z2240 u108 108),Z5596,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3023 63),Z6248,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4038,(R (R Z7132 u98 98) u108 108),(R Z721 u70 70)⟩,⟨(R u90 Z1538 90),(R Z4913 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5740,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,Z6512,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z6729 u70 70),(R u1 Z44 1)⟩,⟨Z973,Z4354,(R Z7338 u108 108),Z973⟩,⟨Z1838,Z5116,Z1838,Z1838⟩,⟨Z2678,Z5978,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z328 79),Z3593,Z6861,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z4684,(R Z7644 u98 98),(R Z1260 u26 26)⟩,⟨(R u40 Z2039 40),(R Z5263 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2892 88),Z6104,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z576,Z3842,(R Z6984 u70 70),Z576⟩,⟨Z1404,Z4811,(R Z7766 u98 98),Z1404⟩,⟨Z2300,Z5629,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6314,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4084 u76 76),Z7187,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4936 u76 76) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z5765,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3220,(R Z6547 u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,Z6761,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),Z4462,(R Z7359 u98 98),(R Z1048 u22 22)⟩,⟨Z1913,Z5149,Z1913,Z1913⟩,⟨(R u49 Z2713 49),Z6014,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3639,(R Z6890 u70 70),(R (R Z401 u70 70) u104 104)⟩,⟨(R u90 Z1321 90),Z4716,Z7683,(R u90 Z1321 90)⟩,⟨(R Z2107 u42 42),(R Z5300 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6152 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3873,(R Z7010 u70 70),(R u79 Z645 79)⟩,⟨Z1465,Z4857,Z1465,Z1465⟩,⟨Z2342,Z5668,Z2342,Z2342⟩,⟨Z3106,(R Z6432 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z765 15),(R Z4122 u84 84),Z7234,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4996 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z5788,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z6572,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3264,Z6670,(R u1 Z9 1)⟩,⟨Z864,Z4184,Z7257,Z864⟩,⟨Z1808,(R Z5031 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2574 113),Z5858,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z180,Z3496,Z6815,Z180⟩,⟨Z1145,Z4544,(R Z7568 u98 98),Z1145⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5187,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u86 Z2788 86),(R Z6056 u70 70),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z459,Z3732,(R Z6920 u70 70),Z459⟩,⟨Z1341,(R Z4749 u76 76),(R Z7725 u108 108),Z1341⟩,⟨Z2197,Z5467,Z2197,Z2197⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6210,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z693,Z3998,(R Z7048 u108 108),Z693⟩,⟨(R (R Z1522 u22 22) u26 26),Z4895,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u106 Z2381 106),Z5713,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3153 127),(R Z6476 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3296 127),Z6712,(R u65 Z31 65)⟩,⟨Z937,(R Z4240 u84 84),Z7296,Z937⟩,⟨Z1826,(R Z5055 u76 76),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R Z5915 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,Z6837,(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),Z4586,Z7611,(R u88 Z1216 88)⟩,⟨(R Z2025 u104 104),(R Z5245 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6086 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3774,(R (R Z6966 u70 70) u108 108),(R u15 Z518 15)⟩,⟨Z1382,(R Z4776 u84 84),(R Z7746 u98 98),Z1382⟩,⟨Z2249,Z5604,Z2249,Z2249⟩,⟨(R u63 Z3035 63),(R Z6256 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4048,(R Z7165 u108 108),(R u15 Z727 15)⟩,⟨Z1542,(R Z4920 u76 76),Z1542,Z1542⟩,⟨Z2454,Z5744,Z2454,Z2454⟩,⟨Z3198,Z6522,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z6738 u98 98),(R u65 Z69 65)⟩,⟨Z980,Z4366,Z7342,Z980⟩,⟨(R (R Z1867 u98 98) u104 104),Z5130,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2685,Z5988,Z2685,Z2685⟩⟩,⟨⟨(R u79 Z340 79),Z3613,(R Z6876 u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z4690,(R Z7650 u98 98),(R u90 Z1267 90)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5267 u84 84),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u88 Z2903 88),Z6120,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z581,Z3849,(R Z6990 u70 70),Z581⟩,⟨Z1414,Z4835,(R Z7788 u108 108),Z1414⟩,⟨Z2319,Z5648,Z2319,Z2319⟩,⟨Z3079,Z6344,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z752 79),(R Z4104 u76 76),Z7199,(R u79 Z752 79)⟩,⟨Z1619,(R Z4964 u76 76),Z1619,Z1619⟩,⟨(R u49 Z2524 49),Z5776,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,(R (R Z6552 u98 98) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,Z6767,(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),Z4472,(R Z7389 u108 108),(R u86 Z1057 86)⟩,⟨(R Z1920 u102 102),Z5154,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6026,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3647,(R Z6900 u70 70),(R u1 Z414 1)⟩,⟨(R u90 Z1325 90),Z4724,(R Z7689 u98 98),(R u90 Z1325 90)⟩,⟨(R u106 Z2113 106),(R Z5304 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2953 113),Z6168,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3877,(R Z7014 u70 70),(R u79 Z656 79)⟩,⟨Z1473,Z4863,Z1473,Z1473⟩,⟨Z2347,Z5686,Z2347,Z2347⟩,⟨Z3115,Z6442,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z786 79),Z4140,(R Z7238 u98 98),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5002 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z5826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),Z6590,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3268 63),(R Z6679 u108 108),(R u65 Z19 65)⟩,⟨(R Z888 u26 26),(R Z4202 u84 84),(R Z7267 u108 108),(R Z888 u26 26)⟩,⟨Z1813,(R Z5035 u76 76),Z1813,Z1813⟩,⟨(R u49 Z2597 49),Z5864,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3510,Z6820,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),Z4560,Z7579,(R Z1154 u24 24)⟩,⟨(R u38 Z1943 38),Z5191,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u86 Z2797 86),(R (R Z6063 u70 70) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3739,(R (R Z6927 u70 70) u108 108),(R (R Z482 u26 26) u42 42)⟩,⟨Z1356,Z4755,Z7731,Z1356⟩,⟨Z2212,Z5495,Z2212,Z2212⟩,⟨(R u106 Z3005 106),Z6219,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z697,Z4008,(R Z7063 u108 108),Z697⟩,⟨Z1529,Z4901,Z1529,Z1529⟩,⟨Z2390,Z5726,Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z6486,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3300 127),(R Z6719 u70 70),(R u1 Z36 1)⟩,⟨Z961,(R Z4250 u84 84),Z7305,Z961⟩,⟨(R u40 Z1830 40),(R Z5063 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2660,(R Z5954 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u38 Z262 38),Z3572,(R Z6842 u98 98),(R u38 Z262 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4634,(R Z7633 u98 98),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5252 u84 84),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z2852 127),(R Z6091 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3799,(R Z6974 u70 70),(R u15 Z531 15)⟩,⟨Z1392,(R Z4781 u84 84),(R Z7757 u98 98),Z1392⟩,⟨Z2259,Z5609,Z2259,Z2259⟩,⟨(R u127 Z3045 127),Z6287,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4062 u76 76),Z7176,(R u15 Z737 15)⟩,⟨(R u86 Z1546 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5748,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3203,(R Z6534 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z6749,(R u1 Z91 1)⟩,⟨Z990,Z4430,(R Z7348 u108 108),Z990⟩,⟨Z1871,Z5137,Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z5994,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3617,Z6881,(R u79 Z346 79)⟩,⟨Z1280,Z4698,(R Z7662 u108 108),Z1280⟩,⟨(R u40 Z2047 40),(R Z5274 u84 84),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u49 Z2917 49),Z6128,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z589,Z3859,(R (R Z6995 u70 70) u98 98),Z589⟩,⟨(R u90 Z1424 90),Z4839,Z7817,(R u90 Z1424 90)⟩,⟨Z2328,Z5653,Z2328,Z2328⟩,⟨Z3087,(R Z6410 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z757 79),(R Z4108 u76 76),Z7219,(R u79 Z757 79)⟩,⟨(R Z1630 u24 24),(R Z4986 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),Z5780,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3228,(R Z6559 u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z6775,Z141⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4500,Z7412,(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5167,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2739 113),(R Z6032 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3686,(R Z6906 u70 70),(R u1 Z424 1)⟩,⟨(R u90 Z1329 90),(R Z4733 u76 76),(R Z7694 u98 98),(R u90 Z1329 90)⟩,⟨Z2135,(R Z5308 u84 84),Z2135,Z2135⟩,⟨Z2961,Z6184,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z660 79),Z3881,(R (R Z7029 u70 70) u108 108),(R u79 Z660 79)⟩,⟨Z1493,Z4867,Z1493,Z1493⟩,⟨Z2352,Z5697,Z2352,Z2352⟩,⟨(R Z3121 u108 108),Z6450,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z793 79),Z4152,Z7244,(R u79 Z793 79)⟩,⟨Z1770,(R Z5008 u76 76),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z5830,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3251 127),Z6600,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3272 63),Z6690,(R u65 Z23 65)⟩,⟨Z917,(R Z4214 u84 84),(R Z7283 u108 108),Z917⟩,⟨Z1818,(R Z5045 u76 76),Z1818,Z1818⟩,⟨(R u113 Z2621 113),Z5868,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,Z6827,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z4572,(R Z7588 u98 98),(R u88 Z1162 88)⟩,⟨(R u40 Z1983 40),(R Z5220 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2815 63),(R Z6070 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3759,(R Z6935 u70 70),(R u90 Z491 90)⟩,⟨Z1366,Z4760,(R (R Z7736 u98 98) u108 108),Z1366⟩,⟨Z2235,Z5507,Z2235,Z2235⟩,⟨(R u90 Z3009 90),Z6230,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z716,Z4028,(R Z7118 u98 98),Z716⟩,⟨(R u90 Z1533 90),(R Z4908 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5730,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,Z6492,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R Z6725 u70 70),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4326,Z7330,(R Z966 u84 84)⟩,⟨Z1834,(R Z5070 u84 84),Z1834,Z1834⟩,⟨Z2667,Z5962,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z315 15),Z3579,(R Z6847 u98 98),(R u15 Z315 15)⟩,⟨Z1248,Z4676,Z7640,Z1248⟩,⟨(R u40 Z2035 40),(R Z5257 u84 84),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2871 40),(R Z6096 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3826,(R Z6980 u70 70),(R u79 Z556 79)⟩,⟨Z1400,Z4802,(R (R Z7761 u98 98) u108 108),Z1400⟩,⟨(R Z2263 u42 42),Z5615,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3056 127),Z6304,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4074 u76 76),(R Z7183 u108 108),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4932 u76 76) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z5752,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R Z6539 u98 98),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,(R Z6754 u98 98),(R u1 Z104 1)⟩,⟨Z1023,Z4454,Z7352,Z1023⟩,⟨Z1886,Z5144,Z1886,Z1886⟩,⟨(R Z2699 u84 84),Z6006,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u40 Z366 40),Z3632,(R Z6885 u70 70),(R u40 Z366 40)⟩,⟨(R u90 Z1317 90),Z4710,(R Z7679 u108 108),(R u90 Z1317 90)⟩,⟨Z2083,(R Z5288 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2927 49),Z6140,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z619 15),Z3863,(R (R Z6999 u70 70) u98 98),(R u15 Z619 15)⟩,⟨Z1447,Z4853,Z7851,Z1447⟩,⟨Z2338,Z5660,Z2338,Z2338⟩,⟨Z3094,Z6416,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z761 15),(R Z4114 u76 76),Z7226,(R u15 Z761 15)⟩,⟨(R u88 Z1650 88),(R Z4990 u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2532 113),Z5784,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R Z6564 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z161,Z3463,Z6782,Z161⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4510,(R Z7434 u98 98),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u38 Z1930 38),Z5171,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2750,(R Z6038 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R Z6911 u70 70),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R Z4739 u76 76),(R Z7700 u108 108),(R u90 Z1333 90)⟩,⟨(R u106 Z2181 106),(R Z5312 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6192,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z679,Z3915,(R Z7035 u70 70),Z679⟩,⟨Z1497,Z4880,Z1497,Z1497⟩,⟨(R u38 Z2362 38),Z5702,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3125 63),(R Z6456 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4166,(R Z7248 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,(R Z5013 u76 76),Z1788,Z1788⟩,⟨(R u49 Z2548 49),Z5834,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3255 127),Z6620,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3260 127),Z6662,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4176,(R Z7254 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5019 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z5855,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z166,Z3491,Z6792,Z166⟩,⟨Z1129,Z4538,(R Z7451 u98 98),Z1129⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5183,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2775 u22 22),(R Z6052 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3726,(R Z6916 u70 70),(R u65 Z450 65)⟩,⟨(R u90 Z1338 90),(R Z4746 u76 76),Z7710,(R u90 Z1338 90)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5461,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u90 Z2995 90),Z6200,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z689,(R Z3982 u84 84),(R Z7043 u98 98),Z689⟩,⟨Z1510,Z4892,Z1510,Z1510⟩,⟨Z2377,Z5707,Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z6472,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3293 127),Z6704,(R u65 Z28 65)⟩,⟨Z934,(R Z4234 u84 84),Z7288,Z934⟩,⟨(R u40 Z1823 40),(R Z5052 u76 76),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2633 113),(R Z5879 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z218,Z3540,(R Z6834 u108 108),Z218⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4579,(R Z7596 u98 98),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2016,(R Z5239 u84 84),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6082 u70 70) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,Z3767,(R (R Z6961 u70 70) u98 98),Z512⟩,⟨Z1376,(R Z4772 u84 84),(R (R Z7743 u98 98) u108 108),Z1376⟩,⟨Z2241,Z5597,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6252,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4042,(R Z7134 u98 98),(R Z722 u70 70)⟩,⟨(R u90 Z1539 90),(R Z4915 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5741,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,(R Z6514 u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3342,(R Z6730 u70 70),(R u1 Z45 1)⟩,⟨Z974,Z4356,Z7339,Z974⟩,⟨Z1854,Z5123,Z1854,Z1854⟩,⟨Z2679,Z5982,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z331 79),Z3595,Z6872,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z4685,(R (R Z7647 u98 98) u108 108),(R u90 Z1262 90)⟩,⟨(R u40 Z2040 40),(R Z5264 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2896,Z6108,Z2896,Z2896⟩⟩,⟨⟨Z577,Z3843,(R Z6986 u70 70),Z577⟩,⟨Z1411,Z4812,(R Z7767 u98 98),Z1411⟩,⟨Z2316,Z5639,Z2316,Z2316⟩,⟨Z3068,(R Z6330 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z749 79),(R Z4092 u76 76),Z7191,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4955 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z5767,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3221,(R Z6548 u98 98),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,Z6762,(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z4464,(R Z7360 u98 98),(R u86 Z1051 86)⟩,⟨Z1917,Z5151,Z1917,Z1917⟩,⟨(R u49 Z2718 49),Z6016,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z406,Z3641,(R (R Z6891 u70 70) u98 98),Z406⟩,⟨(R u90 Z1322 90),Z4718,Z7685,(R u90 Z1322 90)⟩,⟨(R Z2108 u42 42),(R Z5301 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2946 113),Z6155,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3874,(R (R Z7011 u70 70) u108 108),(R u79 Z646 79)⟩,⟨Z1469,Z4858,Z1469,Z1469⟩,⟨Z2343,Z5669,Z2343,Z2343⟩,⟨Z3108,Z6434,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z766 15),(R Z4123 u84 84),Z7235,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z5823,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3242 63),Z6580,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3265 63),Z6672,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4186,Z7259,(R (R Z885 u22 22) u26 26)⟩,⟨Z1809,(R Z5032 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z5859,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3498,Z6816,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),Z4546,Z7570,(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5188,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2790,(R Z6058 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z470,Z3735,(R Z6921 u70 70),Z470⟩,⟨Z1343,(R Z4750 u76 76),(R Z7726 u108 108),Z1343⟩,⟨Z2198,Z5469,Z2198,Z2198⟩,⟨Z3002,Z6212,Z3002,Z3002⟩⟩,⟨⟨Z694,Z4000,Z7050,Z694⟩,⟨(R (R Z1525 u22 22) u26 26),Z4898,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2384,Z5714,Z2384,Z2384⟩,⟨(R u127 Z3154 127),Z6479,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3297 127),(R Z6713 u70 70),(R u65 Z32 65)⟩,⟨Z941,(R Z4242 u84 84),(R Z7297 u98 98),Z941⟩,⟨Z1827,(R Z5056 u76 76),Z1827,Z1827⟩,⟨Z2645,Z5930,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3557,Z6838,(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),Z4588,(R Z7625 u108 108),(R u88 Z1218 88)⟩,⟨(R Z2027 u104 104),(R Z5246 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6087 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3793,(R Z6969 u70 70),(R u15 Z519 15)⟩,⟨Z1388,(R Z4778 u84 84),(R Z7747 u98 98),Z1388⟩,⟨Z2250,Z5605,Z2250,Z2250⟩,⟨(R u63 Z3036 63),Z6272,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4050 u76 76),Z7168,(R u15 Z730 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z4922 u76 76) u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u40 Z2465 40),Z5745,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3199,Z6526,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3359,Z6744,(R (R Z87 u70 70) u98 98)⟩,⟨Z984,Z4422,(R Z7343 u98 98),Z984⟩,⟨(R (R Z1868 u98 98) u108 108),Z5134,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2687,(R Z5990 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z341 79),Z3614,Z6878,(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z4692,(R Z7651 u98 98),(R u90 Z1268 90)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5269 u84 84),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z2906 u104 104),Z6122,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z585,Z3854,(R Z6991 u70 70),Z585⟩,⟨(R Z1415 u26 26),Z4836,Z7806,(R Z1415 u26 26)⟩,⟨Z2321,Z5650,Z2321,Z2321⟩,⟨Z3083,Z6402,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z753 79),(R Z4105 u76 76),Z7215,(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),(R Z4979 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),Z5777,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3225,(R Z6555 u98 98),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z6768,(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),Z4490,Z7392,(R u86 Z1058 86)⟩,⟨(R Z1922 u102 102),Z5155,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6028,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3649,(R Z6901 u70 70),(R u1 Z415 1)⟩,⟨(R u90 Z1326 90),Z4726,(R Z7691 u98 98),(R u90 Z1326 90)⟩,⟨(R u106 Z2115 106),(R Z5305 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2955 113),Z6172,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3878,(R Z7015 u70 70),(R u79 Z657 79)⟩,⟨Z1490,Z4864,Z1490,Z1490⟩,⟨Z2348,Z5694,Z2348,Z2348⟩,⟨(R Z3118 u108 108),Z6444,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z787 79),Z4142,Z7240,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z5827,Z2541,Z2541⟩,⟨(R u127 Z3248 127),Z6591,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3269 63),(R Z6683 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4206 u84 84),Z7268,(R (R Z889 u22 22) u26 26)⟩,⟨Z1814,(R Z5042 u76 76),Z1814,Z1814⟩,⟨(R u49 Z2598 49),Z5865,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3512,(R Z6824 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z4565,(R Z7583 u108 108),(R u88 Z1156 88)⟩,⟨(R u38 Z1944 38),Z5192,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2800 u102 102),(R (R Z6064 u70 70) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3741,(R Z6929 u70 70),(R (R Z483 u26 26) u42 42)⟩,⟨Z1357,Z4756,Z7732,Z1357⟩,⟨Z2214,Z5499,Z2214,Z2214⟩,⟨(R u90 Z3006 90),Z6222,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z704,Z4012,Z7065,Z704⟩,⟨Z1530,Z4902,Z1530,Z1530⟩,⟨(R u106 Z2393 106),Z5727,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3165 127),Z6487,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3316,(R Z6720 u70 70),(R u1 Z37 1)⟩,⟨Z962,(R Z4251 u84 84),Z7321,Z962⟩,⟨(R u40 Z1831 40),(R Z5067 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2664,(R Z5956 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z268 u22 22),Z3575,(R (R Z6843 u98 98) u108 108),(R Z268 u22 22)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4636,Z7635,(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5254 u84 84),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2855,(R Z6092 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z550 79),Z3800,(R (R Z6977 u70 70) u108 108),(R u79 Z550 79)⟩,⟨Z1393,(R Z4782 u84 84),(R Z7758 u98 98),Z1393⟩,⟨Z2260,Z5611,Z2260,Z2260⟩,⟨(R u127 Z3049 127),Z6288,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4064 u76 76),Z7177,(R u15 Z741 15)⟩,⟨Z1553,(R (R Z4927 u76 76) u84 84),Z1553,Z1553⟩,⟨(R Z2503 u108 108),Z5749,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3208,(R Z6535 u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,Z6751,(R u1 Z92 1)⟩,⟨(R Z992 u24 24),Z4432,Z7349,(R Z992 u24 24)⟩,⟨(R u38 Z1873 38),Z5138,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2696 u84 84),Z5996,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z353,Z3618,Z6882,Z353⟩,⟨Z1287,Z4704,Z7663,Z1287⟩,⟨(R u40 Z2048 40),(R Z5275 u84 84),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2920 49),(R Z6130 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z590,Z3860,(R (R (R Z6996 u70 70) u98 98) u108 108),Z590⟩,⟨Z1427,Z4848,(R Z7844 u108 108),Z1427⟩,⟨Z2329,Z5655,Z2329,Z2329⟩,⟨Z3088,(R Z6411 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z758,(R Z4110 u76 76),Z7221,Z758⟩,⟨(R Z1631 u24 24),(R Z4987 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),Z5781,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3229,(R Z6560 u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z6776,Z158⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4502,Z7423,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5168,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2743 113),(R Z6034 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3697,(R (R Z6907 u70 70) u98 98),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),(R (R Z4734 u76 76) u84 84),(R Z7695 u98 98),(R u90 Z1330 90)⟩,⟨(R u106 Z2168 106),(R Z5309 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2965,Z6186,Z2965,Z2965⟩⟩,⟨⟨Z669,Z3884,(R (R Z7030 u70 70) u108 108),Z669⟩,⟨Z1494,Z4877,Z1494,Z1494⟩,⟨(R u38 Z2356 38),Z5698,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3122 u108 108),Z6452,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z794 79),Z4157,Z7245,(R u79 Z794 79)⟩,⟨Z1783,(R Z5009 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z5831,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),Z6616,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3273 63),Z6695,(R u65 Z24 65)⟩,⟨Z922,(R Z4216 u84 84),(R Z7284 u108 108),Z922⟩,⟨(R u40 Z1819 40),(R Z5046 u76 76),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2622 113),Z5869,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3524,Z6828,(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),Z4574,(R Z7591 u98 98),(R u88 Z1165 88)⟩,⟨Z1989,(R Z5221 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2820 63),(R Z6072 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z3762,(R (R Z6941 u70 70) u108 108),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1369,Z4762,(R Z7738 u98 98),Z1369⟩,⟨(R Z2236 u108 108),Z5587,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6232,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R Z718 u70 70),Z4030,Z7126,(R Z718 u70 70)⟩,⟨(R u86 Z1534 86),(R Z4909 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5731,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,(R Z6494 u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z6726 u70 70) u108 108),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4332,Z7331,(R Z967 u84 84)⟩,⟨(R u40 Z1835 40),(R Z5071 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,Z5964,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z317 15),Z3585,(R Z6851 u108 108),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),Z4678,Z7641,(R Z1256 u26 26)⟩,⟨(R u40 Z2036 40),(R Z5258 u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2881 u24 24),(R Z6098 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R Z6981 u70 70),(R u79 Z557 79)⟩,⟨Z1401,Z4807,(R (R Z7762 u98 98) u108 108),Z1401⟩,⟨(R Z2266 u42 42),Z5616,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3057 127),Z6307,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4078 u76 76),Z7184,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4933 u76 76) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z5762,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,(R Z6540 u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z113,Z3413,Z6755,Z113⟩,⟨Z1037,Z4456,(R Z7354 u98 98),Z1037⟩,⟨Z1897,Z5145,Z1897,Z1897⟩,⟨Z2700,Z6008,Z2700,Z2700⟩⟩,⟨⟨(R Z374 u24 24),Z3633,(R Z6886 u70 70),(R Z374 u24 24)⟩,⟨(R u90 Z1318 90),Z4712,(R Z7680 u108 108),(R u90 Z1318 90)⟩,⟨Z2102,(R Z5289 u84 84),Z2102,Z2102⟩,⟨(R u49 Z2930 49),Z6148,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3864,(R (R Z7000 u70 70) u98 98),(R u15 Z621 15)⟩,⟨Z1452,Z4854,Z7852,Z1452⟩,⟨Z2339,Z5661,Z2339,Z2339⟩,⟨Z3096,Z6426,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z762 15),(R Z4116 u76 76),Z7227,(R u15 Z762 15)⟩,⟨Z1655,(R Z4991 u76 76),Z1655,Z1655⟩,⟨(R u113 Z2533 113),Z5785,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R Z6566 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z162,Z3465,(R Z6783 u98 98),Z162⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4522,Z7441,(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u38 Z1931 38),Z5178,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2753,(R Z6040 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R (R Z6912 u70 70) u108 108),(R u65 Z441 65)⟩,⟨(R u90 Z1334 90),(R Z4740 u76 76),Z7702,(R u90 Z1334 90)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5431,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6194 u98 98),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z681,Z3923,(R Z7036 u70 70),Z681⟩,⟨Z1499,Z4881,Z1499,Z1499⟩,⟨(R u38 Z2363 38),Z5703,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3126 63),Z6458,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4168,(R Z7249 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,(R Z5015 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z5835,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3256 127),Z6622,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3261 127),Z6663,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4178,(R Z7255 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,(R Z5020 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2571 113),Z5856,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z167,Z3493,(R Z6808 u98 98),Z167⟩,⟨Z1141,Z4540,(R Z7481 u108 108),Z1141⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5184,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2781,(R Z6054 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z3729,(R Z6917 u70 70),(R u65 Z452 65)⟩,⟨(R u90 Z1339 90),(R Z4747 u76 76),Z7720,(R u90 Z1339 90)⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨(R u106 Z2997 106),Z6202,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z690,Z3990,Z7044,Z690⟩,⟨Z1516,Z4893,Z1516,Z1516⟩,⟨Z2378,Z5709,Z2378,Z2378⟩,⟨(R u127 Z3151 127),(R Z6474 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3294 127),Z6706,(R u65 Z29 65)⟩,⟨Z935,(R Z4236 u84 84),Z7290,Z935⟩,⟨(R u40 Z1824 40),(R Z5053 u76 76),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2634 113),Z5890,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,Z6835,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4580,Z7597,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2019,(R Z5243 u84 84),Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R Z6083 u70 70) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3771,(R Z6962 u70 70),(R u15 Z513 15)⟩,⟨Z1377,(R Z4773 u84 84),(R Z7744 u98 98),Z1377⟩,⟨Z2247,Z5598,Z2247,Z2247⟩,⟨(R u63 Z3025 63),(R Z6254 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4044,(R Z7135 u98 98),(R Z723 u70 70)⟩,⟨(R u86 Z1540 86),(R Z4917 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5742,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,(R Z6516 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z6731,(R u65 Z63 65)⟩,⟨Z978,Z4358,Z7340,Z978⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5127,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2681,Z5984,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z334 79),Z3598,(R Z6874 u108 108),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z4686,(R Z7648 u98 98),(R u90 Z1264 90)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5265 u84 84),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u88 Z2898 88),Z6110,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z579,Z3847,(R (R Z6987 u70 70) u108 108),Z579⟩,⟨Z1412,Z4827,(R Z7768 u98 98),Z1412⟩,⟨Z2317,Z5643,Z2317,Z2317⟩,⟨Z3071,Z6338,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z750 79),(R Z4098 u76 76),(R Z7192 u98 98),(R u79 Z750 79)⟩,⟨Z1606,(R Z4956 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z5774,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3222,(R (R Z6550 u98 98) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z6763,(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),Z4466,(R Z7361 u98 98),(R u86 Z1052 86)⟩,⟨(R Z1918 u102 102),Z5152,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6018,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3642,(R (R Z6896 u70 70) u108 108),(R u1 Z408 1)⟩,⟨(R u90 Z1323 90),Z4720,Z7686,(R u90 Z1323 90)⟩,⟨(R u106 Z2110 106),(R Z5302 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2947 113),Z6158,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3875,(R Z7012 u70 70),(R u79 Z647 79)⟩,⟨Z1470,Z4860,Z1470,Z1470⟩,⟨Z2344,Z5671,Z2344,Z2344⟩,⟨Z3110,Z6435,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z767 15),Z4130,Z7236,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z5824,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3243 63),(R Z6583 u108 108),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z3266 63),(R Z6674 u108 108),(R u1 Z16 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4188,(R Z7260 u108 108),(R (R Z886 u22 22) u26 26)⟩,⟨Z1810,(R Z5033 u76 76),Z1810,Z1810⟩,⟨(R Z2593 u98 98),Z5860,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z190 u84 84),Z3506,Z6818,(R Z190 u84 84)⟩,⟨(R Z1151 u24 24),Z4548,Z7575,(R Z1151 u24 24)⟩,⟨(R u38 Z1941 38),Z5189,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2792 86),(R Z6060 u70 70),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z480 u26 26),Z3737,(R (R Z6922 u70 70) u98 98),(R Z480 u26 26)⟩,⟨Z1349,(R Z4751 u84 84),Z7727,Z1349⟩,⟨Z2209,Z5470,Z2209,Z2209⟩,⟨(R u106 Z3003 106),(R Z6216 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z695,Z4002,Z7051,Z695⟩,⟨(R (R Z1526 u22 22) u26 26),Z4899,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u106 Z2386 106),Z5715,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3162 127),Z6482,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3298 127),(R Z6714 u70 70),(R u65 Z34 65)⟩,⟨Z943,(R Z4244 u84 84),Z7299,Z943⟩,⟨Z1828,(R Z5061 u84 84),Z1828,Z1828⟩,⟨Z2647,Z5943,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3559,(R Z6839 u98 98),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4626,Z7628,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5247 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6088 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3794,(R Z6970 u70 70),(R u15 Z524 15)⟩,⟨Z1389,(R Z4779 u84 84),(R (R Z7754 u98 98) u108 108),Z1389⟩,⟨Z2251,Z5606,Z2251,Z2251⟩,⟨(R u63 Z3037 63),(R Z6276 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4052 u76 76),Z7170,(R u15 Z732 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z4924 u76 76) u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2477,Z5746,Z2477,Z2477⟩,⟨Z3200,Z6527,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3370,Z6745,Z88⟩,⟨Z985,Z4426,Z7345,Z985⟩,⟨(R (R Z1869 u104 104) u108 108),Z5135,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,(R Z5991 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z343 79),Z3615,Z6879,(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z4694,(R Z7655 u108 108),(R u90 Z1271 90)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5271 u84 84),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2912,Z6124,Z2912,Z2912⟩⟩,⟨⟨Z586,Z3855,(R (R Z6992 u70 70) u98 98),Z586⟩,⟨(R Z1416 u26 26),Z4837,(R Z7809 u108 108),(R Z1416 u26 26)⟩,⟨Z2326,Z5651,Z2326,Z2326⟩,⟨Z3085,Z6404,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z754 79),(R Z4106 u76 76),(R Z7217 u98 98),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R Z4980 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),Z5778,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3226,(R Z6556 u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R Z6769 u98 98),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),Z4492,Z7395,(R u86 Z1059 86)⟩,⟨Z1923,Z5156,Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R Z6030 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3661,(R Z6904 u70 70),(R u1 Z420 1)⟩,⟨(R u90 Z1327 90),Z4730,(R (R Z7692 u98 98) u108 108),(R u90 Z1327 90)⟩,⟨(R u106 Z2116 106),(R Z5306 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2956 113),Z6174,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3879,(R Z7025 u70 70),(R u79 Z658 79)⟩,⟨Z1491,Z4865,Z1491,Z1491⟩,⟨(R u38 Z2350 38),Z5695,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3119,Z6446,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z788 79),Z4146,Z7242,(R u79 Z788 79)⟩,⟨(R Z1736 u42 42),(R Z5006 u76 76),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2542 49),Z5828,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),Z6594,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3270 63),(R Z6684 u108 108),(R u65 Z21 65)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z4210 u84 84),Z7269,(R u90 (R u86 Z907 86) 90)⟩,⟨Z1815,(R Z5043 u76 76),Z1815,Z1815⟩,⟨(R u49 Z2609 49),Z5866,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z194,Z3517,Z6825,Z194⟩,⟨(R u88 Z1159 88),Z4568,Z7585,(R u88 Z1159 88)⟩,⟨Z1977,(R Z5210 u84 84),Z1977,Z1977⟩,⟨Z2806,(R Z6066 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3756,(R Z6930 u70 70),(R (R Z484 u26 26) u42 42)⟩,⟨Z1362,Z4757,(R Z7733 u98 98),Z1362⟩,⟨Z2229,Z5503,Z2229,Z2229⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6226,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z707,Z4018,(R Z7097 u98 98),Z707⟩,⟨(R u90 (R u86 Z1531 86) 90),Z4903,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2398 u102 102),Z5728,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3166 127),Z6488,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z6721 u70 70) u98 98),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4318,(R Z7322 u98 98),(R Z964 u84 84)⟩,⟨Z1832,(R Z5068 u84 84),Z1832,Z1832⟩,⟨Z2665,Z5958,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z308 15),Z3577,(R Z6845 u98 98),(R u15 Z308 15)⟩,⟨Z1235,Z4638,(R Z7638 u108 108),Z1235⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5255 u84 84),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2859,(R Z6094 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z551 79),Z3813,(R Z6978 u70 70),(R u79 Z551 79)⟩,⟨Z1394,(R Z4783 u84 84),(R (R Z7759 u98 98) u108 108),Z1394⟩,⟨Z2261,Z5613,Z2261,Z2261⟩,⟨(R u127 Z3050 127),Z6292,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4070 u76 76),(R Z7178 u98 98),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4929 u76 76) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2504 u104 104),Z5750,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3211,(R Z6536 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,Z6752,(R u1 Z102 1)⟩,⟨(R Z995 u24 24),Z4448,Z7350,(R Z995 u24 24)⟩,⟨(R u38 Z1880 38),Z5140,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2697 u84 84),Z5998,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z354,Z3619,Z6883,Z354⟩,⟨(R u90 Z1315 90),Z4706,Z7665,(R u90 Z1315 90)⟩,⟨(R u40 Z2049 40),(R Z5276 u84 84),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u49 Z2921 49),(R Z6131 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z591,Z3861,(R (R Z6997 u70 70) u98 98),Z591⟩,⟨(R u90 Z1433 90),Z4849,(R Z7846 u108 108),(R u90 Z1433 90)⟩,⟨Z2330,Z5658,Z2330,Z2330⟩,⟨Z3091,(R Z6412 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z759 15),(R Z4112 u76 76),(R Z7222 u108 108),(R u15 Z759 15)⟩,⟨(R u88 Z1643 88),(R Z4988 u76 76),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2530 113),Z5782,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R Z6562 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z159,Z3460,Z6777,Z159⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4506,(R Z7424 u98 98),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5169,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2744 113),(R Z6035 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3703,(R Z6908 u70 70),(R u65 Z434 65)⟩,⟨(R u90 Z1331 90),(R Z4736 u76 76),(R Z7696 u98 98),(R u90 Z1331 90)⟩,⟨(R u106 Z2169 106),(R Z5310 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2966,Z6188,Z2966,Z2966⟩⟩,⟨⟨Z671,Z3885,(R Z7032 u70 70),Z671⟩,⟨Z1495,Z4878,Z1495,Z1495⟩,⟨(R u38 Z2357 38),Z5700,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3123 u108 108),(R Z6454 u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z810 u76 76),Z4158,Z7246,(R Z810 u76 76)⟩,⟨Z1785,(R Z5010 u76 76),Z1785,Z1785⟩,⟨(R u49 Z2546 49),Z5832,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z6618,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z6696,(R u65 Z25 65)⟩,⟨Z923,(R Z4224 u84 84),(R Z7285 u108 108),Z923⟩,⟨Z1820,(R Z5047 u76 76),Z1820,Z1820⟩,⟨(R u113 Z2623 113),Z5870,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3525,(R Z6829 u98 98),(R u1 Z206 1)⟩,⟨Z1167,Z4576,(R (R Z7592 u98 98) u108 108),Z1167⟩,⟨Z1990,(R Z5235 u84 84),Z1990,Z1990⟩,⟨(R u63 Z2821 63),(R Z6078 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3763,(R Z6944 u70 70),(R u90 Z502 90)⟩,⟨Z1370,Z4766,(R Z7739 u98 98),Z1370⟩,⟨(R Z2237 u108 108),Z5588,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6243,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R Z719 u70 70),Z4034,(R Z7128 u98 98),(R Z719 u70 70)⟩,⟨(R u86 Z1535 86),(R Z4910 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,(R Z6496 u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R Z6727 u70 70),(R u1 Z42 1)⟩,⟨Z969,Z4346,Z7332,Z969⟩,⟨(R u40 Z1836 40),(R Z5072 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2670,Z5968,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z318 15),Z3589,Z6853,(R u15 Z318 15)⟩,⟨(R Z1257 u26 26),Z4680,Z7642,(R Z1257 u26 26)⟩,⟨(R u40 Z2037 40),(R Z5260 u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2886,(R Z6099 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R Z562 u76 76),Z3830,(R (R Z6982 u70 70) u98 98),(R Z562 u76 76)⟩,⟨Z1402,Z4809,(R Z7763 u98 98),Z1402⟩,⟨(R Z2268 u42 42),Z5627,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6310 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4080 u76 76),Z7185,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4934 u76 76) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z5763,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3217,(R Z6545 u98 98),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R Z6759 u108 108),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),Z4458,(R (R Z7357 u98 98) u108 108),(R Z1044 u22 22)⟩,⟨Z1911,Z5146,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6011 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3635,(R Z6888 u70 70),(R u88 Z385 88)⟩,⟨(R u90 Z1319 90),Z4714,(R Z7681 u108 108),(R u90 Z1319 90)⟩,⟨(R Z2104 u42 42),(R Z5290 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6150 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3866,(R Z7001 u70 70),(R u15 Z622 15)⟩,⟨Z1455,Z4855,Z1455,Z1455⟩,⟨Z2340,Z5662,Z2340,Z2340⟩,⟨Z3099,Z6428,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z763 15),(R Z4118 u76 76),(R Z7228 u98 98),(R u15 Z763 15)⟩,⟨Z1659,(R Z4992 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z5786,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z6567 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z163,Z3467,(R Z6788 u108 108),Z163⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4524,Z7443,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u38 Z1933 38),Z5179,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2761 38),(R Z6042 u70 70),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R Z6913 u70 70),(R u65 Z446 65)⟩,⟨(R u90 Z1335 90),(R Z4741 u76 76),Z7706,(R u90 Z1335 90)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5443,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6195 u98 98),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z682,(R Z3974 u76 76),Z7037,Z682⟩,⟨Z1500,Z4889,Z1500,Z1500⟩,⟨Z2364,Z5704,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6460,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4170,(R Z7251 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,(R Z5016 u76 76),Z1796,Z1796⟩,⟨(R u49 Z2550 49),Z5836,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3257 127),Z6623,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37368 ok37368)
