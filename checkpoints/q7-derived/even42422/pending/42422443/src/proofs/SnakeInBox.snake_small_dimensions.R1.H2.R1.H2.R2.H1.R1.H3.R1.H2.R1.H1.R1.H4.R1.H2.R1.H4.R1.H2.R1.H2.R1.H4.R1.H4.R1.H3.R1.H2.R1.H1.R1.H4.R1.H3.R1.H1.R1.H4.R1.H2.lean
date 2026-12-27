import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s29654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 1843361) (lf 10201169944) (lf 1843361) (lf 1843361)) (node (lf 8043744303020015894674) (lf 8265123247394833252438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 990868890010042380) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 1116985074618040360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8191345281055680184474) (lf 1004413778584485924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 6789149506826970382372) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 138546787221548) (lf 135801968418983) (lf 135801968418983)) (node (lf 942115) (lf 1062972121699680338) (lf 942115) (lf 942115)) (node (lf 3285391) (lf 1062942977796407338) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 8855121781696298680336) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 14362001484) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 129749620391944) (lf 16846250155) (lf 16846250155)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 125355601207458) (lf 8855401009271242670104) (lf 125355601207458) (lf 125355601207458)) (node (lf 14832804051) (lf 122605478772744) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863572) (lf 6272631656766815633428) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86321394720907) (lf 927833893154439208) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234853) (lf 123156577386536) (lf 7315234853) (lf 7315234853)) (node (lf 68725987057749) (lf 122606687420454) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 8707691955289546227748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 117108525670533) (lf 963877535123947578) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622809) (lf 1135026961187029036) (lf 16711622809) (lf 16711622809)) (node (lf 1597603) (lf 990868890009567240) (lf 1597603) (lf 1597603)) (node (lf 3277077) (lf 8707809059874974351416) (lf 3277077) (lf 3277077))) (node (node (lf 10478164982626875818004) (lf 954842291477250064) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132458688581) (lf 131955623329876) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 666609715228344332) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293515))) (node (node (node (lf 4630683653) (lf 878294295977984016) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 7822203199355556839452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12618104422856248573974) (lf 1004392886252634124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 8707628896098669903892) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 119859854393388) (lf 11745239183) (lf 11745239183)) (node (lf 3154485289) (lf 11677319212) (lf 3154485289) (lf 3154485289)) (node (lf 139103322218709) (lf 1004423675128807474) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007727) (lf 9003001990056021557284) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 131954482479180) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 138550143057966) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134156258156708) (lf 801730896981164040) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178789) (lf 990907372917112900) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 131951059927056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339913230) (lf 1008906378532192310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 738667311682322444) (lf 16040943823) (lf 16040943823)) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 756694357796782104) (lf 13745036271623) (lf 13745036271623)) (node (lf 2751766537) (lf 8855392004271011168284) (lf 2751766537) (lf 2751766537)) (node (lf 1117015867253227672) (lf 1004400583371014164) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303956283577) (lf 1098959680724041748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715085) (lf 1080971124630487086) (lf 10805715085) (lf 10805715085)) (node (lf 133603213631667) (lf 16643981356) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 14966128708) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 9003001991155533185062) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 1080981571400237142) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 9150666020136072118318) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 1062940778772611080) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178801) (lf 9002956974950468698186) (lf 3178801) (lf 3178801))) (node (node (lf 1826967) (lf 6862945483724127797272) (lf 1826967) (lf 1826967)) (node (lf 50033618231379) (lf 1008923970718318668) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 8707664920497642422284) (lf 1990771) (lf 1990771)) (lf 3473761)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 8117477196528920117260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 129205167055019) (lf 783718699239850024) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810525) (lf 90166933577764) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 6789167521225479897124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1117005965339246636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 1098999263142838335) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1062947375842918450) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 8855139796094808195088) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 16643981388) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792478765) (lf 990907372917112840) (lf 68726792478765) (lf 68726792478765)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 121510330785941) (lf 122607894986760) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8117306064141126238228) (lf 2023543) (lf 2023543))) (node (node (lf 79174300680324) (lf 1080956280485314600) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 8855256902879259574312) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 122606955561002) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599021) (lf 990882084149559332) (lf 16980599021) (lf 16980599021))) (node (node (lf 954846693886673028) (lf 113262784528460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 67623924949035) (lf 1117024657037197356) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 738671705165299720) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 9003002001051137835064) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 1116971880478507024) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132458688525) (lf 131955757547606) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 8117234002149041668108) (lf 138554573168868) (lf 138554573168868)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 10469605404) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951382) (lf 122604942295052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 7453313349478921994260) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 131948912074796) (lf 13892968591) (lf 13892968591)) (node (lf 7583686697) (lf 1008901980485435436) (lf 7583686697) (lf 7583686697)) (node (lf 9298167940976811344028) (lf 122607895085112) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105583) (lf 765703203097755686) (lf 2105583) (lf 2105583))) (node (node (lf 7896026202252887867526) (lf 138551552344140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 9150422825756193669166) (lf 2072733) (lf 2072733)) (node (lf 7047274567) (lf 945846087204503560) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1062970465587003460) (lf 3309861) (lf 3309861))) (node (node (lf 516129) (lf 8855364976076177129488) (lf 516129) (lf 516129)) (node (lf 1071978770998050958) (lf 9298122883533751631926) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 6789149493632830849036) (lf 16040714415) (lf 16040714415)) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 878297595049787416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 9298167905236374257692) (lf 57727112224777) (lf 57727112224777)) (node (lf 67626072694859) (lf 1004413777510744084) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 8117477200926966628372) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422724115) (lf 13825064995) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 954863182198259756) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1585320401457348640) (lf 122609640030278) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050873) (lf 801734196724121642) (lf 17249050873) (lf 17249050873))) (node (node (lf 12416393365) (lf 1117012567442522202) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 113261912113206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742795) (lf 93465468026888) (lf 7315742795) (lf 7315742795)) (node (lf 3326257) (lf 1062960569982451786) (lf 3326257) (lf 3326257))) (node (node (lf 2214830105) (lf 819738698689380376) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 1135026961187029068) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 7453313345080875483148) (lf 8255332403) (lf 8255332403)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 819738700165857304) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 122606687084582) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 8117513225325939146764) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 24740957921293) (lf 1135014318951071772) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944578863022218) (lf 9297942731852075089960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 765702103586127908) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182728842672787832836) (lf 981891933365026870) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 1080980466318344236) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 1099008066416705644) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 945857082321043512) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 7822176171160722800656) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 119860592590926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 1062970465587003400) (lf 68726792233005) (lf 68726792233005)) (lf 3342661))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8855193845887406506012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416725) (lf 122609640030216) (lf 16443416725) (lf 16443416725)) (node (lf 8121147447) (lf 747678906567671828) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 1335340) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 1080956277062467624) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718491165) (lf 1004423674591936554) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050845) (lf 90166933372964) (lf 17249050845) (lf 17249050845))) (node (node (lf 3691192343) (lf 117658683621452) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 102266258800686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 81368424022024) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 120952453644356) (lf 3391773) (lf 3391773))) (node (node (lf 10805813397) (lf 100065222246416) (lf 10805813397) (lf 10805813397)) (node (lf 59928551661581) (lf 138553095848026) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 6125057699778824273932) (lf 7584211023) (lf 7584211023)) (lf 3490127))) (node (node (node (lf 1543577607) (lf 89619861962768) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 136349911810076) (lf 57727112241189) (lf 57727112241189)) (node (lf 2040023) (lf 1004423672578670604) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259515496) (lf 8707691946493453205524) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1140973581) (lf 878301994572759086) (lf 1140973581) (lf 1140973581)) (node (lf 7583670289) (lf 12482723884) (lf 7583670289) (lf 7583670289)) (node (lf 1826911) (lf 1004423675531460664) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 828753597881057318) (lf 2056415) (lf 2056415))) (node (node (lf 18143619751945) (lf 1008919579315667022) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 9150512897748741242926) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 1098968476816801800) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 1099008059235991620) (lf 3227943) (lf 3227943))) (node (node (lf 1319067) (lf 85772107743256) (lf 1319067) (lf 1319067)) (node (lf 16175079631) (lf 981897974504865868) (lf 16175079631) (lf 16175079631)) (node (lf 7584211049) (lf 6789167508031340363788) (lf 7584211049) (lf 7584211049)) (lf 3473755))) (node (node (node (lf 2885787659) (lf 107212584878104) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999369) (lf 837761893560320040) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357961242) (lf 1062972117538930708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 945837292588253204) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 954865381221548076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843421) (lf 134155384815686) (lf 1843421) (lf 1843421)) (node (lf 17249018097) (lf 828755796904312874) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378259) (lf 1135030264486920288) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 123157516910646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 101159633616904) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1098993765584797778) (lf 3359031) (lf 3359031))) (node (node (lf 6509830169) (lf 954846689523761176) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 1117024657037197388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 9002839847275296391180) (lf 16443662547) (lf 16443662547)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1116976278525280280) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995510293) (lf 122609640030271) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 9003001976861882023948) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 80999653353768227677749252) (lf 13087604776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234859) (lf 113260972589096) (lf 7315234859) (lf 7315234859)) (node (lf 68725718605901) (lf 122606687141926) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 801730898323456036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 1135014320695902262) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622839) (lf 1117010363385823276) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 765688905285599240) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1098979471933341752) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521677) (lf 783705503087034384) (lf 51129505521677) (lf 51129505521677)) (node (lf 981897982089117834) (lf 138552290541646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824868412175078228012) (lf 1099008059235991560) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 981870486713892892) (lf 127005875314855) (lf 127005875314855)) (node (lf 65426781003847) (lf 129749620613128) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 107214866432044) (lf 5301723143) (lf 5301723143)) (node (lf 130853629149350) (lf 8855401018067335692328) (lf 130853629149350) (lf 130853629149350)) (node (lf 123709890977949) (lf 1099000916034355242) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980484317) (lf 909817291662245924) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268893331) (lf 123151745384483) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 117659421818926) (lf 12550758555) (lf 12550758555)) (node (lf 6778560549) (lf 1062930883167813640) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 990902974870536260) (lf 3359007) (lf 3359007))) (node (node (lf 10537312397) (lf 116557896908816) (lf 10537312397) (lf 10537312397)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 738667309266403340) (lf 16175194347) (lf 16175194347)) (lf 3277139))) (node (node (node (lf 4764917767) (lf 963877532305375248) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 1080949679992700956) (lf 31338833174537) (lf 31338833174537)) (node (lf 1745049) (lf 1062972117002059788) (lf 1745049) (lf 1745049)) (node (lf 16712130805) (lf 945837291111743508) (lf 16712130805) (lf 16712130805))) (node (node (lf 2214731789) (lf 954870335063883822) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 14362001452) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 14965850180) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 990883183661203494) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10330428900450345598996) (lf 1080980471888609364) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17181376672) (lf 8265123225404600696878) (lf 17181376672) (lf 17181376672)) (node (lf 66528037642281) (lf 91264028819464) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 1098999263142838342) (lf 3391789) (lf 3391789))) (node (node (lf 1269911) (lf 9150287705672744402968) (lf 1269911) (lf 1269911)) (node (lf 1974417) (lf 1080980466318344268) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 765688909446594572) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163))) (node (node (node (lf 5033385995) (lf 1116999920173121560) (lf 5033385995) (lf 5033385995)) (node (lf 12349415590) (lf 963862685005742120) (lf 12349415590) (lf 12349415590)) (node (lf 138003542139083) (lf 1004400584444756004) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 9003001981259928535060) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 119852807847980) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 1062972121162809418) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1098971775351947306) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 6198790635077291409424) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 123157785346106) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 111055641018376) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 1099008059235991656) (lf 3522871) (lf 3522871))) (node (node (lf 1319069) (lf 1116976278525018136) (lf 1319069) (lf 1319069)) (node (lf 120410819158163) (lf 8265123246295321624660) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 76972793823244) (lf 16846315731) (lf 16846315731)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 9298167939321234718810) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 1062926485121712140) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 1134999473395957800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675162) (lf 1004418176631062564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 747687702660694052) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685277862) (lf 954876376337989676) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106994141370981130044981282) (lf 1099000918718709842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 9003074050948594499626) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 6420169578360718196752) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 14630469708) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 134148203773960) (lf 15772246187) (lf 15772246187)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 8855419023669752184856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16443416787) (lf 122606552645640) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004498644) (lf 738671707312914452) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86321394720901) (lf 954855490918711336) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234829) (lf 131952670539816) (lf 7315234829) (lf 7315234829)) (node (lf 53332555767837) (lf 1062972118746890278) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 90164651655204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 1008913531397734458) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116994424628641944) (lf 1080987063388209196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8929278100447367282850) (lf 76972793364488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 9002956965054864048184) (lf 3293461) (lf 3293461))) (node (node (lf 10478164982626875817996) (lf 981863889644126224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551710789) (lf 138552693194836) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 666609715362562060) (lf 131957302051044) (lf 131957302051044)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 89619861700624) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 8855220867485170778140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16577650899) (lf 1004393985764278284) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 123156241842220) (lf 13892722831) (lf 13892722831)) (node (lf 3154485265) (lf 837765192095219756) (lf 3154485265) (lf 3154485265)) (node (lf 139103053717661) (lf 122607492726834) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 1062939679261524004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 136350381572172) (lf 12282159239) (lf 12282159239)) (node (lf 1532061) (lf 6863008546213539004462) (lf 1532061) (lf 1532061)) (node (lf 1892455) (lf 828752495148040200) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 115455700910148) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 136349106503696) (lf 270363) (lf 270363)) (node (lf 16040714443) (lf 8265069186607118663734) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 8707601870102859120652) (lf 16040943791) (lf 16040943791)) (lf 3408215))) (node (node (node (lf 13745036271621) (lf 878294296514854936) (lf 13745036271621) (lf 13745036271621)) (node (lf 7046766629) (lf 8855401011470265925660) (lf 7046766629) (lf 7046766629)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 1062930883168223252) (lf 16712114361) (lf 16712114361))) (node (node (lf 87970662170764) (lf 12215148598) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213598867) (lf 16912449580) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843297) (lf 129757338239044) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 1062940778773151782) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893333) (lf 1135024766928781398) (lf 10268893333) (lf 10268893333)) (node (lf 680003) (lf 9298239972726016966702) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1098969576328445960) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211569) (lf 990902975675990090) (lf 3211569) (lf 3211569))) (node (node (lf 1826959) (lf 756688305382555672) (lf 1826959) (lf 1826959)) (node (lf 63227757764691) (lf 1008926169741606988) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 9002812825677532119052) (lf 7852679251) (lf 7852679251)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 136349643374616) (lf 1351843) (lf 1351843)) (node (lf 51132995625029) (lf 14965792776) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 909804097522712588) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 954870333855924252) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 8264925063722461151272) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332555817045) (lf 122606553202724) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 765702101170208804) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 100066497495094) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 963886874261880876) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1099000919389798492) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 9003074055346641010738) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 756683905188560912) (lf 14698373275) (lf 14698373275)) (node (lf 58829174300683) (lf 16912449612) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930637) (lf 115455700910088) (lf 68727060930637) (lf 68727060930637)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 756690502258327580) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470319253) (lf 14965833736) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147507) (lf 738671709728833556) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771571798154) (lf 1080971124227833896) (lf 85771571798154) (lf 85771571798154)) (node (lf 3154468903) (lf 8855274917277769089064) (lf 3154468903) (lf 3154468903)) (node (lf 68725718556749) (lf 122606955577386) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599005) (lf 90166933356580) (lf 16980599005) (lf 16980599005))) (node (node (lf 954848892909928580) (lf 116553870311459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949019) (lf 1135039055815114796) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258181) (lf 747678904554258440) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 1062950674377801784) (lf 3424537) (lf 3424537))) (node (node (lf 10537361557) (lf 1134986279256424464) (lf 10537361557) (lf 10537361557)) (node (lf 59928551710733) (lf 123159932829786) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 666609717644263436) (lf 1957999) (lf 1957999)) (lf 3408207))) (node (node (node (lf 90169886736517) (lf 9664225296) (lf 90169886736517) (lf 90169886736517)) (node (lf 2751782949) (lf 116558702215196) (lf 2751782949) (lf 2751782949)) (node (lf 15101255893) (lf 122604942311436) (lf 15101255893) (lf 15101255893)) (node (lf 66528440393833) (lf 7748461254658811691028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 131954482479148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 1080959575597105196) (lf 7583686673) (lf 7583686673)) (node (lf 1135030266232520860) (lf 122607895101496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 8707628905994274553894) (lf 2105567) (lf 2105567))) (node (node (lf 1253401) (lf 954876383787122766) (lf 1253401) (lf 1253401)) (node (lf 16912957596) (lf 954858784151928878) (lf 16912957596) (lf 16912957596)) (node (lf 7047274535) (lf 990882084149297160) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1098999263142838340) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 9150666003643397701648) (lf 221207) (lf 221207)) (node (lf 1843407) (lf 8265123229802647207990) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 747674510937079820) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067))) (node (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825541129) (lf 9150666010240467468316) (lf 3825541129) (lf 3825541129)) (node (lf 50033349713947) (lf 1004418175557320724) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 8707773011286746021908) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 13825761358) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376418857106) (lf 963870381587218476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450695200) (lf 122610311200838) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 8707664936990316838954) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416458905) (lf 1135026965952036954) (lf 12416458905) (lf 12416458905)) (node (lf 46734412128261) (lf 116560447045686) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315742763) (lf 1062942977795899400) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 9003074068540780544074) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 837753097467297816) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 1080987063388209228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 8117396131735627300876) (lf 7718199347) (lf 7718199347)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8855256894083166552088) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 14965833791) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 9002956940865608237068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42333143965709) (lf 92369915838504) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 100066832859176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398294605) (lf 1004400584578973734) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889558125) (lf 8707628904894762926116) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980732527781374738436) (lf 1008913531129298998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279021593) (lf 1117009263874179116) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 666609712007053320) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 990893079265837112) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069845) (lf 8264898028930557345808) (lf 51129237069845) (lf 51129237069845)) (node (lf 99740291233316286277107722) (lf 123159127523406) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 1098999263142838280) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 783712100156801052) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206549) (lf 122610311200776) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 7748380189865518874644) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 548908) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 8855364989270316662824) (lf 131403384971407) (lf 131403384971407)) (node (lf 105181121531399715726983244) (lf 122606955855914) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104664527069) (lf 1062939679261245476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 117660831105100) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 11677564974) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 945837291111350280) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 129749620408388) (lf 3440925) (lf 3440925))) (node (node (lf 10805813389) (lf 102264245534736) (lf 10805813389) (lf 10805813389)) (node (lf 59929625468941) (lf 131956428636256) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 6272631652368769122316) (lf 7584210991) (lf 7584210991)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 2617319431) (lf 2617319431)) (node (lf 3825541159) (lf 138548935098396) (lf 3825541159) (lf 3825541159)) (node (lf 1761433) (lf 122604942589964) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515448) (lf 9002839851673342902292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973577) (lf 878304193596047406) (lf 1140973577) (lf 1140973577)) (node (lf 7583637521) (lf 622636) (lf 7583637521) (lf 7583637521)) (node (lf 794719) (lf 122607895380024) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 945847186716393510) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1080977173353726030) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515681) (lf 8043735274921919152174) (lf 1515681) (lf 1515681)) (node (lf 66528037642343) (lf 765703198936973320) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 990902974870536262) (lf 3309863) (lf 3309863))) (node (node (lf 1319063) (lf 6715317487938654404632) (lf 1319063) (lf 1319063)) (node (lf 15101190289) (lf 963886874261880908) (lf 15101190289) (lf 15101190289)) (node (lf 7584194665) (lf 765688907030675468) (lf 7584194665) (lf 7584194665)) (lf 3490139))) (node (node (node (lf 5033271307) (lf 963859940656201752) (lf 5033271307) (lf 5033271307)) (node (lf 101716168335525) (lf 92364077367336) (lf 101716168335525) (lf 101716168335525)) (node (lf 104576584825608357357895706) (lf 1099000914557960212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 9002956945263654748180) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570453523) (lf 14630469667) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1008908577555300396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 1004418179181199434) (lf 843877) (lf 843877)) (node (lf 2105593) (lf 8707691958588081111082) (lf 2105593) (lf 2105593))) (node (node (lf 1946378251) (lf 1117024662070427760) (lf 1946378251) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 909828284765110280) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 9003074072938827055186) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 963853888912719896) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 1135039055815114828) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 909804095509397516) (lf 16443662515) (lf 16443662515)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1134990677303197720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327672045589) (lf 122610311200831) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 1062926485121990668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81000833945388945089052676) (lf 819747502097350696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398229021) (lf 1004413778718703654) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 801730900605157412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117108525670547) (lf 102265520750650) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 1008926169741606956) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925283) (lf 828739301008310280) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1062950674377523256) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 9664036880) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 117661971955796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 6051198665889813790732) (lf 139104396091627) (lf 139104396091627)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 1008892084880769052) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834326425623) (lf 129757338238984) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 765693305077186580) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 13086851116) (lf 5301985295) (lf 5301985295)) (node (lf 130853629149326) (lf 8855446054063609479208) (lf 130853629149326) (lf 130853629149326)) (node (lf 139103053766869) (lf 122607492431922) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 8707773020082839044132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 123158389325900) (lf 10268893319) (lf 10268893319)) (node (lf 16845856939) (lf 119858445107246) (lf 16845856939) (lf 16845856939)) (node (lf 16443613413) (lf 1098959680723648520) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 111057654333508) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 117657408552976) (lf 121506572181645) (lf 121506572181645)) (node (lf 61028197556295) (lf 138554572243056) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 738667309400621068) (lf 16175194343) (lf 16175194343)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1134992876326453276) (lf 57728185999399) (lf 57728185999399)) (node (lf 2040033) (lf 1099000914021089292) (lf 2040033) (lf 2040033)) (node (lf 136905775554745) (lf 990873288056537108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2214731785) (lf 963877534318641198) (lf 2214731785) (lf 2214731785)) (node (lf 11289920813158002606098) (lf 14630469676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843423) (lf 122609103093828) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 909818391173873702) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 9150566940944269787182) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 909818389160312840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 1099008059235991622) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 9297861658262689251352) (lf 1269903) (lf 1269903)) (node (lf 16175079569) (lf 1117009263874179148) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 8707628891700623392780) (lf 16175194349) (lf 16175194349)) (lf 3375457))) (node (node (node (lf 5033517067) (lf 756694358065217564) (lf 5033517067) (lf 5033517067)) (node (lf 12349415588) (lf 981877083783659560) (lf 12349415588) (lf 12349415588)) (node (lf 121510733373595) (lf 1004403882979688484) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 1062930883168501780) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 123151745384492) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1099000918181838922) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1062942977796128810) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 684626311150501904) (lf 10537361555) (lf 10537361555)) (node (lf 56630151012359) (lf 131953878499386) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 115454224400392) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 10805780625) (lf 1134990677302935576) (lf 10805780625) (lf 10805780625)) (node (lf 133605361377491) (lf 8855419056655101018196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1062926485121695756) (lf 16846315699) (lf 16846315699)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 319523) (lf 119856968712216) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 9298239996915272777818) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 1098955282677547020) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476787339) (lf 89620667269148) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 95668786282536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029609626) (lf 1004423674189283364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 747687705076613156) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 16912769148) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277846) (lf 1008919572671741996) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892581) (lf 122610311299164) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8707691962986127622194) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 85771570872336) (lf 14698111123) (lf 14698111123)) (node (lf 43435877294091) (lf 15033172044) (lf 43435877294091) (lf 43435877294091)) (node (lf 9224444023324234301610) (lf 990902974870536200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 9298140881439586730008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14295916693) (lf 122606955347976) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980628) (lf 738671707447132180) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 702640716170477700) (lf 963862690173468712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403915789) (lf 136350717116456) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725987057741) (lf 1099000915765919782) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599029) (lf 909817289648930852) (lf 16980599029) (lf 16980599029))) (node (node (lf 7822122132367603810436) (lf 1135014320964337722) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 1117015860944044076) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1062926485121237000) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 990893080071340088) (lf 3326229) (lf 3326229))) (node (node (lf 10478164980977407000588) (lf 1008885487811002384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 42336231399437) (lf 119861129461846) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 7453151215494289850380) (lf 138554573168874) (lf 138554573168874)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 9150368772665060474908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134423) (lf 1004400582834143244) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 828743699860488212) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 123158389325868) (lf 11745222795) (lf 11745222795)) (node (lf 7583686701) (lf 95662612267052) (lf 7583686701) (lf 7583686701)) (node (lf 1135030266232520916) (lf 1062972119552196658) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 1098968476817358884) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 136352529055820) (lf 14429642887) (lf 14429642887)) (node (lf 2072763) (lf 819750794793762862) (lf 2072763) (lf 2072763)) (node (lf 7449944167) (lf 90164517175304) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 1098993765584617540) (lf 3227941) (lf 3227941))) (node (node (lf 270359) (lf 138548129792016) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 7896161326730020814902) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 9002749775282748817420) (lf 16040911055) (lf 16040911055)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 89620398571544) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 8265123215508996046876) (lf 31338833158153) (lf 31338833158153)) (node (lf 67626206978131) (lf 122605479165972) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284664) (lf 1098959680724058132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 100060658843692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 70925010313249) (lf 134155384815684) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658034785) (lf 1098969576328986662) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416393367) (lf 1008926176385433690) (lf 12416393367) (lf 12416393367)) (node (lf 1663171) (lf 102266795671606) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 828755793682972680) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 8707854105766852788298) (lf 3244337) (lf 3244337))) (node (node (lf 999887088542466190) (lf 8264898033328603856920) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 63228026200147) (lf 1080983764853276748) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 828739301813977100) (lf 7852679219) (lf 7852679219)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3195253) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 122605479125012) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 8707773006888699510796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 8855220874082240544808) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332555817037) (lf 1062972118612672548) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 765702101304426532) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496389) (lf 107214598144054) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772715033) (lf 981901273039798316) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 129757338239080) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 101159767932984) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 6420223621556246741008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979607051) (lf 116562057658446) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930605) (lf 1098993765584617480) (lf 68727060930605) (lf 68727060930605)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 6420223628153316507676) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443482325) (lf 14965850120) (lf 16443482325) (lf 16443482325)) (node (lf 8121147495) (lf 8707601874500905631764) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771370446980) (lf 1116985077504344104) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943849737030778894) (lf 954855485617045544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995575837) (lf 1004413778987139114) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224653533) (lf 1062939679261229092) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954848893111279748) (lf 116559171977292) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11584834533905444192282) (lf 1135043453861691436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258149) (lf 765693303332175880) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 9003074058645175894072) (lf 3490073) (lf 3490073))) (node (node (lf 10537361549) (lf 95667175669776) (lf 10537361549) (lf 10537361549)) (node (lf 59929625468997) (lf 131956025983066) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 8707529812508821061644) (lf 7584211051) (lf 7584211051)) (lf 3440975))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 123155772080156) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761493) (lf 1004413776973873164) (lf 1761493) (lf 1761493)) (node (lf 70926621122665) (lf 8117396136133673811988) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 1135002771930857516) (lf 3020234769) (lf 3020234769)) (node (lf 1135028616763703452) (lf 1004413779926663224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 801732000116785190) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 1080959575597350958) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 90166933094408) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 129749620686916) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 6198808653873847435288) (lf 221199) (lf 221199)) (node (lf 1974479) (lf 9298167919530025418806) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 8707610877302113878028) (lf 1974385) (lf 1974385)) (lf 3391835))) (node (node (node (lf 9740061028098951421956) (lf 83567984271384) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7046897705) (lf 783718697226567720) (lf 7046897705) (lf 7046897705)) (node (lf 67626072694811) (lf 1004423673115541524) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 9002920916466635718676) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 13826023502) (lf 5570224147) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 1008906378532012076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 14966128710) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 828755794488393770) (lf 17249050849) (lf 17249050849))) (node (node (lf 828750302635278484) (lf 1080987068958376032) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940565911115702338) (lf 117659958689846) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449960523) (lf 97863514603528) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 8707854110164899299410) (lf 3309875) (lf 3309875))) (node (node (lf 6509830173) (lf 83567984345112) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 1117015860944044108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 828739304229896204) (lf 16577896691) (lf 16577896691)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 10773348923201055662114) (lf 9150422813661565763608) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327135158293) (lf 14965850175) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 990868890815528972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 42334217707533) (lf 107213658357800) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (node (lf 68725718605909) (lf 1004403883113906214) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 9002776810074652622884) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10182981044251920580612) (lf 1080963977066709046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 1135023662652096556) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 738667307118723080) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 101162049634360) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 8855193839290336739344) (lf 51129237069837) (lf 51129237069837)) (node (lf 99740291233317385788735498) (lf 131955220676686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 129749620686856) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 10469343260) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098999269653364884) (lf 14966128648) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 747678908983590932) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 1597484) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 8265096200508301541416) (lf 131403384938639) (lf 131403384938639)) (node (lf 105180088500219139439820828) (lf 1062942977796071466) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980549869) (lf 1098968476817080356) (lf 16980549869) (lf 16980549869))) (node (node (lf 5838659603) (lf 119857706909772) (lf 5838659603) (lf 5838659603)) (node (lf 12550824091) (lf 113261375242286) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 990873288056143880) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 134148203790404) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 9664299024) (lf 121506840682637) (lf 121506840682637)) (node (lf 12249124504285601153036) (lf 136354475212896) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960527) (lf 6567779557548658819084) (lf 7449960527) (lf 7449960527)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 4764803079) (lf 4764803079)) (node (lf 2751782921) (lf 981870486714155036) (lf 2751782921) (lf 2751782921)) (node (lf 1843413) (lf 1062926485121654796) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259417144) (lf 81368558632980) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143082815497) (lf 107214061273134) (lf 18143082815497) (lf 18143082815497)) (node (lf 1369119578441187344) (lf 13825065004) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 778331) (lf 1062972119954849848) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 91266444984358) (lf 2023647) (lf 2023647))) (node (node (lf 84626873552489231146975240) (lf 981901280086278228) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2105529) (lf 8265096203806836424750) (lf 2105529) (lf 2105529)) (node (lf 66527500754985) (lf 801731996492808200) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 990907372917112902) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 702645109854011416) (lf 1319055) (lf 1319055)) (node (lf 1974497) (lf 981901273039798348) (lf 1974497) (lf 1974497)) (node (lf 8657969261) (lf 7453250294686092181516) (lf 8657969261) (lf 8657969261)) (lf 3539291))) (node (node (node (lf 2885804043) (lf 963877532842246168) (lf 2885804043) (lf 2885804043)) (node (lf 101166412513444) (lf 927833887449907240) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510733439179) (lf 1004393987374891044) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266875) (lf 990873288862040084) (lf 8255266875) (lf 8255266875))) (node (node (lf 10134659219) (lf 14631329882) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 116553870311468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 1004423676739420234) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 990885382684442666) (lf 2105585) (lf 2105585))) (node (node (lf 3959660571) (lf 1135043458626453624) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 138550679928886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 101162049536008) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 1098999263142936668) (lf 3424567) (lf 3424567))) (node (node (lf 10805813401) (lf 981868287690637336) (lf 10805813401) (lf 10805813401)) (node (lf 133605092925651) (lf 8265105228598277226574) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 945832893065232396) (lf 16577880275) (lf 16577880275)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 8855364980474223640600) (lf 125905424130181) (lf 125905424130181)) (node (lf 64327135043605) (lf 14966128703) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 1098955282677825548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81000834017446539126980612) (lf 878301994170105896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 117659019165736) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 1004418176765280294) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 8707664933691781955620) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86321931657349) (lf 107214866579514) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 1080983764853276716) (lf 12416524441) (lf 12416524441)) (node (lf 1990851) (lf 76970377445384) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8117477220718175928376) (lf 3457297) (lf 3457297))) (node (node (lf 10477894764999764770828) (lf 819734300642869264) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173196812426) (lf 119860995244116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 6124985642184786214924) (lf 139104396091621) (lf 139104396091621)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 1597475) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248672326) (lf 134155384815624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 7453250299084138692628) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 116561319460908) (lf 9731956875) (lf 9731956875)) (node (lf 130853629116558) (lf 9150666016837537234984) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733455517) (lf 122607492448306) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 990882084955062308) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 131948912148515) (lf 12282175639) (lf 12282175639)) (node (lf 16845856923) (lf 123156980039726) (lf 16845856923) (lf 16845856923)) (node (lf 15906676901) (lf 747687700647411720) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 1062960569982206020) (lf 3490079) (lf 3490079))) (node (node (lf 14832345237) (lf 119856431841296) (lf 14832345237) (lf 14832345237)) (node (lf 43435743043599) (lf 138555109113976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 7453223273088327909388) (lf 16175194319) (lf 16175194319)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7896134290838605381660) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843353) (lf 1004392886789505044) (lf 1843353) (lf 1843353)) (node (lf 16712130745) (lf 81370840334356) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035172900632860393480) (lf 981891932828155950) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 15033172012) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827035) (lf 122609640030276) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 945847188192903206) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 9298140893534214635566) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 945847186716147720) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 8117513259410799607882) (lf 3408175) (lf 3408175))) (node (node (lf 1826971) (lf 756688303235072024) (lf 1826971) (lf 1826971)) (node (lf 131956429406352) (lf 1135023662652096588) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 9002776796880513089548) (lf 17248952557) (lf 17248952557)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 783715955829489692) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1008898681950535720) (lf 1400875) (lf 1400875)) (node (lf 138003407855819) (lf 122606552907812) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1098959680724336660) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 131948912148524) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 1004423677276291154) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 8707773023381373927466) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 12027736546106338197510) (lf 136351925076026) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 120952453627912) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 1319065) (lf 95667712540696) (lf 1319065) (lf 1319065)) (node (lf 120410953375891) (lf 8855446078252865290324) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1098955282677530636) (lf 16309182643) (lf 16309182643)) (lf 3178861))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 9298240000213807661152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 7748542315054057996300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 107212853313564) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 6862972514117985091624) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956382669815962) (lf 90166933315620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 6567806592340562624548) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685179542) (lf 1080977167783411756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925349) (lf 1062972122370768988) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9003001997752602951730) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 8264843985735028801552) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 16107044940) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1062960569982205960) (lf 1941613) (lf 1941613)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 9150593950447406153752) (lf 125355399856260) (lf 125355399856260)) (node (lf 134705007206611) (lf 122607492284424) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 7748371182666264117268) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 702640716170477700) (lf 981877088682983464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068532857727317475340) (lf 138549740404776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332555702301) (lf 1004403883382341674) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180253) (lf 945846087204765732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 954848893111279762) (lf 113260637044812) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 32439015923739) (lf 1135030259721961516) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1098955282677071880) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 8707854095871248138296) (lf 3375385) (lf 3375385))) (node (node (lf 10478164982626875768844) (lf 1080943082922672144) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59929625469003) (lf 123159664394326) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 7748299120674179547148) (lf 138554371817700) (lf 138554371817700)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577650839) (lf 1004403881369075724) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 828743699994705940) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 131952334995500) (lf 11745222791) (lf 11745222791)) (node (lf 3154452497) (lf 954858784151683116) (lf 3154452497) (lf 3154452497)) (node (lf 1008927827197329564) (lf 1099000916571226162) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 9003074047650059616292) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 138546787221539) (lf 14429905047) (lf 14429905047)) (node (lf 16980074653) (lf 9297978763947629002798) (lf 16980074653) (lf 16980074653)) (node (lf 7986815079) (lf 909817289648668680) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 120953259130948) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 954842291477512208) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 8855401025763917086774) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 6272640659568023879692) (lf 16040911023) (lf 16040911023)) (lf 3490135))) (node (node (node (lf 9739988966106397196292) (lf 107212584615960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57728185999397) (lf 9298140883638609985564) (lf 57728185999397) (lf 57728185999397)) (node (lf 67626206978123) (lf 122605479182356) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 7748542319452104507412) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 1597516) (lf 1812111379) (lf 1812111379)) (node (lf 1089973376620322978) (lf 927841584031383596) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1585337444088922204) (lf 122609103093830) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969249) (lf 9003074048749571244070) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349909) (lf 1080983770423492698) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 12214435894) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 990885382684229640) (lf 8255283307) (lf 8255283307)) (node (lf 3309873) (lf 9003002010946742485066) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 10200907800) (lf 1318945) (lf 1318945)) (node (lf 63228026216531) (lf 1117012562409111628) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 828739301948194828) (lf 8255332435) (lf 8255332435)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 6863008534118911098904) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 122606552866852) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 9002920912068589207564) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 9150368779262130241576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725987057755) (lf 1099000915631702052) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084829) (lf 8117333094534983532580) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46731190542357) (lf 927848737836482614) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 1008922871206674476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 134155384815720) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 909828284765208632) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 92368640737296) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 117661569302606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 120953259130888) (lf 62129722466349) (lf 62129722466349)) (lf 3293509))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 92369446043676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832803989) (lf 122609103093768) (lf 14832803989) (lf 14832803989)) (node (lf 8121147479) (lf 9002749779680795328532) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771571798148) (lf 360483) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218744414351) (lf 981877083783921704) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718556701) (lf 1004418177033715754) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050861) (lf 1098968476817063972) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237015) (lf 116561319460940) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 100067235512366) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 828743699054886920) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 115454224416836) (lf 3375389) (lf 3375389))) (node (node (lf 14832345243) (lf 8855220860888101011472) (lf 14832345243) (lf 14832345243)) (node (lf 51132458639373) (lf 136354072559706) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 9002677717688710758412) (lf 7584211047) (lf 7584211047)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 131951865233436) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843415) (lf 1004418175020449804) (lf 1843415) (lf 1843415)) (node (lf 66528306077753) (lf 828743702276407316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 13087653934) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583670313) (lf 12214255660) (lf 7583670313) (lf 7583670313)) (node (lf 1135030266232471708) (lf 1004418177973239864) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056431) (lf 8707664934791293583398) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301653) (lf 981897981551394894) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 1116988373153185838) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1062939679260966920) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 134148204068932) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 702645107706527768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695889) (lf 954876376337989708) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 9002758782482003574796) (lf 62129856946281) (lf 62129856946281)) (lf 3440987))) (node (node (node (lf 1138699) (lf 89620398833688) (lf 1138699) (lf 1138699)) (node (lf 7046766601) (lf 11274649640) (lf 7046766601) (lf 7046766601)) (node (lf 67626072629275) (lf 122605479460884) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 14228676692) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 1116992771199516716) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 129757338239046) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105597) (lf 828755794622611498) (lf 2105597) (lf 2105597))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 11953868503918561476612) (lf 119858981978166) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8255266891) (lf 1062947375842476040) (lf 8255266891) (lf 8255266891)) (node (lf 3326259) (lf 9003002015344788996178) (lf 3326259) (lf 3326259))) (node (node (lf 2214797329) (lf 927825091356885016) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 1135030259721961548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 8707691942095406694412) (lf 16846332147) (lf 16846332147)) (lf 3260771)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 981868287690899480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327672045637) (lf 122609103093823) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 8707854071681992327180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217805837) (lf 11275624488) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 11274911784) (lf 3020251149) (lf 3020251149)) (node (lf 51133398294557) (lf 122606687125542) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 801730898189238308) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 1080981565829988396) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 747674506507681800) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1062950674377506872) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 9150341744470226436112) (lf 51129505521685) (lf 51129505521685)) (node (lf 1053962173398212802) (lf 136353267253326) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016382146554406048989228) (lf 134148204068872) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 85767007600668) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 129749620350984) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8707610881700160389140) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 107214597963820) (lf 5301723147) (lf 5301723147)) (node (lf 96218677297294) (lf 9150539916047970631720) (lf 96218677297294) (lf 96218677297294)) (node (lf 139103322218715) (lf 1062972119015325738) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549853) (lf 8117477209723059650596) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838921751) (lf 119859854393420) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 116559910174766) (lf 16845856947) (lf 16845856947)) (node (lf 7852564517) (lf 81370839941128) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 945866977925742660) (lf 3522845) (lf 3522845))) (node (node (lf 14832378013) (lf 113259361976336) (lf 14832378013) (lf 14832378013)) (node (lf 12249124504285601103884) (lf 138553498501216) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449731119) (lf 6789140486433576091660) (lf 7449731119) (lf 7449731119)) (lf 3227987))) (node (node (node (lf 2617368583) (lf 954870333050617872) (lf 2617368583) (lf 2617368583)) (node (lf 7046766631) (lf 1008892084881031196) (lf 7046766631) (lf 7046766631)) (node (lf 2040021) (lf 1062926485121916940) (lf 2040021) (lf 2040021)) (node (lf 13872528070710125199416) (lf 909808493555908628) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140957193) (lf 927848737299611694) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862459121680) (lf 14227767340) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 778327) (lf 1099000916973879352) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1098969576328691750) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1008922877850550356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2105505) (lf 9150539919346505515054) (lf 2105505) (lf 2105505)) (node (lf 66528037642341) (lf 828753594659684360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 1062964968028782662) (lf 3309867) (lf 3309867))) (node (node (lf 1826977) (lf 8855139800492854706200) (lf 1826977) (lf 1826977)) (node (lf 1843345) (lf 1008922871206674508) (lf 1843345) (lf 1843345)) (node (lf 8657969257) (lf 8117333081340843999244) (lf 8657969257) (lf 8657969257)) (lf 3277149))) (node (node (node (lf 5033287691) (lf 1080971123154092056) (lf 5033287691) (lf 5033287691)) (node (lf 11342758052) (lf 954855485616783400) (lf 11342758052) (lf 11342758052)) (node (lf 138003542139091) (lf 1004396186398179364) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 8707854076080038838292) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 117653516156972) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 122609103339594) (lf 942181) (lf 942181)) (node (lf 2105569) (lf 1062942977796112426) (lf 2105569) (lf 2105569))) (node (node (lf 6107144219) (lf 5756068777307456864272) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 116560715481146) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1062950674377408520) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 9003074078436385194076) (lf 3506487) (lf 3506487))) (node (node (lf 10805813393) (lf 1008889885857513496) (lf 10805813393) (lf 10805813393)) (node (lf 133605361361107) (lf 8265123242996786741326) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 990868890010025996) (lf 16577880243) (lf 16577880243)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 9298086838244058185752) (lf 92370051022980) (lf 92370051022980)) (node (lf 12544308438262509879316) (lf 122604941836296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863588) (lf 9003074034455920082956) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136196747268) (lf 837761900606865448) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020201997) (lf 119858042454056) (lf 3020201997) (lf 3020201997)) (node (lf 53332555767885) (lf 1004423674323501094) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025499227553884) (lf 828752498369429540) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 117108525703317) (lf 954870335869190202) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 1117012562409111596) (lf 16711622825) (lf 16711622825)) (node (lf 1990819) (lf 909804095508938760) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8707773031077955321912) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 927820693310373904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 123159530176596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 6789068428839538032652) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 756694357259911184) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 783712102170083356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12618104422856248672278) (lf 1004384090159480844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 8117333085738890510356) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 117660831105068) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 9298239969427482083368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139103053766813) (lf 1004418177570586674) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 8707854084876131860516) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 131952334995532) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 131953073193006) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547813) (lf 765702099425329160) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 1098989367538040900) (lf 3522847) (lf 3522847))) (node (node (lf 14832345229) (lf 123154966773776) (lf 14832345229) (lf 14832345229)) (node (lf 12322920488879339945998) (lf 963870381587398710) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 8117306059743079727116) (lf 16175194287) (lf 16175194287)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 1080971122617221136) (lf 11208417415) (lf 11208417415)) (node (lf 3825541157) (lf 8043735265026314502172) (lf 3825541157) (lf 3825541157)) (node (lf 2039961) (lf 1004396185324437524) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 1062930883168206868) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956877) (lf 1008913530592428078) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 16107044908) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 122610311200836) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9002956955159259398182) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345582600) (lf 1008923977362178134) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 91266444738568) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506479) (lf 8707809069770579001418) (lf 3506479) (lf 3506479))) (node (node (lf 1237135) (lf 92369177608216) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 981902372551442508) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 801717706465624076) (lf 140753663541484) (lf 140753663541484)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 878297595318222876) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 1080956277062205480) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956933029675210) (lf 122606552924196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 9003074038853966594068) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 136347495530540) (lf 100617327796375) (lf 100617327796375)) (node (lf 876579) (lf 122609640210514) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 9003001993354556440618) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 8264825971336519286800) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504384708614) (lf 14227767372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 6979878920) (lf 16846250187) (lf 16846250187)) (lf 3506491)) (node (node (lf 1319057) (lf 100065759117336) (lf 1319057) (lf 1319057)) (node (lf 8929206034056162730178) (lf 9150666041026793046100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 945832893065248780) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p29654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e423fbc0490fed087e105821e8443082c11043c989c20f22145c20f05150a3e107828e851b083c146447f89ba11fa1cfc365073d0e661b28398872f0d941cb46278422189a1ffc36707fd09161068244848308341204247841a091a148c20f05210b9610882e485d30844174440786ce101a200c367080108fe106823e8893137c22442ed84220bb2173c21105cd0bae10882ea8527083c149439b86ca0e6a1cec365073910161b38404890f1374243448389ba120a240c4dd0901121626e8484a00314f4800504f86ce413a822c20f208914862909054844b14fc1124fe784223f9a398c4d309d61f744158731069a05d47d881a30162023c071509982b241fe3ef872b90361caa552cae1154a0b34167907ea12f0f645dc5095847e09142a782baa127078c36c509183560792847c04106e5423608b908ba02e0dca844c4590c41421e288861ea10b1ddc3e3c7e50f8d1dd640d8774a10701740f250818b7e177a83fcbb920fb0f644e1507b8c1a41e61b988118f1e204271cc0e91dad38c67188e388e471c8c40850778b3616742915075831204b2839c6d9056a0792838c0c7018a00b21b9c35d06e53b4e00c850b015d38ce2898021048538c67188e33083a3b4a718c415082238c2837c4151e813d0e20e84151e8541b637284d720ce0f843e587cd106a20ac3ed87c309d6071421f506b8dca128c82f906983da1f9c0d087378f0a1cda833c1790cee0f84238506583f605b2277c4d309dd418e2dd85b90a4541863ef88199036206282fc4d303da128c275505d87460ec4707505b9cf23d2c2098f6e9dbf1b1c36686ba9daf0d740208115202e0dca71cce391dbe104c76b505998e6340c2098ce4a0af0d942c18522a0ab144c0108244a0a7075c0f0816ca0a3137c26d8460a09f137426f83fea09b15442a786d885b7082416d440386ce03ec201504b86ce100a824c54900aa157c03590478ff21c463ec8710a08b160c0468290844f082c29f8226a08714ac2af5041840e01c4140503b8b8e170c291436f86ba0dba142c20700e20a123aac29d0ea9385e37b83589be737cc81d8df70746385a81dcdf320760e846fd503f8a560dca81ec20b04e60c14123503b874e37ce7068e09075a37ca81cc049024540de5f28bf3091e2faa81ac26f04aa372a819cd6104ae3652818c6df0d3940be2f785f3068140b61d483a51e9140ae01e9028a047082c81150298a620dd23aac3b10a6215ac1ae820700e200f4142875506e91e3e3ec878ea04f14fc30f47238fb21c8a812c047043d408e0238226a043198c2188169024e0d24310501f8a761ad430f501d8d6e406e2168620a0330d741d7819b1f723f8c80bc7910e4b1e0c3925015875a0ebc6925013a026106c2078d8ca027362420a8d92a023143c2888688a01f141c284868889db134c37384eca01b1ee43a0500b80f60a0a3b5c8230ed54026804858d0b1e2fba804cafb0b162c9a112c20b00920892803d0070a6e14cc7a850079d5a14bc7575005820a101a179c34f05e5019e01b837100ce1c2e3858788a00700dc1b85001808e02ba7ffc08307313ff60c0817d07313fee26f8141005a05ec0f2475b906a1d6a7fcc4d309da067c7fbc7dd1feb20ac39842238cf619e429140af8416088a055c0ab002602ba121c20d04853fce041839a9fe31bcc18c83589fdf05dc2394fed81060e723f1c7e50fc53fae02280f500590cbe33b8179065d3fa626e86870db13f9e2fe810505d13f9606081ff01c53f2e2818fcb0b313f8e20e80e9022d3f8629682189fbf153402d837e9fbb085c7edc0691fb31d0c385c8250e153f5e02a814b00d53f563e088350e4d3f4e13482169fa31a641d985989f9f1ae42d24fcd84c60a5410b4fcb8ffa208c3f44fc9840600ec152821a9f8f15ac14e85969f8b0dc47e1c5991f831e2c3ffc8130ffd3ef60d681e48eab3ef43aa4fbf8c8a051c182479b8f363ef641187869f77066c04f4fb98a6a010420e83749f6f17ec34382ea9f6b105407581169f6714dc10d4fb183da073c2758739106a1f6a7d7c1171f5b1d1c390c8050e413eae099862f02ba19547d4c72d0fca207a7d3c431024d3e960ea81d3057a1b4c1834fa38b7e0af27d0c34f026218c417a86550ee220d440a412d8cfa120a093c12d002a049a7cfcf9f05420a7c6924f9f9a2a0a8c6a74f9d8102029207bc36501ed059e0b081670245058607a81e502c2048a7cdc569074e166207bc583011a0e6a07ac0f701ea07923fbc20b04e6087a3a6c7f70e993c761088f1c9f3305040f247978fb21e5a3c9c8230f351bee37d87929f2f1e4c3fbc8230fe91e9e40487a68f73208c3aa47018e021ee237fc6ff0fed1d3e412874e8f4314f47a647058e0a1e827cac8230e991c7610582268b531f840a2c8090e3905060a08145005916962d485070b49050e0a1813f00593e4e09d813900593e4633e818109053e3e3bd8835104d189e07c82e88c43189c28486209f1b0a8414f82951bb53e2e76382a31b893c7607c85f305d13c3e7878f13074a3c72787c3a9075e3c3a7c4cf891e3e0ec47874f8987560e9478b4f87841a00842898246842f080c10b4f85841a144417082469f0724dc1f089329f031b2c7bfc05d00be07927bec04502553dee7bd8f7d006200d46cd4f7d9ef634a401d8d129ef700cc01c803f1a29) (q (ReplayFast.packedGroup 6 0x444683380c90b9241141e4510f83da3f42886c66d0d3d442e3968776a21317ec2414fb78d9a3edc1825107877e44163d787e0a20712840f890fea0631284337903120524012880c2d305a22a0287fd07521fb40a434e502d8dc240b287dc2bd046a08ec19150f9a0e20af287bc36706ca120287ac0c9057943ce31982f28f671f6c83a47298e5206723bec7390f651d763be875c8e6f05d43378737034543c60b481268fd31bfc3f450ef81ae069a833c0c920cd43b61b890eb813a43a638d8790a1cf157c872c6ff0f11438e1148278a1c340a483a50cf83da043c867905ea1bf141c28b8622a1bb14fc11050db8f8a1f7a0cfc10f033d43663e687dca1af2a941b950d58f821f6c2774ffb81463fea0bdc17b02fa00b2869c2ff05d11eae3e687aaa1a313bc867d07f02bd433604f85990e36200a31ec63d0db1432e1c185b78b6e0efa2fbc5f70db14326024871ca18f157c858c6ff0e852ef63709074866305d43378330977315e4146437b905e0f641bd4bb58cde270e0f890ae86f70dec1ea882e86f7270c1bd8bb49713047408c802c86f707cc1bd8349068642c45de4b7d8f621fc2570c7ef0f8a1102417cae113860f5c4174ae197720b44570482f86f60d245de8bb517722e242c584a50dce0dec1a18b7d0cde1a7c41787e309cd4316277907f02b9425e256810f1b512e5e1c083be86f72e5c1bd83d717692946114827686f72e5c84b8a5103da2b841bd86e7068a2df40ba8b892187129c04b90a0a1830adc15e85c305212e5e5cb8bb921820f545da50c186f6270c5288ae1012207ac5c484a7068a2df485fc175034642ee7fa87dd09d141f610c8aa58e961e42505c1fb216e240e0ef816c906319dc1c1847286f72ef45288aa510622ed457090bb17721bd485e8a0b06f641f2480c687090d0dee04884a90dc207b4481890120ea1f747fa87a5100a069c0868b890b220edc1bd85350d4142f60fe831d06b142ee254858d0dc207b4481890120ea1f743f08ff50f4a2014403869f0d421b042ec85291712025c1db837b0082069a85cc487090a0fcc26750b783f6038a418c3d5106142d600a82e885c7011405341838d02060c1718340975f02d406e48318dee2ef45dc8aa5069608041ac831510622e5e57082d1138520c65c48a5107a62e5c3c18baf0d0e062c2788485090603dc7f383408f07162c36f84b102ee19b41c1869f0f0611ca39bc69f072b1cdc418437b8dc207b425490750fba20143d28ff50fb61ea404b8591215e0edc0d181a7076a1a84360866b0cda19a40e6817102e61074306880b0f261cfc26b839506f60f02859c28f068142c65708b7d0cde2e24857c6e1094a164481650ad8a7a0882855c181090942a633684728f071e0c41750a783161a1c24250a581820aea851c0c120d942860d1909f9fee41d284ec67d0909426e26b87868e533fd439450958b4e4202836c5bf0575419e2e482baa07f1c043c6503d900a1b0a816d07520571a7c814c8050fb940663c7873aa0171fb43ed50038e061f6a7fcc6fd0e753fbe0fe83589fc7073c3f84fe18a6a41ea281c7f30a05202633688089fa31b8425490749f9b16fc15c4105820a17f4175473183da1cc27e2d03d04853ec62698fb09f670d747e24fa1841a425241dc62f20d920e60f68ff880cf0d7403344eb8dca13aa41bc52f1fa120d61888fa090671354833482b875640b2414c3b12055209601b903e90470d74814481b86ba400a409c0412031203e2b8900a901313547f747e5807e3eca3ecc2031fc11f4e0208fe28f0b14b47e64283840e0a0a1cac36107290dfe1af837e85eb0d3c17a4231840a08c2117c205045d0e461b0839085e30d3c17842ad86a20ab210cc2030431085610182148503081c140421b8406086a16ec20905b90dc61ae837086db0d741b6437586ba0dd21f7c36307dd0df61af837c87d70d8c1f543ed86c60fb2239c4d508e50efe26c83be8e731e1439c47818f0a1e023bcc7850ef1073e3f281ce8e6b1f9439a47b18fca1ec23c1c7e50fa51cb63f2872c801f1e0c00747698f061da23a5c7830e951c6e3c1871a8e271e0c389476f8f061dba37ec7d90df91c663ec87188f771f643dd48079012201a3d7c8090f5d1efe40d87be8f8b206c3e24805905620a23e6c82b0f991e9641587a48efb20ac3be475990561d623f6c8350fd91c0e41a87028f9720d43e547c1906a1f023d4c8350f511dee41a877a8ee320d43b847f3900a203a3ebc8050fad1e76409879c8ecb204c3b2471790261c5a3b1c8250ec51cfe411873e89af208c26b47b590461ed2361c8370d851fc641d86c28fdf20e436147ed90661b0a281c7ef0a051fae3f685028fd31fac281473f8fd2140a39ec7f30a051cee3f88502839f1cf40e747398e7e073a383c73b039d1c0e39c81ce801f1c1c00746fd8e06003a37cc6fd001d135e37c800e865b0d341964331869a0cc2238c4d508e110f626b843c887f135c21f444189ae11021e0c4d907810e3e1b0838e87270d841c943f186c60fc283ac4d309d5139e26984e689d3134c274505789ba41d2096c4dd0259385e1008e16a0ab083c82b502584164092802c1f309d93ff61b28ffc9fff0d947ff4ff38bfa40127f6c3651fd93ee61ae8fb89f9314cc7e44fb784223eda197c34d065d3f7e1b28ff29f230d7c7ef44bf897e) (ReplayFast.packedGroup 6 0x1c8c307526f9a0a136c26e8a07140a1234500526da4ca33da7e1c4dd09c23ffc1cb80f7249a314c2b28cb31a1a0a74676835f0a6249947e18828a4d7137426d81bd098d49a680b8112a4cf1b5c36585dea4cb13742708fff249a314c1d88d0c8e1b1c5c38652638fc61dc417a81c509dd498604085790b4a0d14148525f81f6101a922d24518a5311626f84dd01ca03ac0748c4f188a17f4203525d8d661312929c4df09ba494a92dc0f920714966204841d0826316c62792558be2413a929c0fb0801493e1b38ff2a48b491412490ad04c63102923c1bd09914916929852b24b2493c92687870f221e249228f950ed61c94389874b0dfe3144923925524b54966929852b06e21e1c3c887891f2a1dac39287130e961bfc923925924b730fc92d8c4724ba0864620525d8a7a08841398c1f1886152c029920b8aba482c034525b8c92193c62d86b5203e18842f085f10be610246278c4501d60b6c1888114a4b3494c29583710f221d2c9288c41042e307c62592578f121bfc3c887130a9201542ae82d100d149562179248a4a7010c0208c41187e494629e90c8a49f49349228c51249210242178373008230fa926c4dd09c2492e2bb8396a493136c26e86b90989491e8b78c4aa48b0e841d78c4ca4871b8435052418ad247d629891f4a47f17a433782dca47b1294329906120e90c860fe832106b148ee106820b04e948e626984a10c0e13ac8308652a46f43942ae523584de468a919c325052148c602d822ea3d701cc1d491eaa45f13f41f8522d9f5e3f22913c3df0912489a915c333052148a633e847ea44f11fc23183a917a948962bc85a6a44715e42d152218aee0e6a90fc14b08c1027603983ab013948760b281e4a43713140c084cea4330ccc17552178a9201541be42858ad60a74142511785ee09123a7c54b222d1be63a786f8a42b1c9408a512f8c8a44ba3a8c7650ea1484e01180aca07f40fc1ba52078816481a908c5370bca086416d876b0e81483e331901ca41b03cc906421b8a72010c10d520d8bd60fc2905c2cb045d482633186228edf0b743b7873ca40f118c5ce5205885e43c2846c18f211901d683c860e80af081403a8057001d480e35b8620a403141c28b861ca3ff118c1f851afa35e1db28fec1531dad47ee00a8023015147e600d80a8a3ef008c05351f586ea3f042cb51f3a07e0fba8f8c64f0c1947be1528216a3db15ac41b51eb88c60e4a7cdc09f093a3e6a8f4c5490ab9479e4008719235947962f8904aa35746ac10c51e3837202b286bc04321ae085a8f0c03706e61c2c03451df808646ca8eec1bd0255476e3cb873aa3b305d483551d784e200dc3c887890e261bfc03583112085475606b89c0a3a7141481151d1848e004438e51cf8a1e169a8c7c28d231e0a2a8e6c50f0b3d472e28b859e9f533ea40ac51c98b9a15728e3c5771fbd471622a83dca3871fcc30651c188ea0ffa8dfc4310d6a188271cc41d1c7146d602191b5043146f602a806aa3771994327837aa373167c8dbc5170c3d46d63a186ff22dd46ce86b8218a36301540a9806aa35f1e3c1b951ad80e202728d5c7490f1e0dc28d4c069042e0b442ae51a78fb215243a191a58dfe468e2e9855ca3431d2c3ec519f8f8e1fc28cec0350fb1466e858855ca33315ac39f50c78a5a431c3ec51979fb201aa8cac4d90176073a7d6c0e91f59464e37e8748a32300fc0a98faca31f143c8c6c01b048d3fb62bb8feca31711d47f65189883a0dca8c3c5770b3d461629391838ba6165a8c0c53d204545fe0248226a2fb01c404f517b8a623eca8bcc4f1099d45de3598620a2eb066c08b4fad822a3eb43ec51738a9201541bf5171822a3eb410c516f8a92410a8b6c0fb025145ae2848015015d45a62f2860ca2cf421422051658a7e02ba8b1c34d0cde1fb28b0c20f041a0ae28afc6f5217917ee37885de8bef17ec2fb469f8cde1a7a8aec2370a45456e05d85b6a2b318bc09984409fa3123c33686e103da43f47e8510783e602d488384eea2af00d4132853700d645567ec8218a2a704cc372915183e2453e0ac872b0fbe13ba87fc6e121fd453605e80bf0059452e3648f8105794526319813705e9451e0ff9145863e44ea8a1c3432181450613f8330a27f12a40d1513d826618bc21f513b8de60d62804d00904de098474f50099aea098c6a1477989de44dc3bc87e69fd702041078fea980f02040564b23980e4024591513983da05dc24890a0a2530c448945137862204c431882f4a26b0a8c1508dc0a2673b0c14f8e1a980f4024603859117d544c62c686a0a25f051c224512d8cda40b2895c62f0ca52bae098813315d544a60989120a24f37cc4158f3907623d92081c10301fe0792596c66f215d299e2c7858b1659276e25284a7091a299a4eac9db094a12a44ea49db9436129c4ed51258dce433a891c9cd012e2772890c6e5218b07c486250d38022006c0564f859f0a434a88fc6e70b1a19b4247869ea1e704dc87941b1836203d288ec14903c9446e0408579051d400e2f986228e6704dc31981cf0eee0bca11dc0c704760af2397c4d30266400c277415582ea0d340f5872f033a034406b87070e560552397c7330e5e1cac38180d302a94426884818505c9446629d861ea22f014c11850f58b9243d288ac2b703be0c22884cfe722120b9a889c5810521))) (q (q (ReplayFast.packedGroup 6 0x400e67083a124d91c3638680689a1f1adc2624c01a50e33da512c6e70dc2164a391c00109be000c26d814b08c2198c08fc6cb03ae0d62001c4db09be1374687800319c2499429a8cf707420e946828c53023e289426384c5031e06ec3458c6f0082300467f83671fe6413c66185e10e4530062f192711f69047e670800324ca33dc1d08d051a1e14d426d84dd081230d401b811f18de108467f85e301d63004307868b211a132a600cce1186a343c01b84090a6a41e208fcce10006499467b83a1085e3412001cce11a1e000c2048a248007000c01b8c348007343c29a83750f1a1fcc08f85e30006183203bc1f120ea1f7c3ed872b0f961c0c0ae847300ee033c04d40038002343c08f800302120f7c0a5864920a2300421a4c8ba0c21952600c4db0bc614d41ba878d0fe61e4439287cf89ba3ed43c0c60f08e3063c93e40039a1e047c2f180030a6a0dd43c687f30002052c63787810c92183c2388a1b1a091e06687811f0bc6000c29a83750f1a1fcc304847118de1a2c68284db09ba10bc262447188c61a6493f8cf6823f000c687853506ea1e343f987870ed61e440008c1d09be134426e8cff06ce3fcc6618057211631ba02bc5e50e4a14d41ae87d301d2183c30681e902ee48fc16e82db093a11c409887cf0faa1dd43c08739226e015c19840039a1e14d41ba878d0fe61e4439287870ed60d740008c1d09be13740018cff06ce3fcc66182090bca047c682908b18de1f4c074860d03d2064c16d8bf90952183a5fcc4db09be134426e84e118022fdc09b913d016e1f14383411f9a1e1e343f987910e4a14d408f868b0842137c26e83671fe6330c26d9253099231bc0c787d2823f343c26f84dd06ce3fcc66185e50c1d000e687853506ea1e343f987870f6a00040a585e307d60fc40758c6f000634145fc811f0c12192450d4bf98002052c36586d50616199450dc42f20a1047e6828c6f0002136c26e811f085e2fe208fc13303e21b8484c90748007343c29a83750f1a1fcc2f18003023e343235ec3131f55047e29a83750f0e1ed42f183f101d631bc1f5878d0fe61e443a5800109b61374306925119162eac10c831322a5000e29a86990c1d000608f8cf723da15a467083a30d7a34149468cff08c6102c0008a1b1a1e178c1f8800b00060e4c3cd88229437286c90c8c8a80030e8c2b487b70e021e743c683930002208a50dc53f250631bc67086bd1a0a4a3467f840b023e33dc23191ed0746286c61a80370862400a90cd28318de338435e8d05251a33fc205811f19ee118c8f683a30ad2010c41187870f261ed41c9920d00f6330c65985f301f24862941cce10d7a34149468cff0816047c67b91ed074601040759282a51b1af468291ed023e33dc67083a309be13741b38ff31986422c6378041083203a4941c8011045422e21292528d7b4a0c35e4a25883a10448458c6e8d7b136c26e84c7144a137426d84c7098a47b46708531023e33dc2b4858700e600f415186bca517136c26e81bf098d473e28291cea3db4a0c8f65289970a29242488b82a3db137c26e928919fe0d9c7f992530802413c92a8cc318de03942f08d0f0e46341420d8ce10a6a3b5a391c4db09ba47b426284c719c21a2c0c785350c1e1c8c3e952899a1a4a249248d04a5134a2c687811f19ee118c2069288a517343492e928b1a09497626d84dd24b94a2e08f8cf708c64a242058ce0a513047c67b84dd17aa0e846705003a4aa33fc1b7878708be1ed4801920d19854a0e22c8a1a90071acc2168802a4d31acc26d84dd08661312923c3a506e948563459246a3db107467050cd853e322a08fc11f19a633fa7e1c29d23d9334e26f84dd09c20e641cb80230a2e101a400d2150f21047e26e84e1023e3ffc629411f86c64a1c6598a1b24d231bc9268d0d023e0a746698d051f8620048664fc580363f12866d17f1a1e1a642068b14900332cc204829d0ad64334687883710021e3c4148ce0a19b1b2c85e82249f8749a4637924d19a6047c36886cb24e9334e9348c6f09b613740de8cd3098e1a2c2048fc299a7136c26e84ca823f047c64546bd8d1634340c786bd2199200e26d84dd0989047e9268d0d023e0ec4670411f8076286c9348c6f249a34341528533250e32cc038856b2506063c08f81bd013e341438d871910061d242cc8837042e1a2c68786210cc6334c1328c34a50700ec9268d0d054a14cc9438cb300e215ac94187150e361c643dc88030e920a0c2cb82c9042d4a1e26e84e1011a160c1cf52838076493468682a5235a33841b184db09ba4a0c204840b0822341468792858d6e1322941c0710ad600ec152853310521e1c3c887b90e960a0c1638216a4d349a493fd24d1a1949a693f8ce1007203ac1b1841324d220a293fc4db09ba063c0cd8d0524fe343c940c6b7099549fe0cd8d05031e105493f8fc39f86338293fc4db09ba49f634584caa4df10ec21c83bd07763f8a845d25319fd286e26e926f09b6286c34584cb031e1314204842f084210b46378ce119fe343c020853501d6422c0894a1b9436280435ecd0d0d7a3382512c1bf18a51af693283a319ed02e635e9074816f02dc05c84d6943f206432a4a1b89ba13849268cf724fa289450f8383143549f635c926ea4f714fc81152799ffe33da93bc4df09ba493a93ad17f0d7549ce1d78374a4e3) (ReplayFast.packedGroup 6 0x340c0058417104a1e1c3c887890df61e4c38986ff07260e44233826f19d2152402a83bb00a20dfa067c3af007a102c8f5879b06e9002e8458c30800f0a9414d800d0002422c27c800719e6340c03985690ada15bc6808c312116035c00540518abe01ac325864d233e44f2005c3af082e002c01e852b06ea1e4438d80d50f121bfc60c84d1013606549288c8304d21e748f0864b0c9a01447f1400b8a56013c06791e104d209c412e8c83199e1fdc64e400789fa13e4152829b001a0ebc01e80010a56134420583750f0e1e443da871b0d2a305c67d8c2f0ce648341f583f10016001c07680f1211a16d43868c9b01aa1ccc06791e104d209c464087f719991cce3be83be81ab0ebc01e819901aa026a386c7871f2a0ebc01e825d0e9e08bc38691d701761cca339c3af007a14ac20583750f0e1bec339921719cd19ce3398c17075e00f4295840b06ea1e1c27f835d09a228e452f83e9016e203252fc4db09be2f82406c5b5182e136c2688bd708ae2fb4325864d101a1fc251cc5b50ce60ebc01e852b08160dd43c687f309fa123c304864b0c9a1fb43f887db101a071c277480d8f620efa3ecc3e906f2135a3dec2690fb11e7e00982908f3b14ac134855e8e0b136c26e8be322a6285a34ac29b054a00341d7846309ba2e0a006d08b0002336c6728cdd0a52178c20686950f6e00342b4879d19c6494463e400d88c60d848f5879f0e0a1c0439d800d07e11ede2a48cd88f3b304c000864b0c9a00ec20685e3185609a43ce91a10f791e762b684d10ade1fc43e387e308c60ea403984db09ba13841f583f1000e04d407884410e1a13bc9378bf68e1b066406a870d01351a56672908b19ba10342f180010a52304c268879d18fa080c34a84f90c1a203437f82630abd1a5620684630bc614a41b091eb0f3e1c143f987010e7618241f583f10a8a151c2a4868f0d2a04d4570479d80e60ea4294840d08c6178c1b08c1309a21e741f583f1001a04d451c91eb0f3e1c143f9873b0c1215142a385490d1e1a54570479d8f6e1e741c98a398ad249446714a2589be137492f44f7a11633f2152c29b054a000427b8409186609bc000829b1a1614a427a8cf519be0e941ba87890dfe30cc67580551257136c27091e10aba140606685cd07b90a9615284f7807a337a152cd0b24a633f4000852919ea01cc28084f719be10441d284df09ba13845e98bd5179e0dd41f48387054a1e1a280c07306c2342c0008d070756494c67e852909be137466f8c330822206c5e98bd5125628943c344f78406494464244f58a9233aa14dc00109ea297c28084f70536337a512c3e909ae33ac02a8c32854b1e4c1b082a507210a6e1d2803d000214ac92a8cfd00e60d8426f84dd09c20a6c5e98bd5179e24ac1ba83e90f0e0a9626b837919d50a6e1d2925519fa0a6c26f84dd15f20f8457b429ba2fe3214152829b1a0e0dbc65844f78a0201cc92a86d107523074295803d186a28941b887910f161c6c27b8d010a7628e404f917f19060a6c0018cae9473136c26e8497147128961d49255144a2f746804c358816489a60ec3a924aa1b4426d84dd19ba118c9138be309422fa435a8ce315f245fc1528c7c980315e42d04501a4aa33cc67a8cdb075e102c2808cf917bb136c26e8bd517ae123c35a8bdc8a0349546798cf519b6102c1d7850115e913de3ce871709ed297e92a808f03ae077426e8c6d18d2070463584631802297c2058c64980331a4636925518d6118c1d486d1244e136c26e8a3989462f8a27ac08f0002075c0ee8409086231b463481c109ea31c4632852b007a49cc51c878697bf118c9064a398d6a1ed43c984090696108c635846323d648342b88c610666317a27ac0730752102400084df09ba149c2b48a3918d617c46328407007a0dd400a87870f221e2c3c9871b0ffe0e4c27a82a5044e317251cc56906c210248f587930f0e20a46324a25876600f41ba87870f221e2c3c9871b09ef1ffc27b48238be61c8e07c82ea8a030a948bf8c8089ef01cc2b491eb072613d4152917f190513d60398f9a86df14ec001c6b524490006001836f18a6208c0008c6f22fe4332000c50119c20dbc629803d0e4610240018a251a0a400c2118cff01d613d41ba87870f221e4c3da871b07e2000427e8cb323d6300227ac723000614041b78a25084633fc0758d0519c2314c20484f509ee14c41f88d0d0f6e1e748f5924d19ed2896391842d0005208e3918003085a208c512850106de075c0ee84dd038228e2512c7230862000a411c7230006208c2188c6e90470dbc62987230006066c2168d048003400c1b78c5300e2081c670803d06ba00040cd80eb0136135c0308c348a0333841b78c53007a1c8c2048003084610b42188cff1a0a31bc8018463033633dc943924d1966343414e917d21d2208a1b7c723000610b4682842319fe12cc67b8463096633dc1b78cec896713742708ffe86df1c8c2048003084633fc670843118de01042168d0520060dbc3c387b501d60fc4280835d0f222f7c8f68379001e01bc2f384f709fa48346618001183a134403d8079196612cc6868579245512ce3c587ff0f1a1f5c51284b5096607a434b926e944b07c4512926ea3db1c8c001842d1a0a400c846c4dd09c22f425efc4dd09c249e40018723085a3414801842319fe137c26e846317bd)) (q (ReplayFast.packedGroup 6 0xaf426d84dd09c20e5c1f584271646174c2469036884f33e42318d0087d72c8460282c516b9003604f800700021b4436584df09ba138461f800b18e231b429383eb18e61aec34c8fff18d20d842b483a7128e25245f4846318d63fcc63085e50fd61ffc00643eb800e49ec61f409f800e49448c08c3e81334914624405988464952003c007249a001c943800109fe149c04c800b18be081c2b5809f00b21024210842d18d631cc63283630b6901669438c5f0a4e319401e83b100b1027e04c8007250e317c27f8c6d013e109c639409f800213fc04c8007250e317c1f58c5d086631b4632853f076615ac14e800b0a4e00f404f85ce886731b42b5829d0a4e10242138c73084631ac632836310521e2c3ff8466884f19cc6324285884e495204fcfb30bc21a2c312409989fe0fac003809900024a1c63b8285190a31f41d9856b053a01c4293835d007a19cc647908b1906102c41487550f0e1e443c583250f6a1c6c3ff8823013e166463c849d24190a169438c770b6e31f204cc00109fe001c14280d5250e0264219843b0b6e32ba21dd2870bc604d42db8cb88867035466e85e3026a339204cc0d50a4e4a1c26d84dd09c210cc65487b719ba081c038829d0ad610bc1b1843b0e2a1ff426284c718561a2c0c780310b2a140404c44338a4e4a1c01e83b10b6e10cc217864920a2052c0b48371184a329c3c882710e2646f465545b7876200f4293842f00b30dc42b5829d00e20ec401e80588867149c2178433026a32e22b6d0e5208510ce06a8caf06ba136c26e841110521e343f992150c110a160008527250e0a142198cb119520d748458caf081620a43c687890fe61bfc2db85e30ad916de943800119721a541128249208515b634c860888670a7410380010a4e4a1c845856d0d2a16dc66e8cdf06c60ecc21d87fd086516de000908b0ada1a5429385b70b9e17848bf8d03081617ac3aa8cc7064a1c8a34ac0010a9245fc67845cf876200f41ae856b053a081c3f5873f1f961c5c3c3917d095e20a22dbd17f1a1515b62b582070a4e15b41ae867309ea33f420885b58bc64064414456d8ad60a74103852719ba1edc2b68cde850b00042939287211645fc1428ca919ba1edc66f8ce5040e0a742b5856d86c60ecc34c85e31f950a162939287070200f41d883710f221e2c38d87ff050a32c465c864f194e05a415184dd09c220dc2b2839f00de008c04f818f20710a161d8803d053a1a542da856b053a01c41d8803d0a4e136c26884dd09c23ecc2b683710d2e1a4431587870f221e2c3dc871b0ffe0a14141917d235a165c1a6849d095202cc2e78bf716fa16da2dac5b51a151a5614e83b1007a422c3398cfd0bc615b2339c35d082e3f0c7e088288b6b15ac32485271f6615b434585e1204d15b62b582070a4e0d741b887870f161cfc3ff85530b2d13fe0038c7107d6323426e84e1072e141c86444e58a9233ba25ac023024510ee2b587b90e7e0a142f585e3064a32ec4118ce487d7001c9268001071e1d0c37f82630a5a001c1f5800b234631c21f5c6d70d96177c00083eb0876494c1c787450ffe1d243c7829f007614b426e84e1072e15942338d071a02338c205927288cf460c1d883b319bd10ee1c787450ffe1d0414f803b0a5a080c26f84dd09c2334c1cc839700de159421d85d323062c5c58e8b0711920ecc67e87d919d510ee20487490f1e00ec2968d0724e6338a219cce3195215ac8c143eb8dae1b2c2ef8001085e0e3c3a48719053e00ec26d84dd09c20e64263806f031e02641c8c0cd07b90e3e01d852d053e098c10b42a58a56035c876429b831e131a02cc4db09ba1e443c5871b0535001e152805924d6001a152c007085e016214dc7ff013e16640c7868b099106662a5805304ba08ba0cac52d1fa504d60de84db09ba10cc94240f18c621fb2076c579052103562149252819f152463f407782d2286a02cc00718d2319c632803d000214ac1d283710f161ffc3c8871b00e6136c26e84e100b2131c2629249031e1a2c638809b0ad214042c9405998ca00f4000852b074a0dc43c486ff0f1a1fcc3c8871b00e6002c24484db09ba1384204842d084231cc63585e300b2156c30485cd0d160f7426580cd031e026a02ccc65007a14ac1d283710f221c6c3c386fb00e60d840058c0d09b61344327864d1842015490b837f077a10ec22c87050fb211ac234893910da3ec403b400d8ba6164a003c0010536001c6348c6718e631b463284170a5200f493987870f260ea4039808f03ae07740e0800d072615bc2b684ff09fa0e3c00586fb06c20ef4067805906fe01546104059882e14a401e92730f0e0de402c84d6819f31cc6368c65082e0ea426e83df086a2f5202cc135082e14a401e92730f1a1f5c3f98c0d09be134426e8c6b06ce3fcc63080ef00b218bc3064059887e1f243e287390fde066427284b4801b002c20b8529007a49cc3c687f30f0e1bec1b08c0d09be134426e846308ce31ac1b38ff318c208242f291690c96193439f856d070e1fc43e3800d087a10fc02c837c801b136c26f84e117ea124452e400b8a92319a003c2a50536000436886cb211600341ae852b007a0ebc003800b19e633ec20585e306ea1e1c028873f0406320492886bb19f21a644a340518a92339a005c3af007a0004295835d2116134403980cf1832) (ReplayFast.packedGroup 6 0x410c1388cca89eb30b400186cb0daa084c29682690d2a33a434c8cf10e0a1b446778715000e16dc62584f51996199413d864f156d1c562f180350a8e105410c91710e8e052c3f9860d0e1b19248284705985a00d429684e508121a546748363185a1d243c7882519b11b4601a852d246a0a843fd874b03291a6661682690d320db42db8213086210ec13d8a9a8d331a5467486990826336234cc5470d2a33a4616803504d214b48c88699197a3eb410c814d0e821dac3da85548d3330b413485472322332c331869519d20d8c29680030be6336441287890dfe407c34bd23519dd1a5634a805919e11a5626f84dd06ce3fcc65e86950d2e107466c4697985a09a48ce87470fe600d42a392110e861bfc3a0876b0bca14b460a800309a218343078fad0c9a192c89b923f0eea1fbc2e8855c8d2b422c1b646738aca15a42198c9a8c4f03e409545b7800e312c1b684db09ba10249298ce919b2102c0058cea8aab17ac16d83ef229218cc8b3454781d603a42a38ce90bfa32f22a3c4df09ba0394075840719d10b8e0dc82e28a8b137c26e85e30bca33a47f98cbc8a8747241ee44ff8826491a27dd0b10431000e00187b689cb09a410c40038a9213fc0018409019f10742098cf124aa33a2001c4ff008213cc00185490a961394678866306e61e443a587870ed60c2c2a384fb0a8632642a28c2d0b6e32f42f982e906f600742aa8245043209cc06745b780820dcc3c387b50ed6136c26f80e91dae0b6c0a5814d05ea11843bb84230f8e33a422083ee8a8b0bbc17b8cbd01d20b6a272c4ff0082139406785490a96000c2a3854509e613ec83d864d0aaa326402083730f1a1fcc307907b0616305426882730b6e1fbc3ba8627197a0bc417b8a928c4f01041b987870ed603a416d91371dad16de13984dd0cda2a7a272c4f309f6139227fc549000613cc27d811f06da033c845843b008633a4678841109cb41ec1b9855520f9014626d84dd140e281424881b913a1002e0dd84c68007152466584f3000649dc616800b19d21edc075841323f9002e00585490006001c1b684ff1895002e2a48ccb0d961b548dd8cf08007000c0058549199632f40748c2d00a213cc20491fd0f6d01462a48ccb0006002c616815320a61b2c36a90510cca280c2a4925519d2104c3db400383c21b54182854b0a92332c27985430212003406782670006052c616803504321d243888c9900d6013413d8244800715246658109001a033c1338007189616dc00184e500a2010c3db405189e608643a4878f0f6e13cc26e84e106e20e8c7ff80508b6f042400680cf0a92332c27984fb0d96136c26f86d519e21994327846108121edc021907a89eb13747f6836d008a13d42ca842b0b6e0004678811f0a5231fc6738cbd1956080c1b085e50ae21cf43a58c2d0b9f09a48ce44f58b2a0db408f8007000215240678c4b008a000427a85b78102478a27ac5490da207741a08cab09b613740dc834b0d7213d414a8adb15ba124451a45b5857a446a2cac36d02d216522cccf950e1116561b680f90b2a01140dc81228b2b001c04c45938a2e14242d3450181020a3a27fc0f9037210c47be443b8cc610ea215c36d000e0264215845f03723e9a215d1bf06d9085638987988007000421584ff0c9214b429d87b704c6157c3fd874b042a0a540018ca889ff10ac324836d000e000426e92451fda098c021852d04321d243a1878f0dfe0dc42af805124d20e8427a443b82d213fa215c42b084e10ec1b644ff8862414221dccd9000230ac01a852d04321d24388843120a23f5c615442b884e0004296836d0856001c26e8043248a08647f687490e221e3c1b88373081249a421d840b19d641440a591bd186510ee67e83a119e510ae2159252884f098c000436d823e001c0008c3f18ba0db4638843b084d119e17b82e6887714b4632804308761e2437f87910e9614ec233878518bd10ee26e8fed18d20dc41b983a108124974636442798e6001c61f836d18e2000408f8c5d0a5a319402184270a1213fc21d837289ff1024208904f18d5109e62e804318e6109c26e8fed18d214b427f837106e60e84204924918d913fe26e8fed18d20d84296820300161e1c3c4873f0dfe15c462f84678a5a002c2bc82632392168a21dc7910e96098c10c443389ba1384041839e86db047c62e8007187e000463284dd09c20db47ff8c6886db14b402183a306e21e443a582630542085a08fc11f24f6003408f836d230231c21b6c00d18ca0034270811f09ba31cc7ff8c690ad20d8421380010a52002c1d184330876174c49e836c8877161c9334433801a047c6398587084e000429486d70d96177c27084dd1ffe31a42b483610016174c49e87e90ab50db63f5873b0ffe1e3c2c9860706d9109e26f84dd0bc61794635924f18c10fae0dd84db09ba10bc263400d801a047c0dd84db09ba131c217800c823f00340038c3f085e49aa04fc2070a4e4662006c6d10d96027c0069275001a027c00383eb023e109c36b86d103c61b2c0ee81b9204640943fb82bd0696141c28490bd062a40e431380232165109e6288c590d3245fc62d43eb801a027c36b86cb0bbe000408f8049044e1b5c0f187f72192087c15e85250a0e14241248a2507d6341c6858c9f19be30cc67e85d300a610445958b63058647821f5c1e30dae)))) (q (q (q (ReplayFast.packedGroup 6 0x208439c87ed08da179c1f843e38b6e014203cc0030abe1574371860109b601548de837f02a244ac40f87e309de2a82005c009019e14ac02c86010006313c003803907160dcc3c387910f121bec38986ff001601e42af855d0dc630c402a91bd06fe44f489587c1102901e602c826f1861002e0038039019e14ac1c583730f221c4c00582711861002e01c91b1186100260678009001601041c58059186214ac1b987890dfe000c02a826f1255002e295811f06da10ac845843b1a02320c667804304ce469a004c0cf0012002c03c836d085610ec6468cd504ce0f8a03cc00b001210cc03c8263191901e602080cf0a560e2c1b987870f6a1e4c075800b09ea01e44018c8480f313747f68c81181e118c1d0807917a913d6004800b04c610ce020852b07160dcc3c486ff0006157c2ae86490b9a0f94295804107160dcc3c8874b043232321f2c53b203e1ad48e543e38a56136c26f836d085610c46468043043246d43a486490e2211840a591bd1875002e00480cf0a56014408f838b00820dcc3c88713008e002c29f80af2302092461d91b119a9002e29f8273015d0026004843b06da0104295838b06e61e2437f87910e4a03ac331808f0b0e1b5c36585df09b6137408b800b105e15641c9cbad1766015e37291388017000c8d14009801209b41378c28801314ac0018009023e0e2c02b4009819e14ac001800900160db402bc04106e646943c4400b8a56477c218800b0a56000c1b987910f121c4c37f855f0c9241440a591bd18450026067838b06da0024005c0370086308a004c40b081214ac1af800309ba015c00586fb07261cfc004837f07c223ca1c9c4df09ba0f8c1f28ba48017136c26e87410432002c64240578a5615942b48433234e3202028c0cf06be000c0f086d500ae001c08f836d188631d484582030a5a327402883930876325418382671e3a324c2f58c9709ea10ac10c8ca30e8219cc39f4393994a104464b405180ae0db40038c43023e31d48458c9d0a5a080c067835f0006155465280510bc6052c1c98c9709ea41ec1b986490f0e286c3da873f193e159433984331946326c2ca8bdf19250e4e2aa8ca500ae047c63a852d0726033a2aac05706da047c63a852d087632541338c9709ea46ca028c05706da001c621811f18ea14b40678ca500a20e4e64a82670c9e46d464b405182d2280c0b4842f00a2327a02bc38b0aaa325c2958ed700ae32941c9838b019e325c27a852b06e61e2437f81e10daa052c82886490cc645bc64a8307061a2daa02bc3930716325c27a852b06e61e343f98057193a15542f18ed70c1a13f60a5870c87db004c38e43938716325c27a852b06e61e343f987910e4a015c64e8393193e10b465285e309b61f3a1c9c38b019e325c27a852b06e61e4438d87870f6a1e4c02b8c9d0aaa304426e84e100f2326c9438399249a3ffc648806f1946310c14e83b31f7501e626d84d109ba138423183a107da2f8c1f88bd109fa179c22c84570726285c5f3807903e21b94937469588c648bc8f54057992e137c2aa838b019e0d7c26d852b09ea015c92a904f194a178483d8ed70c92487a02bc3730f1a1fcc3c887250f0e1dac26f84dd06ce3fcc649820907be155460884d10842108c64f8ca50bca015a2aac4df09ba03ac0748c9d249e324a27ac0410086047c63a44e584061f94806880e871710241c592550aaa00fc29680cf09b6137c27a8cdd1856103c13484e519be1d242a287110cc6487c8de44f58812495401f852d09b6137c2098c3109ea09a427286630e9211843888fd68717155401f8409019e000c26f84dd09c21a54672841519ba100482780e50046178428b839f19b60e2c61546958aaa00fc2048109019e000c26f84dd09c2107482c8401209e039401185e10a2e0e7c67d8c3d071714b4101835f00aa13943a086fb09ae1cfc1c592168aab155434a869718fa107464746978812042426f84dd0d2e1c1420e90590d323292382c40909be137464b8cdd0d3309cc200916b209d1a5e204810903251a562aa8409019e495466e8c83193a14ac02085b709eb333c0848c3120a613d22dbc53f04e608822aac409019e104c207841519ca337c90785458a8a149c92e8ce28a8f14fc9044545985600cc0849053199213d6828827102a61924824419799a230cc01991b083271b2c26d84df0daa414c3328460819f033c2958cd8819f33641ae80cf081230b4412878d0fe61e443c384f518fe047c2a380330b6e064c675842119d2065c65e8ed719320d740678409185a20943c486ff09ea31fc08f80030296054c665827305ee1a5c191419786ba20943c387b50ed647f476b814d0aa9064e67887250ed633641ae84090a8e042460a84df09a21374244843506ce0f7c7f98545197a082402bc7d320f63b5c30782db0326065c02b84a917f116de64c8cd906ba033c2048c2d104a1e2437f87910e4a1e1c27a8c7f023e00cc001853f084633a421685b719d61a540a98ccb04e602bc009869902960c8c17b8cbc8d331ed426e84e1041217ac5ef873f19ce15941cf46958a8e044c0cd90231895033e27a8c7f023e1a540678cd88d2b33641ae8c2d104a1e2437f800309b6137c34a84610d2f192413790428d2b0d7461688250f121bfc64c84f518fe047c084800320a609cc85686968b6f30b400186490cc6) (ReplayFast.packedGroup 6 0x35c4cd8bf583fe2f5e5eb8be783be038a152c2a515bd0f1e8238068854b0f1c36482a50c9707fc1ac42a58d9214fc3258e170da61994602852506f60f741e182a50c9e3c5c6bb8def1e36035c7c488f380aa2e92152cab705491c9e2e483dc854b3d4470f8d99054a3daa325c6c90aa70d64260c1b301550f1e283850506a623cc2608fe501c60f1c2e544c197ea0c5418e831f04e60c2c2a984c10c05175e33b900a898314fc15485c917ce12242eb8ad506f6279c4cd8acf09b202d41a781310c962b8c1a48345146a2b440ba81551f62043c56e84c115ad192e30391c515ad154e5fa8315063a0c7c139830b0aa6180e56082cb1335154e29f843b0bae14942d582a90b922f9c45988af15c62b541bd89e713362b3c26c80b50aa6192c30181ef182e0d3c098810902b21c9c3b887a90e06458c3f68715077e03bc2b7876e91e72fd418e831f11e62fd410e8273183b141c2828b070a0e2c84236808118330d0c05648f397ea08741398249182a303c29f843b11e62b8c60bc37b0c0e279c6098ad6982b06e48fb8122982710d422a844d07be2b74608c07915b123ce29f85070a4a3d447738d991eee23cc1d08a5d1ed5303e0df80aa981b040c2034bf989320e0c7b24bf58a0a409410f801106a62fe41218bed17e92fe65fc90251fca29bc602c2d30ab226a25fcc505043e004418c824517ef2fb45374bf58a0e14142e58a6d0596262c06180e297db09bc8194be79ea23b9c70f8d9904ae035c5574be1828e2f76119830697af141c2828ae101c616dc06085ca97ab18c432a4bd197a23aa41d38ea497a30e8c1d68eb6979f03ac26b4ba5806e01a4385881a96fb41842774b639dca09546cb4b2b95060b4c4d54b2181820ada403c7e10bb3201c2ec4b1d8562172a58bcb171d4a0eac6dc4b1787620e8c6de4b07879e172a570c1d103b6038a4a3c3cf128d2ade7a88f6b074a387a557c0370b33014c0cc859900d1297e53f8ab10b222afa52ec3c31fbd28e609990c4944b179407482dc942f48dc1b848f38a9623ca502c2a905621edc74949478552172a464c5070a0a232249ec049043d0a9603982a4927307dc071419781d2065a495c8150ca523ce01b877d0e27014c3c387910f123e5438986ff24152326158824310eb006c147487385620a32152c03d054921b601d922c908714ac8fe483f83e24342397c1f10e5d031e06390fa906f14a48f844ff808213fa418c6dd247120be1d192409053149c91a4825891e44b2411c05f1f09208689a9132901f1b7c898480d83da44fa3cec6e122051e6e3ce879a8b2b07b42ca4439892210e2401c03b23dd1ffe01f82188fef00f49234059881e01623f5c52b211d1fa61a891948fcb031c8a547d98176432a3ebc179106113ae26984ea8f6714e43d9474f853a1d3a3e7c6f506b1065601a81948f930d7441447c186ba20923dbc207101d0036084800c897f137425f405180a232823d9c04306e11e7616382c311251e6e41f82c110851e2e00b801920c51df6295881a8eab402412f826d1a991d3e038856b05051c6623a839c8e2f03d409547158c620bca386c08100fa0aea382d075220a0f020dac023002a03840da80a68da30604241469984d6402234bc1f7017e0792339c417083a39d22f3d04d048a04ec84145c18bee0baa2dbc4e1018607922cac49120e9157e43988750a4515561f084971cdd15162e0852289eb02d42d883c088f7022c23d839c88db0204148443b8d921b3c35d43218de60c820fac1f51416028c0508f9302d910e60bb8430886707b40d0443183da068a1c7c6e522550dfe67d92871971065e2f282da80f31b940f890d52279016607591fe80171fb43d940098012065c671842b0012065c671807918fa14b402c8cdd00160e2c075837f18921ad41c783e3807e3ebc10c438f89b613740c7819b19be10b4264437f801201e463e805919ba065c671853b001600fc075838b0a5a080c0678003185601541bf87090e821fd48d4437f819e015426e8fed19b60144106835f0df61ed490b84d700f60e241c28ca907e224dc557911b0af217848ae4197801201e463e80030da230aa03cc11f071614fc005800900b201440678cdd01d630ac01985b71992054c8d8870f0e42044c8118c490336337c2168544801700241378c2a8013002c004819700f20e3c00580090a560e2c02080eb06e61e44392874b04320dfa0cbc00706da10ac62c8431026a314420583ad16fd01e61c780790616002c00480cf0a56000c08f838b008203ac1b987910f121c9438986ff2362157c60f8649203a45d40cb438f84da01e21bfc11709b613740c7928106fd01e603c824921ba098c1378c2286ff31040cd8c8480f30024295807900860dfc623800707160dcc3c8874b071d0dfe03c80430a5610ec1b6838b236501e600480cf0a5601441bf8c41188e047c139838b0082307c1b987870f221e2437d87130dfe01e21bfc00b019e001c1c583e31852000c295800700720dcc3c486ff0abe157437186490f221c4c3c387b50f261bec07581090c02015490b905306fe47842d89051225602d4216881f032e1ec434a83be87c7033c001852b000e00e41c583730f121bfc2af855d0dc61e4438987870f6a1bec00580eb0c0213441f18c0f1846015490b91bd06fe47842d8814d02a210e489580b5102a)) (q (ReplayFast.packedGroup 6 0x1b24369827b0a7e19944398c991946325c1198c3499470b441628c9d046626b264ec37b12fa0c444d848738a0e141436982b1193a21ca4cbc99705a22af2650c6c90c9623cc2e48e1707b932761998fc5051d326664c8def052e3bca64dcdf105463cb264cc2a305323742260c32b0d920d6432584c0992f0dec5b98311141132561bd89bf137a015c4c24c93808a31ba648c2451641321e02f824497e72fcc6ba82571aad2fce13782551da129b65368c968d2301fc3484beb810602a252cc3431f3926564ca8eac830f05f40c3834a935f3ab46e183a51d7526561518db8931b36ec1518eb291e726bc16882c5059e2632195c9950656039c283850514b20f3c2e5827705620924066850711e629747f248f38a82483c643852517d62f4414c8e8b11e63a325f5c5250a82483c5f545d58baa2f5a5f5cbd119352f960c5834094b332444ca832b01ce141c2828b0707ae141c36785c91fca3f7c2a08601241e2f445588beb1926232423682a5068a0d0c2428bf314b23f445f24bd197a23aec75683a11d7d324e643826f19263b0a385cd3d04ae3532036c70b00d931ce02f8c7299230cac07382cf132a03342928c910ba6163c6a68eab11e63ac2648cd4f0a4a1504907902119392656195899501cd2f7671585d31c59265664a89c1192a2f7464a85410cc6265413b85c90562321c06b8c910cae36cc14c8dc29923198c29280ee932b15043318c95135e1724648899507ba195c410826f1f3d32462a0901d059a324432b8ab1012a370c6df83ad1b71325616882c5059e263c4d682770a82198c80e85250d920ac46438c99217a305464a8c9d859e3b0c7568eb31d7e38b401b841924ae1faa64dcead11e63aca64cc8210ba6325e74982971b8532562e98c9385323a42629c0c518a51d362a581990e9a1572643cd4f18d30a6469f4a6d85460a646d9432b8656141c28283cf0b960d4c7f2804718d240922b7d0251fc90cae536832b09e2116c22a853f0876039c2b7837a98e304cc0988bc68adf2e845c38bbb0b2231c2195ca6d1382039c53683dd0b922f72077c30b0d9216ac47e837b11f22ecc5ca90bd062a134c0f986e5016a28245b9910709de321c1a781310c621f7c3ed87750e061fb489b871501de15bc1954c918e4e26ba644c6311061321e1bd8bb3172a1b940f983c1220a13ba152c1db054a0ada63bc18b03020d2a4d7cc77132a0b044d74c7785860b345464c3593822f761618b3e94db14fc0738a6d04e608745ee8353183a30d4168837b136a163c4da84f108aa26e421d89c518e3181c2558f76986b0b14168872713592fde4d8897d137e0dec2ccc1310c6244a437381f109de1f7c39587751032056489b8655006616625eec31f14d92cae72e86731cf929b616782d1204a0d4c5eb898e940b18c40988fe28f2f1b940f884ee8bab091c008805f0ba9039e0738ade8bab31bc2db40e781ce175461a827b17ba29ba2eac0e70ba91d8656e8ad30ace2b6451a83450266129c63b475785a6266a2eac3530a0e14142ea824904ee1d5c0668bd7079e172c52e82a905620b543b087b90f2e174c74887b71d711e5e5028eba8eaf180c2ea831f04ee172415887570ba63a442b58d4d0a8231c48e286208eaf172418f8d4f07ba195c40e8dc28caf02ac1a484550c4215022eac5d50cad179e36786d70d92179c3cb82448d2306b405246578a0e14142e583cf0c5b29b416482d3133117561a985d50c5a174c6a68e8504aa29ba316cbf71d85175615485070a4a16ac4648c910ba6353474885d517ae297475c87b70eae1e3c755862b8746206a2eac56b040e174c6438c890baa0c2c2928eb10a823aac638835f0c02198c80e837b16563af432b858b0d22205440d87ed0f1e18ac316873a9923353c7618c8d84de29ba60ac045182931fe53782c9158131de56e8a350e622b4263ad16310291e5e0088c6e8ea71d4c3cb8f908ea308bc3a882d498e70bec1224a6d93160b2c5364c718d163b0c2a08eab0d6e00dc75e83ad22f531be03f81ad0159310e3ba9148987f05d42184c359d42174c74f4bdd84d61d522f4c0b710150a9619c80892181039e56f8c35054a14fc36486d30bd219941ac864b03ce074c0fe8c4306f617542d586d30c06279c2e480e717ba30fa073c99b15aa02d445788b30a4a039c5678c6b846609e22f4c2a5186a31ac2f443358dae0ba4173833501fa0792635c35318860874634c273183b30745eb45e998860c5418e831f04e60c2c1bd85e91abe279c1028d7f06ba14942ea85ab13362b3c30181ef0b922b5405a80e68bd3310c18e89e70616310c18f831506f614942f44c6180de0e6a2f4c5d50b5622cc457899b159e180c06980db0b92039c56a456795c6162c56940e789b204c4318834f0caa20d440f88150e5a1ec40e787710fda056427a80e70e2a159c195c5e90a9a0cac3b74c5f837a049a629c081056d310e8128c4298970d141754c47a20226a2621ca6f05920b4c5608fe5133530d615285d315bd17661a480aa854b0a9456f85d90d92192c29f86d30d92199461a8f2b06b242f40e98c3f060e08cc3014c3f86f6279c1888ace986b3cac6ca826b14dd17662ec8ade982f1b5c0dc8c0581ea048a2ecc5d91809207606b899a8bb30c2c2d5831f062a0dec3718c170bb2207260bcbd5159d30168128e1b1b2a) (ReplayFast.packedGroup 6 0xd1435c837b0dc605345b68ba703e21de45238b6b23b22d925d3cb71149a32f45bc4b6d889a10d41ef8ba703e22db25d3cb7102622e9a0adcd29052a34b20a6c15b029a054467f8cf70ef23416523810f16d533fe226843507be2e9c5b6c77916d92e9e5b88ba70c6244dc842843e82b7056c67b9129148e433c5b54cf7949a043c5cf415b889a10d41ef815b22522db603c8b6c82b72dc45d381310c6244dc0ad877699232b7460e8ace88631b240ff864b0076141c2828431063233bc2d28fe506920d14519846d00223242218c5070a0a10c45834cef98fe33b616782c5150910c601d86c903fe192c2d283450692161c28385050b560dec7f2808f08da2c84651816f19da0b3c5508a2f152e07c42538c171fee10c2676ca6f15ba15643964b25964a2c643738a38842b01548b9821500d1272e55e82cd139503be07789c099c333846db82951ba1338614f82971d11335614b8db8999b0b0459f4ccb946611b40088fa11641331e36486d3063e1992464c7531191330e1a485a4997b05d4630c1310e511d167ea815c8e5b07c43a2415b8f8e1cb421f815b07be315e08484349073072c41c4c5582621c5261cc48508fe06148254c378dca30760f88778982f1b9c2774bcf8dce139a58dc6cf0dae1b243699073090e03fc0a4472983d21ca40ac4ac383da1ef625390a08c37390c14a8e2e8a0707b431886e3094e139683a87df0fba1dd47fa82f5039610c2109c4a7187d039e281860e8077039c2728295054200ec066861b0492084c13b822916360ac45618f01006a1ef43a48efb0e2201540344b1b8076251e2838505160d20fe8a180ac906b0154401c3c723d11ede07a81488ecb011460b45d58a0e14142e581ff062a17523a2c6e7100e13ba272c4e515bd1cce25586a08caf13bc3ef87db0eea1ea41e08c1d1611139607382130c3609ec18f861b00760f5c073821304f6139432b831d13ed195e13d8315061609dc11486c90dce42f44fc89e90c6215043008653103e498c40a44e581ce084c30d827b063e195c3a2861b0076039c109827704f6195c399830b04520f5c2838505164a2bb40ff86e3226e18c441a8bd70eee1dc42e983cf14ba1cb440a85cb1b0e056c32982a909ca2b0a3a2c61b0076039c109827b0616033412485070a4a1414373883f007e085c3a28765128e0b52399c5070a0a08cc583465781ce084c01d861b04f609dc06682490a4a141401a82170e921d14388876500d20b5402682a9062a091a19ac37b1f562b62193cf891bde37941d18de885072f3c3a04281806a065402a8fda8077186c07382130cae00ec7c680d98a0e141413b827b05620a3c18a918c8077039c30d865700762b7a068d10b226d00ee01d8f8d058a0b4406882b1135903461098276807700ec2e486028077141c28285cb05521b2485e82490426149413d8277062a0c7c158803b0ba6200c3a087450f721d9458d8dd90ad60a0a01dc5070a0a172c15482b50452142429286cf0dae1b242d586d30076085c3a087450f721d9416a83dd04020dec19a828101a2035c06c8c3718722b0c6b790410f6e0c9c6c3839b01161ccc8394c1da26e2b9a140c2b104520aa436786d70d9216ac3698c571a4a31546ed8de101a6036c3db8e0d073601bc045828120e60c9c399c12f0e66073c4f78ae70eee44da5fac42f18bd2c6e15482b105aa1d3c06b8d689593010c10c4803842e200c01a8d2285071d3c3db828318c2382a01dc0350076349232bc61b01ce084c282827b04ee0c5418f8ac90cae091a564c6d70022006c02e805f014a07e47de46578426172432b83dc958735ac1588d608b5316a406e48c98a9a48c230dcca117ea039c30d82a1052a232412582611585232665083d711922a8a0e1c0a1035a070a464c0e70c360a541508ca10a0e141458380c10d9207fc32580cd0a0e149428288c916420a9460e846d01020ccc0e1802f008a0d1454b8b1b197a34e45648d6e997b14940298cb5a2aa01a258dce371d9e2b260748aa1043228bc553874103da42bc3b5923e9193141c2e48fdf0406149428282291192328c5618cb51dfa05bc0d68c6f006a0d840088045222e3e847208eeb062e03a455089df15322a5c10c8a2f0dce05342538741016e3ec2561cd6b1192358230dcca107ae186a519c0ad18de02046518b208c372b7c65080e714de098412f808f05922c6c1a483450c3628cc5648ac5158632ce3738cab83da304e25381752141186e28386c903fe0d1423683490c9614145908ca300fe31bc0088015008a09140c68317063228d44f3837b1956186c25d8c1299572b744f3912515ad2c6e53782c901ce09841258263194214142d58cab163628cc5668ac9158a1b7c2c58807221d2c6e36481ff0c9628d457185c90a0a1b3c58d84cb18ee328c2b38d609637141c7ef8caf19662bec5828783163532ce25485671b2132be63b8484995702840d68c7f038707fc364864b0182328c8a141a5834a070c0d34ca7807e085a0afc8731595056e0af81c502b532960e581a099471b3c36b86c90da631cc8394ca1959621cc64ccacb059e1d5a407c4a9221e40a44074acb8c5a2a8a4d3c4a9221e3fdc0d3487395be0b344e0462d94de0b444c744c191e618b453f89a7058e2b2a195cc9d05a2325a073c32b01ce1b2426083590c96074c0fe8ca104f2))) (q (q (ReplayFast.packedGroup 6 0x16fc56f86c90c962ebc18c830b001611443318b0b15ba1b9c364864b0616170c2e386cf0da62d1c3ef87c50eea2f5c432886713d227cc2918633026e310e21f90f307be0b642ff4bd78d92192c18585c703e22bac8a78ccb168b070c7f24b0b93e22c3c5748b0b03e22bac3738b4509dd2ebe364864b064611840a3837b0d92192c1858ad701821b5c0ff81e502de2b744f381a715c60d24665906b14692d1e60b8bcf20be07c425089cf069227ea5a2d0c50fbe09546214873894643bc0ab40d98b7e21cc2df80d88eab1a643aa4b3b8dc22cea59cc66f0c0e1a7201dc0cb03c9002e0058b390076457c2df83d913112b0e04b8ac2968718c40304b3b894a139a59cc00b0076457c596c5bf07b2036a163c9a1058e29da068c0d1150510e60f68438960f31dc243443989d21f7404b8ff508712b36042828e94db1f5c3d5c7ab0fb128fe0878a3c944f07c409889e29433181c54d4a158a020a3c04280e2941f098c1258d5e93cb19ac4f0c22d0edd24ae40286188f7f181c56b400b80160f6401d46bf8dba12940f890ff0d7e48f23cec4a503e205323abc17514091cde2268ad88e6709bc12a82611d091a8614a8d6a8c331b74303873281a7025c08780d2872b3e3453641a783e220c430386bf0f39018e08781a480171d5c0d3837b00760f541ca800b00c60d0c1a489b3138a26d44be8bb5137d018e1ca806300161d5c01d897d130a26fc0d385bd0d9e26d430c81f101ba025c25389c50fba3fd461f8345136518662c886dd136e26fc4c281f1094a443c04b87370fb632544d389b30f52062c087915b13720e0424383df07e601e44dd441f9f52194a1cac00b13350e16318916280c7002c01d85bf1359002e00582c3007616fc4fe806300160b0c01d85bf07aa2cf20a2c095012228fa069c591096206941ca86a080c71d5c03181a706f5018e0f7800b05861d5c01d85bd0b7e03743f0814501a6018c51e8b3501222eba069c0dd0fb61b9426985bf0d9216ac1a1834903f20d6418a80d30c622cc48b18b4081a72d0c5a38b2d1689018e06b80d303de03743ee8ff50fb61ea43ef87bf0dca138c00582c300761d5c12485bd0b7e142436785ab015628f459a8b33220e0f042538381070630fc59d8b310316121424383df00f22ce446483f30ef22cdc09384cf165e043c20f8dab0c9e018a06ec6e509dd01868b1892a8017279c4f0803b0eae1b242d581ef00c20d0c1a481f906b2451418a80dd06a2134c5698ad115c60dec567866f0dc21294318800a80c31d5c4f080ab00c228d20d3ccc7063e14fc13d40618076018406ec3d515b9018e36486d3062a0d646cf834503a61c8c1824061816600ec12485bd0b9a138c56a88b3115e2b4c04984a700c20dec66386170c323e9c2678ccb1b510186253809303de16ac37284e90e0a441c3ee87e1070a3fd40a280dd00c601840d38525021e042c00787910ff60dcc8f48df893c7426427449e1807616fc56049d9828e0c224e6c4870842133a4d2d0bb08651d5e01d85bf0eae26264bc82cd058226b24bcc98f05862a123abc03b0b7e036a15ac1e90dba12a40a6d0e12485036e4cd8a6f058e2b02068c9ab058e2b3201dc03b0a0e141458380d103fa1b241ac8317007642f415a403b80761b2406890bd02bd03460688a09007700ec29d80db198e1b2485e80d10a7a053432581ff06160c5413b8bd707ae08a404785a506920d143ab8a27143227646598a148eaf023c4ff8a070a0727442818a0084eb04dc21f41559956283a0a6c14d05a2036c36490bd01a225f20a6c6c901b642f406889e681b7036c068845d02aa0b3c16883d712f1036e3648c9903fe192c06885070a0a055416780db06920d140a689e313ca27344f09123196505563648c9903fe192c06885070a0a036c1a289e7029b0f3c18b8bd70b96179c2368b2081b7169401d40d98eae2b2a068c5070a0a09d406883cb0b9503462e4815504ea116c4d2837b007609d4661845502b6113c70b831518e20c2c56f814b024e053429e827701b208a45b980d101b5056e527810f1741036e0ad815901b607a44c449a58b9226940aac2750076330c0a6815505a209d40a6814b007626142d280ab136a115435c8097024e425c4dc41559c2e0c2c2d2834908aa0d14665844f13362b545688a3515b213640998154999728d40878ad6982704c4395881902ba09bc5ea487390e629fa13ac14d174e053401d853d0a7614942e4827502be331c077827a84eb0aa413a814d007614f429d8c13198e0dec3718249029632f4168832b17ed32f65288c90988f41a483a4c13829a326213ac14d04ea2e9e3018c3515bd180e301862d858a0b444d64275807614ec5d3814d0a7a09d4316815e84eb0c5411982748c5b053401d85870c592e9e36486d316db0c6433249a5829a057a4cbce95052e3712316c5ab0baa18b416782d30ab21cb44d2499383e207bc4c945d5988e0b3c4cb414d87ae0532218cabd05822d820a6c14d007614f429d8adf176607c42188b730baa2a8c15a8ccc8bab331c1bd82770dca08a460e443197662b7c364864b063216941bd8349068a1b945278b7b170e025c60942b58076030436481ff0c96141c28285a517ae0d241a28cca829b1b240ff864b0616052c01d853d0a7610c4663831504ee2f5c11485d5056a023c3b285a50692) (ReplayFast.packedGroup 6 0x2b745608ad514de2b3c26986e520be07b41a880bb045618c43ef87db10621dd43ad87ed065e0bc4156832915a1034606883d5058d22fe36e8ac115aa2b44567835109b219bc318903d0d39219e31185cb8a22145c2e541718ca614a40b846c389b21f5c33b86c28e072c0c57a8383161905c6318813106a21b740f487710e061fb489b871502e2279240ec1310c62107a3a8c367225e22fa1fac2e120c50bce1fa912e81a303441ec82c785e62b7a0d2c3df0ea103461bd8add13ce266c0688aef05e61b241ac81e715be074c0e8800b034a0b1a197c34515c506962dd85bd0b721b4c18282d9087e069437286cf0b562b54568910701ba0e043ed84870ef60cbc56d47378dca2312163c6e521c632420d2c2e110cd034606882f3009e002c4f380db03e20c2c3728315159e2b7c45a88b120c603743ef87070e6d03461bd86c9034a07e41ac83430692013c2d58add13ce1b9418589cf062a0b1c0d380d0834b0dec56e8b0913ce28d437286c906b2079c56b84a3021e417c83587df0fba072c3958ff502ae20740d24b0986162bbc18a8add06f6279c56b8a35159e1b9409881c495df013c06d42c7858e2b1a179c6c9009e0bcc3d68cee90cb05bc7d842f3809e0bcc432914719dd267636b80e3014606b40508f988f7f07c4418476d83e2134c3188131069e1b8c25490750fbe1f6c395877522c61fb40ac8715226e19a4085803305ba014c03487110ed90bce17983d710c90e163df8ae285e72674179837b15ba1b8c1a183490b56134c0f884ef0fb62b3c571838515a10bce1bd899d05e62b724f9c045024527be2b985a085e71b8c364886503fe192c185804f0b5628d41798345159e2b44098873113d3129c56942f3946a0d2c1928ae303e2134c37184a9159e2b0445788b320ea26a41a781310c621f7c3ed810b0eea20643f682f505e61954334866b045a155c3b749cf95c6134c3df81a715d22d0c5784303841a084418149a983d241d43ef87dd0e563fd465281588d871f34361499d809e1b2443285c519dd230e2b985a28b8b0c5432545458b8a1512439c2e1060921960278602905b13bc3f7c7070fbd0f0646483c083931b743038652809f013c0e446d18946043c274907f02ad036600c80270159013e027845b01b111be1fb86d081b3013c1eb80d908de1b243d6d0bd13cd11be432804f01b217240058b2506f621cc22a8e1706162bac5678ad713362b54318834f0dc607bc05a8ad908de1c1e40c8b0b0c0244aa237cad309b21b8c36785ab0f5a20b43f78707077e05bc237838115b6121425b8ae30ace1862439c5c30b8e219e45a88b10a452196227804e902b0fdc2ff47518c0217fa2fec8150bf9195e2e98f328bfb1804329443f84220d9c2fe8522809f03642e185c70016219c0279145063e07440fc843f1186331c309834b205e0ac413c443f81b245140fc81d1228e1b2485e85c30b8e172400586cf0b561b9c21f89ef10ca25ec4e78cc70c02184c2f889fb220e3f441c08be0887f03645928aeb228a07e40f3914709de1f7c3ee872b1fea266c51a845715ae332c439404f809e2b721bcc6c903fe030459290bd0dae20fc1528011002a4472027c8670b92036459286c9217a092415485ab09a61b9c0278b1913f22c24577813303e20d3c31984ef0fbe1f6c3e287750fda10fc22083df06f20ddc32b89a90ea2192c18591488caf134c36785ab016a441c381838108de05bc2438b1e809f1b9c43385c901b22c9436490bd04920aa42d5899d019a192c16a830b0ece1c444f381f115d643148a7803300d2013c02a80530cad267637388670b92036459286c9217a0aa44f48bd7133927a626986cf0b5627bc4f4897b13e60d3c09b863103e602d427791070fbe1f6c1c087c50fda1c0c21f846f02de0f7c5f0c48713e92f5e37380d9164a2f5c4628ace97af07c437384ef0fbe206406c8b250492170c2e382a900160c2c5678631183a194c46488b5116218045858522964b0c546354ae784663e92433c45106f619244338adc933b1b8c0f884ef0fb61ea44ce8ae7118b438c60e486781b21b2485e89e701b21b4c00586e3164a219c0ff80c101c6408c65e48678d92036485e86e303e213bc3ed87a9118a1b4c59285c90552219c114827915cf09241858ad509ea2fda4cec99d09ea2b9a462c4370552036412488c910cf1b4c06c8b250d9242f44f386e3192120fe5908fe5010220fa432c86510ce148a461c8c3118a148a592c31517c12c2e31981370d9e1b4c3e287751885287e317813303e213bc86287df04de287a53cc1f101ba304c3ef41c583e2043c84c905e81b303640e28a758d92192c2f3c31703fe03042e386d7066b3f942f382a5243907165858455038a07262df8ade838b2c2c06c8a750d92192c18585c90d9e16ac22b844d066a27bc4fc89f713e613642ac86e30c5e195440f88190fc61f1c3d884ef179e071c0e281c903da12241df843f0fde273c1c08469069232bc4fa4761841e08345904335889a2b74364864b06161b9c0f88761164a156419a47618dce171c0ff85ab04de3f940e187610e5929d658586c901b2192c06685c9055229f453a82d50ece1c4422b89dd06162a045d7844d14f12ebe0f880dd0fbe1f14395862f02661104890815906f200cc0344b479996279a585cb0b07ae0362585c0d914de)) (q (ReplayFast.packedGroup 6 0xfec06080d306920d0c4f7815507ae3f9452e80a3037e2c8c41f8caf04520de489b8773100a2e145db8b791756126434f4379979a2f0c5e08bf9179505562e386c90b8a2d12069c3fb03fe1d8406080610b7e170c027800b08ca0f5c7f2808f20461d9446180d92076034c1a2846d164208a41bc8b71149a33dc5bc913703d218540ba877708761cd424481a281a7002c3b08fe501b240ec2e18a5d07ae172436780d3149a2e4c5c28bb70f0605545d540d38dc6013c5cf8a4d170a2edc30380d288cb0fec03083d708c913960878a9a88cb1b242e2804f059e2a821fdc5bf009e0344592832b05a201842e485ab07f60d241a189bf08aa1b8c16889b1136e27144dc89b30c62136463a81c887f701841fd85bf01a22c94027832b08ca0b444c28131009e0b442728455068a26e44d9810f02ea1ca404b89b489cb013c168800b13de27142c68455138a26e40938621021e181c73f4465809e0b444d843fb809e0b444df43c181520e5217bc4bb07ee44242ff412f808e3e72030c5bf025e018450440ef85623e92030c37b01de018409784e5068a0d2437285bf0b863f942368b210452307417b8b2516e50bde2e1846d16421b9436481ff0c960c2c2df85c7064628cc65182f700260054232818d0782298c1fd912e89cb1b94364864b061607fc060851f0a3a16fc2e186cf0dae3f940478a5d09ca2c942818a4f014206b44ce914303ca08a411a8149183a03f42328bc68a071b940e29139174205545d644e59fca1b94364864b061616fc2e3832303860d2c1708465149e0f0637281c5174211345d4412f825e0dea1bccbdd04270a8414a8e4082ab0fdc583412f84260f0437380ef00c2170c00586c90c960c8c1858fe5011e408c0978349068a11b459082290a06055217ac1ed09c90556508815513a504be7f2808f0d92192c18586e713fe17543188fe50d9207fc325830b0182147c28e86cf0dae1b4c4e8899d035a0de40f28229046a04bc0a482f501fe03f43b885fd0bfd175631886e7031e07b44ea90750fbe1f743ba8ff50346072c52882f4838b07140e585d488df12f4237421383e20f0437380ef0b863f9404780dd0fba3fd435f8349068a11b45908229183a2d94523821316cd1afe00580ef07821b243258323018207fc7f2876520460c2c37380610a3e1474271804f0dae1cc40df80a1035a028c4ce914303ca08a411a8461183a00b407f80fd086a11943008bc90d7e2efa398c1f101ba1f743d287df1032170c7f28a5d011e1b240ff864b06160c8c37382cf019a0aa43988a4714a62924894877917aa1634252876c8e6307c406e87dd0f4a1f7c40c86e7059e0334154873116ea2e2c894877917aa163c253876d955e0eda398c05703e203743ee8ff50182033436786d70b56069c40681cb02de44840f282770eda017c5b78b6b090e0fcc58d43c1809e0b3c07783c10d9217144ef446583e203743ef88190d9e1b4c03c81a522550f0607785c70d9217145a286c901de07fc325830b0b8a07c4373804f059e033403085e109a6172436785ab0da62a6451780dd0fb61f7440283c1068a2a541a681750baa2a6c2268a9d0c5e04cc03c8baf0e621fb48a780eb08ca0fc43da87088bab043c83543c1945e0d2c55382e1101e447c3008a19102a2a7a077c37b104a03bc03085bf0b92013c36786c90b561b943f783c11302284c50e863106b207440fc89d7012208ac88380570fbe0e0451187c5090e0f7c1fd827514410f063f7882501de01842df804f138216fc19583c10e6e2dca1e0c5bf0b920f042ea48258fde013c2df832b0fde013c167882481df0dec41885bf1382034441887ef03e61b9418584e30b7e172406e87df10322dcc3188bd50ca614a40774831809e1fbc06882490616209616884e305522fda3f7cb2501a10f0637285bf055216ac166822b07821fbc55443c18dca0b3411580b515521f6c60e87a90781175655982cd1391034602785bf06510186030800b01a21d8481d802700320d941b385bf009e1b3c4b9887903e23f9463780ad128a121c1a4858f12d220944ba406180c203442ea800b0ec240ec00c80c1107e08a443586e5183a23922eac00b01a21d8481d82330032002c38e8276865f03743178c8a81a316fc027800b01a240ec02785bf058f23fc168884c81a323ec168884880c3002c0308761207616fc47f804f059e2262030c00b0b7e013c16386e500c203442ea903b065e13bc3adc31114f11756364820f041a0adc0ea843f86460d62030c6e50b7e1b4c030838520760cbc21f84ef0626287a277c84105a222aa21fc85905a225821c2c20f041a084488a432f90ee0b3c431432995960b3c0af42c78baa272a068c5bf01a240ec48b82cf1139034648a82cf113501860a3912f0b86171c3698367087e40ec1068308809f002c0278061058e03442dd85b908ae0c7c8a281d30da6331c91d8329060a0cbc8a281f903a2331c18f861304f20d2c1238875205d0cbe91d85231f0e09e2194c5f30c4a148c0158c4a81a32cb4163406181a2116403042f18d66169a030c06108ba0342115c1f309dd01861bd80d103fa1b241ac822b06920e141a182c715ae0c5c18585bd009e16ac0308ae3094222fa030cb0515da2c9c57984d90c621b74030422b81a20b1c56b915f03fa1b241ac804f0b7a16ac51a83170616) (ReplayFast.packedGroup 6 0x41d2197c6e5065d179e1d083af1c15175e29d859e8bab3cac6f683b11e2916f631186ba8b77162c7bb458f80aa478478b4545874a397a281c5491051127601a8fdc88df008c17543f583a62f9a196c0f9065a45321e9c4b1093a2f8a196c51d05d109fe36786d70d9209fa0e4c57b0735070e2f99026834b01fc03e81e481a3450c0554061834a01840688061034a0722065c0110026032a030c06108ba01840d281c314ea0cb219ac6a11a9d0cb60d28ced009d070e03081fb034a013c36b86c907b2070c55e864b062e0b045b085c701820cd20e1c00b00c206941ec822107a6070c2f38754838703040fd80e30ec2171c36488ab1576192c0e1903b06160c5c518845315520cb455c43d3809e3334551432d8dca07b441642f78112079213fd04d048d06a60f689a6834b1b2485e806082e304dc30140e7835202b2030c27f009e039c03089fd058a2822073c17108aa039c0b8c27f034a0dea073c06102e21b24073800b04fe230c36783d309e2219c35d417185ee05c41bd42f787ae039a16cd0d3048d0ab636e84a520e909fe1ec80e781ce013c13f82c312f908b62549141045a1dfc1518735187d09fe03080e713f908b68a081cf9f1e1a7a073c0e706f5055625189e281cf039c0aa8061009e0f5461a40e781ce0f640d240e7809e0fd416189bf034a16f40b883490d16013c1fa82c300c216ac26981f10dca073c1a28985193a0714423884b136e26cc4d8827f02ea04c407341cf8b7a0d2402782c30d9216ac36983450baa0d640e98305060e26dc4c289b305b208a405d827f02ea0ab43ae832c834b05c402783f502aa0184005858f17660d14364864b06160d2434582c106a21b3c2d586d309a607c43728a4f11fa2a8c47f88fb11f22dec0e285c504fe05d45d08b730c6204c40738b950a8a18540d282f71759069626985d70b29039e318835101761fa43af881f0fe20ab45ea86530ce219d4116852901cd05c60d283f502e20f6402782c3137d06960b88155176505c60b883f502aa01840d285b90b7a16ec1ec81ce87db12942478b8285e742bc54b41cf809e0b0c00586cf0d9216ac17983ed0616262418a89c50dca07c426982c306a226144d989b1136e2124426866f0c6204c464480bb0a461fc44dc81cf08de05e44de43ed86b207e41a542f385860d0c4c241a5809e0b041a886c90b1e293c1a18aa30b8a2eec37281f109a616ac5bd8b730cde18c43f687db20ea12945c34171831e1b9402783f505820d440aa806100161b3c364817103fe192c185834b038a140c2dc85bd034a0bcc2ff8ba317322dd405d81310c062ec40c583f7090e3f7c2d380f707360fb41ca4603892205dc7d845ff8dca063c1a5804f03e212a483a87df0fb61f743ba87a91fea20142ff860302de20340478ae08c071b3c50a834105b2180c62a8b688c070b647f38c5516de121c1c0915a8bff12a4372805705464432179c6cf0b7a0bcc2dc85ff20c50bce1a8820f0422238c48282f311d517fe1a880270056241c47288ed051e0ba4179c4a9026202ec4328340834b0c2c37281f10d9e1b4c18a8899154e225c54d84a920c641d417087df05e61f1440c8a9d071e069489e4503831e1b241a583250c960c2c37281f109a60d442d588fd11f22eec55184a90b8a41d44d48b730fbe1f6c085863102621dd440c87ed0ca644dc38a86690cd618144f04171831e013c161815500c2002c3698c3502e20c2c64e8303131221341a5850320c505c62de86e503e2134c02782c3001616ac4e28989109221344db8847109612a483180bb20ea17843ef87db10321dec8a089b30a0626c4318817117a9140e36486d3062a0b841ac81d306090fd60308b3d07ea0d240308503147917f61888b2e8a0701841fa86e503e2013c1a28b3102ea430c59944659c420a6471643f580c205541fa83d9167d0fd60aa806108ca0c2c18886c906b207e40e9804f001630d459786d306060c1446783f5069511960aa806108ca140c59e8b41135a1b9426985ab147a0d0c5978631166208ac8b187da8a071194027800b0a0630d22ccc4a9213e2032281cb3d131209244d68b410dca16f40f485ab09522cbc46688cf166a41d483180b50fbe1c1c60e88c90e091196364859908ca013c364850303f20d642eac3151311140e027800b0d921b4c43f887d0a06418c18a835903a621cc1a545998b1e063c027800b0d921b4c4c4831506b20c0c0e9834b060a0ccc170878b20c61c7401380a519c1163e61a804e8a07260c1668a2c88cb290c26081f9062a0d620e4c989009d071637281c482bf0a646ec415586f6018430183d700c2013c1628b3d0d92180c325830b009e0b4416282cf19de17142cc8b2e81a70724495881680c30184069815507ae281a0aac0d30b7e2824069804f05a225f2069c37b00c2034c0aa846507ae0d242df8bbb06862dec337834d0dba17245ca84d90d9e16ac0af89c116e607bc05a863102621fc43d881cf02f22eb425c8b97195d05560aa83d701a60184232415581a601842df804f02aa2ecc70b8455068a0c2c0af8b7b13822dcc527815b02ea0244630415581a601842df846502be115470b830b16e6293c5dd8ba10dba05520afcb2502bd11962df8bb287f70a8414f8dac86f316342c78b8a82ab07a408786071039034e37180610b7e170c2e4800b0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e404249a984ae3702061c0c3017a0e6a146c70d01590216076828d010a0af2359c53923bd175e35985d68e8b04cc3a29158934f030415e499d8af211b2438c04f0bbd21be32289d88adb15b43be483183fa20c241dc1af099520de018836e873b15fc23c839c878b021c1e283988fa311e4415415185560542329c6531f7d0a0613482808e9f0aac3a74199855606623d7c81d0bd918f626f863c88e7129481641c7870619dc0bc87d708e61f440e387af077d208e29e827a87f30fe424047b781ea04a4095816321211dc61a781310e711b7e246838308e741d486c847282e31b940b843318dbe0cc23abc6a910451be629591e08c9b030459082bb03ca171c64342f78516021417b42678ee2099a306cb7f112e2e2a304c87110de00b22dac3e12279156e1de819489ef386c3278e1e89a31edc0f2409ba1d2026a235c5310a5614d47bc446994ce2ca42c88c08877b1464285859e85b7083c41d422fa0c6177a0cac4f10ce9054637c822e82270b6c66f8195190a047c0208001000614ac1ae837302261e1c3c687f302a2327c40e8d0b134e20dc6688273077a33d4943924d1962027c68343bd832a32141d283a318a24004683415199be1b5c0f184dd09c208a40a8806f073233d41d283a300f6314468385b519610b6e0ca8c85023e337c20484f7082626b46854113822630ca0a8ccdf032a321408f8041133a0d7410284d700b633aa089ccdf000214ac0ca8c85023e01041b88787133a0d744d4811319ea4a1c2598cb118a201c6103807109ad044e4d48cdf000214ac0ca8c85023e01041b887890dfe1e1c7ca80030226207412e822f174a0b2c2ae411393521e2437f878d0fe61e4439287870f6a1bec66f8195190a047c020899d0002000c295800d1836136c26f8d0b134e0b6c3e981131982052c0a8927719fa10d41f883ef08d211ac230864919d6156c304837d0dbe203216dc9a91a16269c3c687f30f0e1dac37d8195190a047c4ce80010006337c295800d1836136c26f84d11dae1834307814b03d219243268461086a49dc6758cc106fa0eec1de923f05b61d5c16e49ada4aa33f21b7c0d71005065666f89ad0b9a30cc29c836f0002109c001919b032926b661989a90a72010c1b784db09c20f7406682611fb913de20e841109ee31b240dd0eb103526a602a8cea86df26a44e0836f135a270614a8cb0935b26b414f8c50935b020466f89ad19820ccc07689a8935b26b4685899d134e26a420e803f0a6e03b419291af05b926b6636829f1359204620887f710221d724d6cc51010201148f149a98542341a4cec0eb01d226724d3c5e50bc62676660927719f90536370814c932f1bd42ef47cd892a20ca3e1c1d306b106263e687c2830b06240c2802c920319f424346838316240233fc67f0d06148a4c1c017005204924c0c047014925d628785a292d31bec8b9492b8e960652220cc1721b6110248ac53b2371241631d86d88d7b07bc03286bc8c7318e433248fd932e0a7c14a8ddc91f73dfc12348f98a32142c2d348eb91c6266c472c0971309238e04980951469231619d911290c716fc7d1886305710b9e2fb82e6917f142432348ab920e225c477489d9cee397c1d08e6a9137006c06282451f45225e303837a90cf03dc433839a90fb17e42fa86d890f3105c20e8e2890eb3e5c8f44873a44203dc433c0c5057521967078e191bfa481c7094863818a0a42425c5750b4d17be18a86468bdb17bc2f686d88c4b14fc312484982360484838484789be13742708b8f17220f845c646378c6e18d429148418de241dc31a86130cc919ee373822a8b7b141c28b85bc82fb047408c907103ca05f45c445bd8cf616f241fc7c51e862caa41dc20d057d20c609e816c8f8b1f147a7482d8a0a4732415c57f072d20962ba85a090471b3c36285de903f1224275481d80120002401c0550ba6149c1378802902f03f44114815891620ea2a7c57d0a9d1dfe29c877e902715ec52e480d89b249ba3b7c2090edd201e2e483650392009481d47ef8a72010c8d547e9882a37d23e2cf71082639f23dec411083a389a308c5350082107483c86108f67030407147b18dce201c83a454f8a9e2c723c5c52d00aa1cc20aac1ed021e0552399c7331a951e0e82b92208e6735446a28d151a52204c6a0470b85561dda138c733141e1c2a133ce451ca61044725425981d6104c76b425184362a943d9424d84b209346a68d3d04b6350a126c25104ce09346af425184a235d212cc78304e209641328e848f071e0c740825d1d3d1e0e134824f1da11dfe298852b1d8514ce29685330a723d32128c2511aad1dee12890c68ef300dc7f0477784ba2aba3b8c771083a104c79147719e321054788476d80b6081403d8ff88ecb1d946988d33082234ea3b2c765083a104c6c647659b0610546bd475f802a484a3aec5e30c1d1cd603f80ac8e6300d465a406d903600dc0364729808210747f0471583da42fa383d10522b51c16188881c8d7f39bc2088e5a833f07a40cf46a1890a101a21ec62f08790e3e3728b7d071d0f0e2bd83c3072d1a7e25d86ba8ce307cc33846759be6449c41583b3075e3cf2338c0930f7919ae22281488ca70414897423180b608c2198c58b0d3d073e0e78330897312e4855461589261b0a302c4f11eed03760f980dc8bff201434d45a98b52) (q (ReplayFast.packedGroup 6 0x5e405981f312c2037489787e7122e1dc422988768d8317a42618a4d0d821b7c46f82cb10b91b7e0bc867709aa29343f0834d06f602ec1b2848d09ce1f9c3f186df0fe216ac2d983c911b22114058881503e6234446d877108a621a236fc62f0c622344165884e8d832374165885a8bd30ee41ee455f879e130c2f48349014a1f8436085b10abe259444789e311811b064b689671486238230ac3670c5e18c448845e989b21f841a6837b01760d9c497893b1282235449b8815091619dc4998bcf01e344bc3ed80f11219157e0e3834d06f602ec489861512ad130e3f0834d06f602ec4a5895112a6253c2698815091619dc48784e70c621f8c3f885b3014a235a20fc061132d0fa61b28367090e486c23f43779eda3d242088f76821b0ddc1f48ff881770dec22c844d08aa107c05d89450a3a142c28c85130abe130c4b0810d12ba1e5c3ed87a90bd224cc4a687d9014a236a2f4ca4d079e2a5446d45958a561fac2a490188987115420f85190a2602ec285851d0abe07c44a2810d12ba1b942ca8489098641d444689330fb605dc3d483d9079a21644a680b507061b7c36083be8b2b04344ae840906ca0f344a68933091a0e0c7a98f391b0a258c7b1441f92be02ee22c80bb10d5042e3728594817704cc5528945021a233c440810b11ea213422a88f70dca02ec301410d89762972085caa5003200ac09188810c5e04cc0f4845511ee01e4372883d119e2514345840906b60f3c4768aaf083e207c1c7832f021a042c25d85e30a5223d430785e90c052abe1858aa98dde192a552c3491289207e09983670dca07c41c7914f0c02315a20fc3670dca07c420f81590c021cac21a87df103d24661b3862f1231258e4b187c0928b22d42858019128a1c740138519014a0a3c28580190b4e02b41ca4a5186260dea4a2c50b00321c740138519014a0a3c28e861f14a223e44a24a5186ce06fc52842ad83e20ab24afc44d12bd244e1b3862f0c62244a2adc3650ab5065606c8194921f0d9c487912f1299213e1b3884e923318c448c48d186ce234489788da953f19b434e491192ba44bc48845ff8bfe1f7254ec24505792a5616588588b3f0f442cf4a798d06132a404c38310111dce40287728fef14e43fb48cf86a202944674a7583ba1b62533c0430a720e8481f8bde94c714e456440bb816a02ec4768a4d119d02ee05980bb109a0f3c4764969805600648ee45998dc216622b6c5490ad9258e4b487868c5714c431548d58b6616c446a8a4d125108c62a6823092332464897896294871234536490186ca0d9c4804521866625ba052c521014a03647f249cf812e0ed225bc4b714b9148605281f70182009c28c9143148614841a19145139d290e013851914260d0c4e7c29100c24292052c0a5139e213447f82d11169273e44086f50a1614641a4909492e70bf412242c783f24512052c0a5058d25be0fe8317027a273c1824865862e04f47db42c7916a219416344ef831e132a052c4ef031e009c00c80a50a16009c28c8019068a1ae4148871d128b0e5445a4913922644bc4af48cba25e243245dc3831295213e427912f10b11e9e37284e689df21343d3834909dd1f863f0896f0dce25ca3f0c6e30dca25b2277c4ef03f245143f083670a3a142c30f843510ca142c013851900320d941a181b90522168438e88ba912b113432348658a16146437a909489df2194523851d0042009c28c851309de16fc37a834305221a2443182bb048a0bf484944ef89de225416688ca912b0b4c277c4ef112921963f081f90f9e147428580270a3200641b2836706860a4438e88650c3e10d40dc85a1117719d41ca88ba90cb07e489d47e1928a291c0fc851d0042009c28c851306921f842df86f506860d64148868910c631cc15d824503b6078c53147e18692251452381f90042144c3f082451fe221923f0c0270a3225141a1829105721f840274945948e07e41a4914510cb1474285861d004e146400c836506ce02a42d38a430cea24dc4a48945117612543038f77054621923d3c0270032029c3d347e1859a13ba3d3c7a70fc2142c28c88f914ba168c37786a9068a00ac01080270a32144c4318291031a091483681d503c6077c1ac8a6385fa41ca52ec36506ce48a23f0c3650fc2297428580270a32168c2d383d5068a0a4483681db03aa43dc8a288e7110223dc47a837b11c6015a52ec67512821bd48404a53870623d23f0c5cd0a1614642d187a786ca19d447347a39c32035c6c940b98f461e9c3d487e101720efa528c1b90869071e24681c6949b17241b280c90791291e0c090f692d712ac249896a94870d9433a892e946712344974a23863218ec18281d31fe108be2828511045d28862fc83fe943f1bd43bf8358935f2c5c4d74a1d83fa1bd418b835888fb1b6423e8a10942b1ab435386d8942707fc7f84a1190fa1012507cc77067a40424f2c6a91059278e0ba8ac293c307b42488c4693b32b1453982c915f9275e25481ed205916062c0833b052511de23b86889353275c125c24b1351275e6e582631b61275623e843493a715cc2ba86d88077069401d49d18a72435a4e7c6c706b1272e81d85230af20aea4e4c15b1411185e87a81c90c2d270628391b68eff23141aa86d88c2f03dc15c45338a661dfc75685271d55184e30986170a4526b60ea82ba810b) (ReplayFast.packedGroup 6 0x42e06c80b3123a0d1c0ca40678042006406c802b004e1824066837b08a624cc317812b0176068c49d82ed04ea1b941b38365016624743418887098e042c7aa8f411b121f7c02a8067103214d429586508347113c0d1812b81b202ec095892e8347065406c80b3123a068c1a38886834713c405d80d9125e0bb424b818f00560084013801906ce11743048125021e39ba0cac0d91292065436f849505d906560dd851d0a1602ec30e86df06f6181c0d183bd06d606541bb83bb0dba136406c83670d3a209c3f6862f0c62232c06c8932877b13c4684437789e23d620d1c1a311ed0a4e06c893a8347241c0d181bb8cda0bb20d1c37b120e1b7c25087a70dca43f41bd81a30dbd065636f837b034606ec06c893b032a0a4c176c0d901660d941b3891d0d0624da149c37b0dbe12843d387dd100a1b9454f41bb81b21b02095c12b1f05068e303819581b225220c4c631031104ae06c80b306ca0d9c341891c81b304ac05d8195052606540d1812b01660dec05d851d0a160d941b380d90c3a0ddc26284cf0d06249430382ed1ec23cfc82e8413037639b206cc1a3025602ec28e850b06ca0d9c311837701b23cdc79f841512d2395a06cc12b0346142c28e80bb0c460ddc1b28367077a3d8420e8e6701b2381c1d886b91ebd0ef61b28411082639b406c86b907a10dde1b283671e723d742088f6681b306ec06c436b86ca13c47b341a3834606561ea8194834704ac05d81a3052712241498a5d06d5068e059836506ce0ddc3418923077a0d9c1b28683016612fc44181ed120205bc1bd86e509ce1f747fa836706ca1a0c44188b9012e068a1dec37b01660d9c1b283770d06248c37284e70fba20140ca812b01760fa449286670d8a1b3c303869b0b0e177a1bbc195079a294c4764195832a23fa1b5c4ad095616d444843699e1e37aa0cac12b01660dec05d851d0a160d941b381950c5e18c41bb86830c2a0dac4b5861d077a2464303858b06d23dac7a8859f09890dae1bd8195016618bc318836b116e02cc1b5875086ef0d9c490912f121106560598195116a0dae16280a5068a234a149c49f092625920cac19506f61b8c09580bb0a3a142c1b283670c3a0ef4149868312d613141b4897109ce1f7c40c836b0ba622ac328436b86ce0dda1b4c6070b750a4e28e850b017618741bd86e3025602cc1b28923124a1294303858b1ed63d447bb8293098a199c1f44195832a156c09580b306f6009c00c8e1706160da460c892486d3162c06941958166065405288d3058a22e21adcf471bf20ea479d41958a1614641b283470b460652095c0bb0256256c0598345123d04ae05d80b3123e04ac1a1888a825704ac05d80b3123e1474285868b0c3a0d6c1b383650d06255424c80270032063c26684af0986029c1ed83bd11563dda095c0bb0166247c345836706ca1a0c262851d0a1602ec345861d06ce0d94059891f0d06255424c88ab02550d6e2c888bc816702cc36f42ed86ca23e47b54293894a0e8c2ff8b3a8257142c28c836507c102ce47384b70a3a142c05d80b30c3a0c941bd802b0042009c28c835b0a260d941b38607095604ac17680a50526091c1b480bb06d6239c05984cf096e0dec303851d0a1618741b281bf11f20f4655b905d1e7e0eac6fe436b86f602cc25b88e702560c94015851d05da12ac303850b0176187401080270a320d6c289836506ce0294149824709e20da67b38f6f1e963d647838eff1dc217ac079836906d615342b8876c8257239c25b84ab06f6181c28e850b017602cc30e802b00320d9c1e885e9148e04ac82d45e989e20f441b3912f017602cc01583e910ca11822cfc50b0a320e0c1d1890f0b3e18121e8c8e7096e12ac1bd86070a3a142c05d80b30c3a14641b283d107c33d9c7a583a30b4e3dda1e8c367225e12dc1bd88e70a3a142c05d80b30c3a133426283d1037e156a1e8c3d111ea12ac30386dd07c225343eb87cb104e2ce21f0c4ab0cde0d941b383e10f9a3d147b087cb0746209c34d418986221efa078c0f103121f322dac489148e25aa245c34d0dc6122a261c3650ab638241e888ba895f023c049855b07b6215a256c4af096212b44ad44af929212bc49744b7920e02ce0598367097e036425b80b315c2240225bc0b306ce12fc44088e7016612dc1bd84c30dca23da261c0b3120205bc25b88f70ce22132059c5e911ea19dc059834d06f602ec49783d509aa00ac010802700322504261845d089e1f1c30485b512651b061e589288bd323d405980bb0d8217a41eb83cb004e00640c780a709360d9c4a58855012613c436183e11c2117a647a86c1093602cc05d838307ae063c015802700320d9405384f108ba382409280930bd2215a360c8f501761b04249834911151b0647a80b3014a0d2443f8a6d0d811b7e05d88ee8d870f2c227894c8d830f2c44445e986ca0d9c79c8f5d082639a22afc4470c8d130e371836711aa1fc43178631119624ca245c5b10d8502ce1bd80b312ca230449b86e513c60d2444740b386f602cc372834911ce22d44f1888084eb122c51940b3816602ec4ab80a511be24ec2498a6d079a2542078c3e104e902ce3f0834d06f602ec1b3855f016624bc49d894111aa24dc429881509a6122c33b900501e224ca059c37b01760d9c2f484c3149a1b044ac896d12ce238442f881509a6))) (q (q (ReplayFast.packedGroup 6 0x1242261c64921ce0dca25fc043085a044a127c03500a6093c03544b98e261f02257c52b09fd0dfe06b80530a561c2c5d283a506fd10063c987b50d29065e7dc87870ed603a42f281970a6a3ee4200878d0622470a256c4ad008200dc61044ad98ca00cc61544978ba6338a248c5790d6a1682215c5e30bca10ac641448f89be1374662924f1a0110ae93b8c7888033ee40208800807f00fc3bd428389be137407280eb0802340a118c5e10bc617948278cbe81330ccc662404381320d2402141dda39e09120ccc0a514b6123c52a40a5892212a45f440438086136c26e82311715026602184db09ba4a2202cc5170a12168a021c0990086136c270800100b20e8425783dd019a30ac66c8055033232a42bc85a30a7a029463e4199800209bc1b084df09ba081c03d819918fa047c29e80330b4601a428b870909ae0394075840719b90266926849680b3000402184db09c212b466d8cf9075e14ac62683dd019a30bc1378059195a15e488d82a90b461ddc29d80cf19f6015420b91e080b30004137852b0e16066406780091902015467d811f08364782021c6d70d96177c04c84e109ba01641cb8cdb0132138426e8059072e0ebc0218c4c8337014c02a80ce8087000429584e109ba0e5c00185cd2302320413180430aba1fe43fd878f0e960dcc3c28419082e10ac1bf4199806a0a543c282810e820664067409981320e841d38ce281330ea404c91810002000c1d085cd185631f413080350a5a13ec2ae4059895e15e42bb850f0a2e146c1a38059195a066c0ee8ce703720a0a25bc01123f10a0e257836d0a1e146c28b83470aee01642bc8cad033600042b284df09ba0f648fd840719e6103c66d835f040e01043f585950f22178c3a58cfb0f0a49ec64041dd8a1e146c28b84af068e15dc02c8579195a066c1ec80aa8337122426d81d703ba13746268007052e04240cd81c113b628ea02cc4af0752016404c41999f2a066202cc3a106c212bc00085790a2e137c26e8ca9040e01ec1ec805923f600bc0228047080e0db46158c7d19ba336402a82830f09118e2f185e519ba49dc65d4059874212bc2bc8ca9040e078c836850f0a2e146c1a385cd09b6137c26e83d923f602a4203801b19ba118c02c8ce5103a0aac5ac84a516b901661b080010006143c2b285290bc61cfc39d87f50f76157402c824904c6095c08f82431d0512be24b84ad19f20e8467144ad875a0e9c66d449789ba13847ff849719c60ecc6244497875a0ebc62c447988f227521f7c6f510f90fb6075841307dd01d629c8043082201d2118c3ed170a12645d54195826204cc118401f803e0652113c7ab044d02360468583051d125686980e289270284051830686fb476c1be448d81d60fc219fc3bd067e0632073c6cb0d9207947c0813d060e1c34123407f80fe039a245c66d091e1fb43ed8bbc88731b4c3648664880710a420142318ea608c21f4c56309e6158200cc01913950f8600c8612845f006411743db803243e21dec0190cfd061600c818487770064424438580323fea0bdc01902f50dde00c884086d7006431b417d803205f20fac01903e90d9e00c914c86cb00647f5434d803240ea1a3c01920ed0cb600c90628447006411141438032050a183c0191f25050600c8140805b006401642ed8032148a15bc2b71f150b6e14f82a11bf50ade14f82a11c3d0a4e0f6859884eb1b943ad422d8816299a113c499101106ee33e869e83470c5c41841958f36005a0bcc081118904de00c82a9002e41c2095c2cf199904960f486d08217123421c40f18dc21e7206cc211065902ce370822c814f16c439640a584d21e2a014d1930b9d005e466820d041e2c8400b402584160834138401f8416083413b4017919a007c00b83dd041a083c7e6401f8192172416d4017919a0844014801f004a083410780170ec2458487a8fcd056e1b4c2d586cf0162076c1c28341014a029c05984b908ba116c493891b10a224fc48589350c12250c26c834d0cee05e40f786e3140902ce10680250c2d029e466820d004a185c4669161041a083c15b81db0d9e029c466876122c2083487a820f056e02c43698385014a11540ed86cf091202ca05dc63301e102ce108820f0682249c442891b10a2242c26c817503d602cc227893081670844107834112360d34496851f005210dc09b904b0e72121c3ea88331269029628688cd041a43d41078fcd22c21b3c15b81db0a3e201c1088341014a13c4053c51f0052082c106848508aa11742278405130609c413b88a711462294430887b021e1552052c6cf0416083425c8455089e116c1388277114e228c45288ad1142227c45484930c5e122a033c6590cbe1b62015c1ed094e024c2d44027890e120433e84ce804314d41b94019804e00ac00c80210a260294123831f04f100ae03388988033006418c80268033009c37980a5003238cc3e1802a8033009c379863b00321994113827a80cf3b4c0528e3304e100ae31d8306804f009c06c810b110d009e06c80b3123a00ac05d8027029600640c7812500ce07c41bd86e5034603641b283670d0624bc263810f094639bc72d8461082244bc382890c80cf068c14940278346036405980bb00560084013801906ca0d9c48e893b05da1824341827508a604ac03388530216221c26380a71c22024445a406780ce) (ReplayFast.packedGroup 6 0x138408f924b1892336c1b0807302ee108466e80eb0002066c014417780e20024273811f8086044c26d84dd023e102421684211892338c672900719ba3f2423180eb0e8e21b43f98780823f010c08984db09ba13141a484c6813f30ac0bb8071183e027c08f87910e960a7c10d417780e2001c60f411f8fee1f24617924d187501c60388043022604442108c31085a30f42f18c2b0012308c03a80430226136c26e868b037e132a088c0432516044a04fc043022610742098c3d050a30c2038c009001a027c000819b0006136c26f8111022a12b41b68117040614b413485cf00e21d043a4874b0f6a047c23081518c92431a08fc3610086044c204842d0842339466e846301d60fc439e838d0df9045e021811309b6137463e852b023e102421684210f82323c64187910f1a10ac07587250fe6183c2388116823f010c08984db09be137423084c50c92198c3458611191d045602183eb02250446000819b001a00240a58169095a0db40678269232e173a067c043022631f4295825919060a1493b8c8f09b231e203bc04300ee044a04fc4b3001230bc66d8c8101330004038c539033609a439880cd0a72136c270800304d2173c3a186ff0a85016e37f91e880a305dc4f0400d801a30a40048c7b19920424000826900b61acc2048192801b002463d8c290086044c26d84df18c610bc0068461029633240288cd700df000440e824f0b9d0146021811301aa333c20886b304d20002006c649006a00040018269218d0026004800d00861084089400980a201bc66780430226137426d800900a201bc66b800d0812178c6648535085e12b4010878d0fe6183c345809918c501be00684570086044c0068421081200241bd8001023e193c61e8ce51a0603ac421400d801a0024028819280d730f46188411185500260008043022610b4028811f001a016c6648051001a047c02d806f0086044c1428cdd023e03ac0a9800904ba066c01980430226136c26e806b0e1e1c84088818f250901be028811f001a30ac02dc1d703c205b400480030086044c14284db09be010429584bf00b630a4618825b0826130c230405b8082075c0f0816d0006136c26f819b04ba118432490430ff21c443c7806b0f82054c2098cce80a3010c089805b085a010c089805b050a01c4124811f04e6014404f80010a5601041ae82050006078c36b82bd09be13740378c310826211c5ce8b9b166e0f9c1558c25250e30bc1c1838720320dd2037c04302260a1429580410006137427084b90e26104c331854722ee145c68083970c5633ca02dc0710492047c1398051013e000429580410006078c36b82bd001a045402d819b09721074141905906fe413c92c8cd30a2e140467d80cf1971016e124830b187a107402d8c3d0a5601bc2f28e3909fa1ca208ac071023e09cc028809f000214ac0208003081212e461e809f00e20004295827300a2092408f80410006102425c830b0086044c2108c3100b7178c075852b0082000c25c837300b63b5c39487870f221ed439283ed1f6a07a43a240cf86c2081403d8150813f01c40f186d704e60af402880010d96027c8c085df092e2cfc1558ca9015f14042839022813f30ac0f181d709ba13840718c49013e035c92589bd136e336c1c189b480e3409403890ad013f30ac62480010dae078c36581d701c6177c24b91d480e34094038409981d61e4439284ef022d01c61ae90ad023e000403880991876307c1d880af185e4a1c0678c25187a081c14e856b013e178c26b40af8a560104021811309b613742b4809f01d6104c25787910e4a045c0c784c90d161adc4088c3c813f0d740218113186201bc1429277041230f41188c2d083a165204cc071023e01041ae90ad0002066c04f8c59015e026467c848f074a01cc10480e921361df2057d0ad013e3164038811f03c6075c0678d11083a038c06b89b8813f1374270809f022a0e5c28380ae822b137427080130731033e26e84e122ca151c0098517073d027e0218113241e00040cd8071023e01041ae809f0716496420e8205076233ec141877d00e6426a04fc50b0001026602080430226136c26e80eb08261f043c887250536045a038c001023e01040218113081210b42108071183e311462d8c4f0f821e443928117031e13ea038c043022610842168409023e01041ae90ad0002033c3c387910e4a0264943809f0336045465b8d0101d601c208ac001215a0d740218113085a108420480cf0f0e13fc04fc003187a30c461d8c250bc6027a067c7c10f9230ea04cc11f000242b42048043022610b427980eb0a5601041ae800309be138408b811503d2064404c8c3d181630ec61785e30f9215a440887870e7e1a4c346820511e2033c4744099881201040758117031e010c089842d0a560d740cd87c10f0e1e343b580710fe614346888cb70bc61d74394868b0dba073c1a582dd01311436204850b8f8213fe3c486ff000620a227dc7c10f1a1fcc29580430226136c26e927d0eb913ce0218113084210248568001000630c468087c10f121bfc41440cf901a033a273c0432492044a26cc5351c71135e29380030e7e1ff48c244b984ae12e2037c4df09ba309c9278c3080b7016c10280eb00060d7c26e84e10fd616543c387130aca1ed426b848d00de0e341cf8c2e849f3f6412744918a76)) (q (ReplayFast.packedGroup 6 0x127c51342db85b62652038c277046a08cc11b827b228e3f94030870d214a059c03881ff01820aa400b8343070a11b41f9c5170c8d01c613b82351fca03040ff914700c2429438688c504f6059c18e8355046608dc114808900e21d7c28f87af0c8e112c1f9451f8a82147c1a584f11dbd01c613b82351fca07fc8a38061214a09ec3868167063a0d54119823704520224124807087e7188431183450537141c236407180c2429438680c10552005c1e780f70ebe01c43d78647088e003419c818d069611b435b850705360fcc311407180c21c34056802f0ebe03048528071118a03342a0851f08da145c3238437089a110c28cc37b0a6e14643b245378a46280a28cc5330a31148e5b58c37173d147e154801705120ce4176800d0c7a05221fdc3fb1b360a8c716451d8cb61984014451b97fe29845fe805717f510be2998ec31d66353c2178eac8a33146c39882a100aa146428e841d1e65146e28d87650f7a3ab475188031d5514767bc8d99042a3d6a28cce7b1a720854731422d8a3208b228dcec71aa23ad44018ec48a33144c0f0422d9ee63d447b58f0b045a3dda289c41d08363d22286c43508c1142e70284111bfd13fe31e84f289fb021415c44fb8af20bb2279c2af09b203b400684ef8046052226bc295053e1acc6e944c99d220a5c6e044bf8f5e407a044c27b063e01841aa84c9097e09dc11a8233046e3f3c04480c909ae1694354802909d7016432344e794122ea403c8bb289bb00a41a080770c8d136e5048ba922a62eca26bc44f07b904d626e89b905a22e82044c31f063a0d4c15d85790112136400681490046136c14840898af20d4c1aa844d026a012c26b808909c2003435484470051135e15480170522050426b44e186a6061c14381c1069504d61a990f1026a0d0c26fc01301d9137644b8bbb05a2271226dc34502ce22fc60044d98672022407644d786720032268c447029113267f284bf84f60c7c03084bf0bb21692261c2dd05a2272225fd261214912e635486af005112ce137837e840b0c1c10244af806e14ac41a44ad8b4e19e4176449786d61992059caab151a28c455d80b3157d05de0c981770b4d123e85a871c88fb35ac0d28ef686eb349470d8dcd1bf606960d282c506e9022e045922088e31cd457043db8b8e0f6a231c53d180110f62828244885f495c3e0442b8aa225ca213ce3b1c7e0e8471e440d81060e6c056850f1ffa102e006814301a90fc62c78f1a87df002c81143ed88d601b20bdc24502f6050c00643eb8d9a1b1433243e79c423a540108e8680ff038403f43db8da61b2400580610ae627bc1f08664878f419c1ee41a586ea0b443bb407f808a069403f8202873f052400642f18a760bc21c5c24701aa05fc869428b8a02143c040828b11e609dc18a8247002229621bfc52b142d0dd6029854b04de00dc295874d0aba0b0c1e3436d80d6091a1b2c06b05d90bde07c802c85cf13ac86d843c85bb26e44be810f13090aae1bd85fd13f90a6e1de847e850b1ed45ef428385420a6474742658a6e1ffa12fc02307b5097603b82e884b70ef4242424f8cfa063206dc98901b508c60a9826b00d9086e383910e827f04fc083421983aa240a103c31504f108160fd80c10019080e02f805d00190796294918883c709bc2a58712804310743e99017004107860f081e31ce6105c72c41e38816103473041e18d7e39e20ebc2fd05f6059c044800c839f18ec5b641b187360e642bf8482834b0384038400180020fba033c00100cd066e00082e683330004602403b800200ea0c9c00113a50646000847c82fb00045084177800228520b3c0010efd05860008a1e82a30004268413580021eda08fc00105ed045e000864c822b00042e04113800205f2088c0010349040e000887c81eb00042f640d5800223ea067c0011209027e00087168133000434b4077800217da03ac001036101c6000836480df0004081406b80024132021c00102cd00fe0008160806b000407a402980021b62006c00103c900266c28d79075e347a003c00110fa3032001c9db0331000600080071856000c60f80090d6610240884009884e001a001c007001a097c0008c2b0006001c3f786b3074a01ac6698c2e8007010c089842d026a000a000c03f001200340038265006a0c2c0008a630e921c44014806f029646f4678406f8d961b540384029801a001c13286b309ba136c0218113007e1314345800906161b2c36a8029083a01bc0a580718cca4142037ca630e921c4401a8043022646f467480d518cd000626e84db0086044c01f84c50d160024006800704ca00d467284630a6e08643a387f30c16193c000403f8012003400382650086044c204842f0d6631946728153001a001c8ab819b000100a62f180748013010c08981350011000e0eb81e1001a0c2c0b6800720a2000440e836d0c92000c01f40098086044c006800704ca136c26e80090d6610246874009800e0034632815300dd001e0008009184600340038c5d02a6033a003c0090212001c08a8c40801b00240148c7d00e200240148c411846003403b86490cc6001c647842b083a1de203bc071001200a46208c23001a000403b8c5d0062033c0a581168053027c04c809f006a00340218113005200041b6800304d205a40a88a1a8053027c01a820300e20024021811309ba) (ReplayFast.packedGroup 6 0x16fc15480170052052c1a284ff068d052e91285090abd04d63b9913681371aa419d834a80db040c21a4035806a01b404d8135056e385c1e3413981f60a647778d651dda016c7784135818242941f78938813f13dc1518538813701b4132803504920aa400b8b25056e09e411b809b228a07440ea82bb001610e41a68075205e0d2a04dc09b00c20aec0ed81d5018a0d644c086c50dde0d2c1a0809f043202ee22c80490c4d027e92d80ba81374294364864a80eb0aa400b80610b860f8421c407383060d0434282ec80db00d404f82c706860d24039829b208a07e4592826504923f9412f8279046a0abc03640738a7e27043cf871c80db063c03a8073029605b409c845905ca04d41e8809b05463d446cc846b01ae01b204dc3d11936052c0cb837a80e70cac19383fb04b20a8c01c8d771e2e3cac78f80d70efa01cc04d4075809206ac006816300ea0544226812884bf00d404f834305363f94163806106922c94132827304be004c0b382910a1e145c4e086470462113409a423187b604bc15183f31ef104be6fe8e1d034a349a04fc37f013e09e207dcf1b1e2e35dc02d8f2a81cb37ec6928e1b00b6380a04fc2b1006a0dfc592826507da04bc04f917f0a7e1c7400988c500ce092405d90bd0dde422205dc32b0ab6102405d82a31e2e35dc795852b01c902ee6f28ded1a3614ac02d8de6813f00d415883ed04ca092405d82a3013e03ec324832108ae130c69c80d711ca105a07dc2a3006a04bc1bf8b2504ca092407d90bd0dde116409a8c9b1ea2366473f846b01ae239411840fb85460cac2ad8c9b1e2e35dc79584090a52039602d8f1a813f02ec151803505620fb4157823706fe2c941328049013e153422b8049013e10248648509025e0cac81c925b06ae326c78b8d771e56039407d8f050c8e1f0479085e5086e47ca05dc03505620fb4097837f04ca092405d864906421bcc31c8457098619940938daf1b5636b46898da10c6a14bc2e9803707d21fe43c7837106e6118c1d6854323820cfa05dc03505620fb4097837f164a099412485550176116412cc32b09c102ee2aa803505620fb409782af046e0dfc70b8b2504ca0aa400b855b029642f40fe86ef08a60d2c09a832506660a2405d8dfd1c3e38746f18daf043a0d7423585d301d20bb45d08a4f17522ecc1bd8bbb04b2178420c81ed05ce16242a4876e8ab70cac26183fa8aab00d415882af046e2c9402490c90a12027c226864706ae153685e81fd0176151e377834a86af012481c819900460d5c4628028813f049c0fe809e87db3f94023828c86ff00d4592827306aa0c7c03082bd018a059c1bf853f01ea409c31183450522143c44a437f863e018401a8273057a03140b389a7063a2c9413283ed054604bc1bf8539098643d48e245398aaa151c69c81a51cbd0fce7738f51034a36621f6c31d006a09cc18f8061134e09940978b25057a03140b3837f09ee130c22683ed0522143c1f944f78aaa36ac68981a51b410fb687a834507ba115426181351b5d0e4e1c98a4e86ff432409385050a1222520cbc19709ee14e47028dfd1a4e38742a4803707da0dfa29cc64f0a8e10746fc44e187f6326c6f2841d0a710dbe6b88f0d1e2e3c546f2803306dd065e0cb855b054615346cc8f5b09c23de22adcdfd1a4e38742708e04832f193c2a3855b054615340cb8f088ab737e40cb8dde8a8f36ac1518e7a8847108c2a3425f8552005c38e85070016097c148429b8536408a2aacd9d054638da2a6cf510c9e3d322a5c413083a384a1f6c2d10ba60fb46fc454580de412a2a1cda11b5e10446d345418d6200a229ccde51bda346c6f384e188d6016a232c5451cd5118e6d08dad0746369220bcd391cf6398c2b68e5e87f7367c1518e5087b73b9c1518dce867f36a41518e76860f0c1c20c841b1e310c1e789841d1e510b6e20b8e4c84cb00d429e82a9002e1c7400982650b4a1abc15b83db135a0d6215bc273063e018415c426588c60d140764185830a010420e8f751b263d643d18214830b35f47a38f311bee00c406b8214818f190c31f82ec81770aa400b828706720c1c0064035806a09ea044c4c3042501c66a582951acd00d613b831d063e0184063835306aa2c94038808901760e541578035031e0d0c1a4819b067e11340a883fb081209dc1ca82af1f3e08dc18e831f00c2031c124853305b600dc1b987910e96012c0c2920f056e00841328e9d054636d20a8c1ab02a10cfe3108135056d00d60448071063a02ec232844d081209dc1ca82af1f3e208411b831f00c2031c1a98b25049214cc16d803700b60dcc3c8874b006a0fec0258185241e0adc132898c830b0d4c18f8355164a061407a864702ce00a435284e0830b0aa400b84350a82040c0039055077a061424240358552005c7d38199240a054401a84250a82004c19c818d067e411423f44658986049c1fd40bb84ee08dc18e831f00c20d545928071011230543868465035a0d0c1a481bf0a72419c8e281350c42419c03082a9002e150c01483dd089e191c28b85f510ce120405d45438c42150409a83bd07ba113c51080ba80b701543e091e10f120b4402d40bb81760b445d08bbb170e12ac82d40bb936226cc4de89c5137602ec4dc453986a60abc0b3846d001a145c2af446580e202aa109c21308c914de2bf80288a3f)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec1ac81130a8d00ae01580a7064201844cb802100fe3f94194407f810201fc1718179014e0c8403081fd004203441a181ad08da143c28b84530c8e00a40b387e504322a72068c0ab00ff0084053832100c2030415e856f010203a40bc802b079e0f5c03f90d30ebe03dc02d824506aa1bbc282851108a61d54174861f08b2133c8258a9717a20a841168a9a814f00ac01080a71fca048c37990810651033e100844f073d029e0bc80d1014e1bcc7f8831901de033a053c021014e00ac091c061029503ee1a981d6814f0aa400b8021010203040ff80d11426018415e823b047a029c051817a814f00842b7802b0a660f3c0ff80d10182284c03082bd03ae192c37787551c2e0f641a583331f7e118420489df154e2a845178aa306f62a642c6880f014e193c07d40d18056008409180d10566052e4cb8328820f1bbc21f40d1820e048c04080d08247041c1528081018207fc15e9143001a01843af90d308a20522083c02b00420ac44cb8329055e05e401081ff0246041c37990d300b5041e01082af03fe041c091c343035a11b4006850f190d041e010856f00560abc03f83230c961bbc3aa8e1703fe033411480810ebe02b4869834b005e091419c85050a22003430f80f3829210dc222844d0a3103b626784cb08421a0a074c2a9002e06b40518204810b06bc33a4075843e0884008843c806b171c03a402b804215e426c802b0d5e1aa435c86b5068a0d2482280ed090a004c00d8023006a01649118c4b001600a4042805b0856288c4b786451c2e048c062c4070a19026e3af89f2805715e401085a50b4e473c2df850901360d2c01582870a420c840fe807b02c1026e2df84d903f20d0c3e780ed010a31cc04d402b8b4a16fc1ec85790b4e14f437a83d504fa0d2c19d80290c5200ac16680c5019e271416680ab136a26fc4be8985136212943708097061a092c17a40c5859a271416680ab00420dec4da89bf12fa26141898275055a025c0f889b10fbe26a4149823b0e5610ac0e5869902b900ae2d2802107b20f542c380c50c922a9c4c789df154228bc54b89930dc212944eb910f012e06a4338814d0cd21f7408781cd0f4a00ac3bc83b6818b169401083d50b0e2a9c4ef8aa1145e0dec54b8797094a0ad404b87dd112e1d643d282a70d660eda04dc0c5001901ee2298646806b0aa400b85bf0b3a00d443140778cde07c4239405b80d6091201ac02900d6031c12240218552005c12480350b9a16fc04d906720da3f340ed81d503be0314114823722be265c37a87cf228a09cc25f802111fa488402d86b9068e0d24000807700f6041c025813680f7049c204807189ae1324074852923d201c43fa8ea71d523a5c1428ea480b700d404d90670b7e0f5483680c5132e48847e686f503aa45143e782730042457c119823703b603cc02d80730686066c7e6805d018a077c0ea81db21460aa400b804b005a065c08340738696132c34390b909b9016e07980350136419c2df83d520da03144cb922100423f3411486f503aa45143e784bf04e6457c119823700ba076c2e68249055207041a58f7b002e012c0168183081210d47f3807309ae149426480e90e66052c02d807a8307060c47e40f3806a026c83385bf07aa41b4062899724423f3411486f503aa45143e784bf04e6008447e915f0b9a0924154801701e60eec0de81838c1a082423084370305082614a829f1baa375c1d08dd283071324074852923d21fd43fd86fb0ed245cc16b80951a2903ce01a809b20da031483385bf132e48841ea915f0696049c079842914f103ce01a834b22be049c20480350136419c2df906d018a265c9108fcd0dea07548a287cf04e60084119823703b6173412482a9002e109422684dd066e060c29284d700e23354745407181d21324144807100b603cc6a44071899203a402d91e900e2351c68a8d4908021fd2074cdbb052e3a32010c0350b7e265c04d8fcd045241b40ea91450f9e09cc1ea915f046608dc06290a320ce09246078c15238e02ac05491fb031e0d0c1a4802f05ca265c37a84bf0b9a04d42048435089a000432381930b4e14940a5802100f60a541f180e91dd101ee6a28eaf1d2e3aac7458ea51d46179410480e906c201ec2b880550a923fe2010c6b3051200846a88ec500b63ad2144cd411d32016c74d414b8296388c14a8e3a82970dcc3c486ff0d66052a09ac289026a280a144c289056e0a541738ef508363be2173c419083a3bfa15bc2b71d52106c75742b78832107476042898c361834213829510f2388a141c2a105320f9c7454265885e0a543598ef684bf097c20d84191ea20a84757425f8506144c7bb4259883207820d3c1e1083a416a0cbc0a90382108423083fd0989060e2ba868105d9058e31e864105d905460e6802a829738948f48e2a813700d42df809b132e14f40a5834509be1c720a5c5bf0296265a06ec3fb01ba326c20e836e829714f491240dd87f6138464d836f054614d407d409b84f60c2c13b8235046608dc11480350b7e0f548af8997063e0d4c2c384d907b2052c3ab81790676231404d84f30026008c22686670252070424480dc826b148c1bd40dd82a20dec06e8b85176e2dc45038b9f026a186206ec37b03e6037481687df0eea0dec506913716e905464df837b138a25f40d389b882971364157800d0dea) (ReplayFast.packedGroup 6 0x11820adc021058a1b8c09e410b970e0b145994097804a0f5c010803f228e018418e8043068a0d540ff80e3017a2b841fa85b700b21ae435a86a90a7a494491084850052168c2878647012e068c226844302160b145ff8a2902b60782085cb5f148a042c5ad409787ae00840d58b8700ff293c04b807e83570b143718b33027b2cf459889e31479036654482c51561010e01283d7004207fc07180bf008608fc1a585a506aa02f457080d9043e088400a85070016097414780c306821a1c2658675152e0b3c083c2c11699036601080f880870084012803f04e6451c2d28043034611a41ba809714d60b1452240438b4a451c03083550042009401f80cf04e608c41eb831d03fe038c05e8ae107ea16dc02180d907ae01841a580bd020e133c2658421089a1a1c09e410780c20d2c2d281ab089a10d41ef8fe70682199c08384e6835718342308675022e0f142218fe881b30d2c046833b02ce2b3428785170c8e42e42658675089a1832021c3d706960c2c570810901b2049c02183410cce113408384da83472d3c1628bf0832f068c4b790c90a121c8a0c1d0c90356141406a417b8c5a30d20afc31f092d02ee0d180bb12dd051e13d82790a7a4742067c0f5204d031601585050a22123c1a040a98152057c70d40a9852e0a8c780403f83fe038c05f8ae104ee09ec123802b06aa0e544f2806a804b008401f802511e60c540448e17008e49ec34880a7015647ec60780a903f206e4041902306b204440d185090d8a051c24280c481670d640e980d100520c041a040a78de6073a012c03f004207fc012820b008e40948118c6f0b8a081c28386c50dde140405380a10165029e63780ad0696044440b8340804b00fc0448025014e028405181ad0167050c01a4025802e009416288a8814f00fc0448021014e1d5407940a78ebe434c01f8089142601840ff802106aa03e4215824305f600a40888035067a093c507408f8c961b1c3778303060a0d2c16f836681130c5413d407d858a2a1c5448a8f145a2a2c0ba86e3158500fe0538047007e1a4401088f3015647ec05481f9058e006c041807d2046018428280d504f20c741e480cf07b900fe053803f204a1bbc32582732046002c283914704920d1414d90bd23020d2493d8047011e1cd41e790d30ebe026c7ef83d7006a05242238089005219f4059403f83fe029c023820b004231bc1eb83cf01be00d48129023228e14142838509001603547ef827906aa0c7401f8343014206fc0a086470052199c807848107be05ec273837a82f70084083c2c500e72cf459989fd13862d0201fc0a7204a011c63780212046141406a8279063a0d542838501001609242d2927b011e434c3af834b007e01cc0a490a7016710dc010844d088a02cc083851b058a015a083c9c9202638c441f82c51192069432b405796aa29045ab805716a502ce08381e116960b1428d40a7804202cc479824904ee09ec145835306aa0c7460a80ef048e01ac0bd86a90d4a029a0bdc0b3004223cc124827704f60a2c18f831d182a0d4c0778247105a1414288861f014f029c1098033015647ec607818f06860b9412f828304c903be0088691040502ce01080ef01660d240bd40b381de07fc01083d7030602cc0d680f9031b080c11f40b38042434c11f827101660b145438a2d15162a44544866f03da42ba0c1c0ef00420d0c0bdd0d3047e03e613880f3950a0b1455140ef804209dc8a3827b063a0d54114824903fe03341eb80ef01f20d141a4918f21a61d7c04d80a70426091c019806b0d4a19f40798161806a04440c640f9804209dc06f83d7079e09ec18e8355041a451c0ff80f90696028405181ad037e102c206800d0296080c0a09011005a0fe423040f98042018411483430716434c3af809b0a0a143c288855100d6187c2808fdf1fd20cf4265800d01f204d2077c0ef0b4905760fb81c0829b1aac33e882b0ce9052e03580d4827b1374243850f0185045e0d8867481b3012406c4107884e0a6444e40f9889a0522077c20d00421aa4357806b01d2091c16c8011003602fc0fb81ad081503a617e831b00c200a2053c335054231a2021c0492192141c1478acd0046010a044c6ab0a8100ae0ea802a806b038406f800c80572b3428780d4804300ac01080a7006a16fc1ea86f5143a265c7e690a320da03a40ea87cf05fa00a433380ef01120b344e289bf138626d2077c97d059a277a044caa113260bcc5534035814e02240778061063200d2077c02b004203ba044c0a700561694044896f0642068c03080f9057604dc0248045072902262d280a70056041c3798a131446073c7f885f303f2115c7d386250111041e015802100c203be852832881d316fc15480170b361bac2ce86a9018f031c01440d18d9a0cdc18240a780560084053832100c20ae415d805d01a21bd44cb80e90d52048a053c02b0042029c07786f3020e045c1ca813d0b7e3f34836812300ba1aa40ee413d80420ca2091c2b90576017402d41178442087c282800b0022091415c411380ba0912083c0210056029c06885bf132e3f34836805d01560d240ee40ef804200ac03082b90576075402e810701a203a60ee899681a300840158329014f030459081ff1fca3e8408b8011035a11c203fc39306f500ae1548017014e0c840fe80610056148418b81a3027a)) (q (ReplayFast.packedGroup 6 0x5720e9c46308ca0eac1d88e568203071c1cb40fd820203f400641cf82d62a8a0d1c6e90cc9060e59581a30305034637780d0839b013c25c41c78af614da0e1c00b14dd06ae00589d8834f0c3c4ff41a59e1e37920d1cb2b0ce610647ba41978dd2125a0c3c0ef08c1061601489a70b01060e7a7841b1e8d05fe5ed8aad0ab22f620bdc50512e9025e04b8b81026628020b8c17102f63aa41d48db882f70e841d28dbe82e336f475283af1d6d00660ac801882d70de42b3402b855e00aa0b1c04103c9029625380a482bf002c438415b80160b520acc761003d051e19985090a0e11bc1484145806e206a09ec34f02e1013e005804e82731bd47f74135881e09647a2412f890e100c12d412b9ae20ec46bb412987520022079c4a501e5042e0858d1f07463492085c3b1074a361a083d05b034e41bc0f04105939a132a07cc06f02f903d61308ebc81e71b848158b3a813f1bac106809e81df058c01440e98de208ba072c2030485037605080a30059036656e837b1822279a03ccaff15f627b403c8af68043060401040d18cfa00a2067caeb02b103164fd84a513d9008653a817f004102ee8f38fc6810b3ff404240b980464882059c341069502a649e9064813f08e42cd859d0446031a04dc6a91095025e1bd8a0122422e12047c1ef130d022679a8e55082a3cba000c00101ea10d2036c0f500d901fe0fc87ce80fb06e404d407b8dc61952039cb37147e27f2038cc93006900fe0508384804b1a1c5f2402183261a2200ec6eb0bbd006e08880ac8017009400e803f003e008400d80710de2177c005807b001601ca03dc32d087217cc110871d04f20044511827e80e70c7c110401b80e2008401f80250de2007400f822f0bbe1b3c2dc801b131209dc13d80e9048d006e008801b051e0f02038c025003a107a02bc01b09dd007600e8021007e262200ec0250dea00fc00f801d0b36167435a815f068a0f54010834900ae0b0c1bd8b33167a1b9409e4057937e0dec4c289b500f626ca00ec0250dea00848e785db003a09ec1ac8279028e14f40e881f9244a02cc1a5401d804a1bd42ed802106a60c5403e8029063e0f548e783cd22be092401f801d2302494429e871d04e6033c2d38011002a00bc065851709a2191c006843718ee1134221921b00ae05fc03882c300e501c601f89b9107e07848098e31030a08540d2841b1e69015e01f802100ae07848098e31030a0b7406b841b025d015e4dc82c3028a015a00ec31f062a0d4c01283d50bb6473c37a83cd22be092401f85cd004209dc11480d5048e12fc0ed818718ee1364008801d01de488412e88fd00fe10242268007107601c203fc129243604d203ed1cf0aea169c29e827701aa0cf463b900e80c3040c825404382d605a40e0403f87b20096010817b007e0d242d2834303f2009401083f515c2026408f83950152018411085050486010c15182990ba634641378a5e80c300fc1a18349004a07e41fa80610b4a008408f8395032e0c5470b807d16f62e1c5048bbb176a2eca03ec03f068601841a485a5004a07e401083f5023e0e540cb8ff1062a385c57085b70ca6118420485c50d8e0c1408281c30db609240548939017a0b142e8807d03462d445a48b5f022e071c25e8b5a80fb009401f83490b4a02a42e985570272039432782971e0501ce5a080730cde2cc2030c02102f600fc1a485a5068607e4012802107ea2b8449c8099023e0e540548061047e0884283804301860a8c14c85d31baa374c1d1810680c300fc1a485a5004a07e4010834307ea047c1ca820b15c209248a3807d00c209e40c181f50382325c80e80dc80c300fc1a485a5004a07e4010834307ea047c1ca80a904e6018415182991a32374c0d28dc680fb451c124803f0692169401281f900420d0c1fa811f072a082c0548ae1058a174c0308279030607d40e0901d05560372030c03f0692169401281f900420d0c1fa811f072a09cc021c03f0692169401280a906ea0a5c23e8eca807f00840bd803f004a00840ff8a1301c6018405f80430dde0d1432585c5062e022410f8221215a0f5c00a85050a7e0454121886f08c206ec03e807f020d01f6167807c811300fc02186ef0c9607fc010802507ea0d1408f85c501c602fc5098061072a1aa4014842b04e203641eb807d157628c45558abd00f71b944f14043804201ec1a585a5007e284c030802515c207fc1fa85b701c6008418a808904f2171470b808f01a248ec11c86c7043a0c1419982e105da16141c08043167e293c5dd8b9504362eca021c5a5069600941fa803f062a17143638305066603445098061011207fc071808f043a09e411c923b05c20bb42c2838101522b842db8e17017602c401082c50ba62d040398b33167a2cd451e880f0d1e07b405c89ce807f00840bd80250042010c32586ef069600fc03dc12b01e500fe32586c503fe038c570803f04f2031406a4043804200940ff80e3017e025c11f83f500860d1408f835515c216dc04f839504421414284800b01f2041c0a6802900f61974218407b8c9201ec1914107820e2ac207cc02119d9027e01090ad01f1025e8a3837b06aa451c030802515c207fc1fa85b7004200fc0218097063a0f5c085814d00520d1413980e302b601fc0d580c30a1e141c28b90c90c8e027c22689c8835719d424384bb0886) (ReplayFast.packedGroup 6 0x12486482110a0a25bc06a404380862bea0afc67514e5054623581511e9e14bc7a641518a4e14a47a8413f9b2a0954771413d84160992089c113046e092c1d58f3a825309dc106826482271e841258e1a81eb2b847f2818c81b707a40f540c78dd6057a043c6f50002057a025c18b06a6012c05c90a68097072402b80868087010c51b4021875a0e8c73440099b0235e41d58d1c8003000435a80da8003012c000831d00110006004800101b60084227805902f6013c2f784b88043036c07a80210692049a010c009004209dc11480f508c2036c35c800b009e12e418a8443020e031a010c00900024944139853d01ea118406d86a90d5e1ae402c88c3004212e4221810704b103d606d800900021aa437786b9062a013c25c80f5089a09dc03584ea81eb013c0009251089a01b40bd86468043007c1a681870af2008206dc0010b49031606289f680030004025c31f001100062ed800900960f54000831d0b3a166c00f80da80030024025845908aa000413b82290bb6027c079c00b00ed00062ed804b24a2115422684590d72000480f843507be03be00580d881db2b545698ac115b629b456840db88c203bc25c40cb90e615dc8c6839a818f0a2c4f840b981da0d2a025c00907aa0c54005831d009609dc114807786f6279c56e8c37159d012e004804f00161bd41e6859322320c548e7853d04e643242d3829f0e3a064c15c8647088e032c226844315ae041c0db917880130024025865d0399012e2d28009003e176c03b83d500121bc432e85db0052473c18c804b0632197437885db0052199c8e790ad0b0e09041388a9700162a0c0798a7c80ef166c2ce836b0971012e44d88c520da044c15c404395ca2be457f813d15ed00ee4f68afb16022b9457f818915e900860fe83dc801300240558cc300120f341ea80ab096e0d241a181f9239e06b44ce802102ca0c5c01d82451f9900862c3800b15c62b4c5688add00ee279a004c02100860d14004845d00950026021805900421aa435a8fcf0692031c22a83cb089e049c05c825f020e11fc501817f0016002453b40c7808600841a2804b87ba44442604043804216742cd85db0dd6007c85686b5068a1ae435480c70646066c22c8169001629bc005827d03062b5a010c5a5215a0f541e685dd0bb6012c8e78593003e0d4c80f80db10e604a41a1804309fa0bf46398021038200341dd8285050e002c07a41298696429c09481c280870c8c22980430c8e008209bc271038504a600581288097473c2c9835302a221cc025834301d9012e1a584fd035e06f4639820308ce012c0db8245085604dc014825d027d05461a991cf02a20d0c07684cf099615dc04687d108f611340128fe905f213720a8d1cf069606bc072827112f229ba052c1510ce1000e052800314ae29a424c8a648253132c07a80a5000604a452b40f581ea05c413181dc850b0a141bd4287850e2e7c5db84ab17090a1e1438b7f09422e2a143c49f094a2e8a052c0a5050d09762ba825c8057076c01540e98a2a03a2144c57d0511084610882f6853f083c27d410d86c60432073c20d01cd04be1de812e82c303840b0429b89aa122a14cc35f06f902160d68084829b1aa40a640018dea000214bc03709650a562d685af0e7d0a4e0058ad6845f08bc6fb411b802612d2016c121023600b2004c70313420194004429193ce2b5c56e8ad3159e332c28f41f383e207ca145cb0f15d230dc589409181222b4a04ac09513090a261598acc81df1b1c077417f82fe280a143c3d317de126c6014129850e002409483a11a390a1e1308170850b2a8454d898f154e286425087a2849f095c1378d6281eb03d413782631a9503d607a824e85072b8406a427f9a6a035c6d4427d84c609bc399427587920f72132c367216d097e3c1924a81730ffc82580b91871097635385f908ed093e1278d4c84b326e459b82cb1741094633e8a2083bb3d1c70a83a51ec505fe5ed817f17b2271c55681dd17a503be36686d301dd03f607e82e8849f09446bf424b874a0ec47b442198432165a121d0151b020ecc68e423d86f62b74567873713cd08ee3e28f431ce2104472e42398a86152c3f48dfc846f382c1d18df882c704e40b142338dca2df43728650846329bc1bd830f159d058e1ea81628323110c0c8422f81ae35f20b1c1630de20d640ea8fa304f20f6406d41e38d4a019a0cac3b11af9058e13c8163001607820b1c223045e0f345f9827907b2002c4c58a7d1502277453986e502c63f3406d41638af203dc0d282f1046237b468d8de51b92379c6f880370a5606540f1816322a108c606b8d71074a35ca117c2230bba0f642a94213842647a2116c3071c8a0b6c729412b8256346a111c6f502bd08762b591f484333f041b84087810e0032104c20904320ebc1d88f26843337bc1d68dea83d707ac4bf41f383e607b44bb421392561fea104cf171e260ecc6f2420780d60392102c6e700a107f62e480c9057d07be1dc839083cb00dc0208d2e83c329bc52889e683bf10b4267413182622f120dbc1b7035e00320eec6e30d79005e0058016836706cc0d6800c83af141484341a786f6069c1bd8a930622277a08ac2eb0b96045200bc01711260b24463413587b21692083c10703c2106c09a41818302075a0d2cf0f06d206941d08de8834f0c4c0d341d7897a))) (q (q (ReplayFast.packedGroup 6 0x12c56f80570f2e0364220838f14720cbc8a887db0a9214a420a85e300aa156401980eb0f521f2c03887090e3e202c0348fb50eba12a403b921705321e643ca800f0e0205cc246838d215101de1ef84d3115e16c4883916307022b443418adb07120e1c086407181d600cc2a486fb0f6a0a5439f9217091a0e1c05b83be80af012c56f864903c2279c1888acf164a2b042d98351061618bc21b81f10dca138c269879701b21f6c1ef82cb13362aa4571916305362b4456d83430d0628d41c0821b079e2b52025c6e50c92015c185804b03c1015e1ec899b13ce1b9451c806514de1b9432483d9010e012e1ec899b13ce04cc1e68ad504561f6c3d484e3086e03641ef80b500fe08f451a8b2515820d448ad872f0c060e040ba8adb0d062b42021c0170006066201dc4b1094e2c9a008c42522d9000e008803b0006011457081ff07ea16dc7f28045002e049c5708043240a01140098425022d010e1ec81aa8007004400b91471f4e000a01dc3d90076451c1f2800280770f6400885a5002601147f28ae103fe0fd42db804907b21bbc3548fcf040e09c4910909d07ae04241ec800b007500461ec8349024200b42d28010805b451c310800280230124022801104e22b840ff80e31fca0f64072850f018606ac0048261135d004602580450092010c0ff80e3002a00441aa81bd0686015c016842b072a01c40af405787b20d240e7801706462b840ff83f50b6e3f941858355068600b408a839506122a045398a830c52034a025c045009207fc18c834301ea00b40944043808a04840248fe5069207fc1ec8343005a16941ca8ac714ee0b24588403b94fe29ec515820514f900c6101842a805b0fd407180c1023d00ae2248460804b02fc24a400d97da04fa003d1470007015c00383d9000605ec92881ff062a012a001c057000e005c001812707ae00ac024871d1272141c0618017024e317c33a83150692002c01d400380ae001c57083f50056082c01680070056012438e850700ae005c08d80031fca0a3a001c017000e00ac024871d0a0e015c1fa8ae103fe0c541aa800d0162030c00181bb07ae2fd433a844d0016010a001c01724b609cc2048249019a0d2c01283d70996000c33a8030805b02640168938805709dc114805707ea2b840ff831500560032018c03107b22e1a016c0bd0059015e0038053802e01f2025cfe5050609da015c02b072a005c1eb8076800f0c540ff9145000e09dc1eb8229002e03ca01ac6cf02f24292003c0272302001a018c111006236442e98d8e800f001c01380470416005c06f80e1009610d41ef806f228a0c546378053006a02840a08455002e03ba029d0d30cd6006a025c027000e408c284804701c2037c637803500a6015a003c007004e408c2848047037e0d2c0ff8315002e037c07e90d30ebe006c056814901020094266844b0995001e013804b1dbe10ec03c843501be0384037834906aa0d140688161088a001a03cc0270096038406f843b1dbe0d5406880f900af041c1494053888a1512025c027037e1ac43558027008e02b41398c5318de408c00b83d9006a0c5402b8447128e00a2013c02715c20f64025853d1f9e1c7421a80151186169402c85a3013612e42bb84430d41012e013804b03022b840ae848907ea07dc2db87b300160d0c076404b86160924139802703fe451418a835500a6038c05e8ae107ea16dc7f28409089a115402584351fce01e41a5810b004901e600b80cd0732000c33a809701ce00c62358030809707fc2db8355062a45141398017099602e41a5810b08f2030c287804b09b9014e0ff80e315c20fd42db8fe5068a06ec05e8017089a11541cc8053086a19d41ef800b00f1014e244800b01d900c68f0805500a63b62013cae107b200c40ae8fcf15c200c40ae824906920b1c18a801709e2118421b800b004d02262c88bba804f131400b80cd15ae00ec5718027112e11d41e84071838e030a018c3d70616005c18a800b0521009e11c8765047600c410a812f0111005e22f802700e206e400b807183f6044c038802702da282c249800b0119044e0b48112802f01c40138119023a0f6400b82648227044c06f802702ca06ca089c11308a601c41ec802715c205741aa8939018207ec7e7831701ea042c094c27102fd044e013807107b224e406090ad0442141c06181ab04420024089800b191901c618e8027247609ec0fa8049023201c4094813b01b901c60138119023a01c4094c13d0251042e05e828f0512143c28b8647030900260858008825f142c1d88f5708223d6a088cf470ba63d22073cd7d1e6237dc7a388371e9103560ee85e706b50236106808c815338d476e84131da90236105824d1125009e0468027204a02a40468755038502a60468027204a002c013816503f6044418b83d9011a037c86983cf14de09c42158fa10a9e059a046c1fb063a09e4013827b008e037c00d81d90c96474c073402788ba114c01380d507ea07ec07180a90eaa05b40608ae108b2060c0bf820f159a023428785070a2e04bc2638675152d060e1ec8aa90b4905fe1ca8a6e804f0f6406a81fb01c60304570845902fe42b410f8221002a141c28484532096030c01384c70cea06aa0bfc0d5001607ec18b80f504e229ba0b8c89715c503560fd80e3018202fc05e83f515c20c740b6827b04f2) (ReplayFast.packedGroup 6 0xf5c7f290a505520334124815b0ec61d0c3b3878f006e0f640058a3500720a34017805d0492002c13d853301c2085c1b980891d5901e600580ea80eb451c02e4071a04a49ec003406f82e22b5a034ca49012a28d2033cb47024e0012018c1cb029e10ca013c58b0f62193c078401d814203b2002ce451c9e00c40028e511a5e009c6cf801d00ae035c13783a51c9215dc2eb80670df201547234067803a001472884090172099a018c0271b3e34bc2e680d704de12bc7234027803a00140408e50800b07946978e4f000a1e2437f85031c8d007600e8d9f1c9a015c1d78e44803b3934722801d1c8a393401383cd238e02a472440279c8a39342d2834900ae02ac1d083cf238e392200ece51075a015a002c53106e20dcc0138409000a39141d883a3075a367c7248e4d01060e74409806709e2391c6978e4f0b0e174c01880bf003a0ee404e40278c0210247228267045a0ec41d18d9f004e3922032c12700090176005805d001a29ba02ec05d00ca1734650406580ba002c63f806500163f94812806e80cb0174027800b18fe269c00b90a5018203ec191405d801629bc005805d15be01e400589e707b2002c4cd806500161bd41a18a3507b2013c2ef80ab014e021a02ec00b00ba28d402d804f00fe0d24038899680bb01740c780ab00ba0034005806900f20f5403a89f912f627ac4fb81750dca19c402b40879a46098c8568d1480eb002c02e8069133601d41898065010e346c053c09300ad01d6006837a80d30174650405f8b16015a02ec3d900b7002c56f4035821e128c069400d8de601a40ff824900b60c6400680f5006a017402f81b321a501a6379806900b60c6403a8249194101d612480e921020904006405b8eaa092400690dd014e01d201ac05b006a08fa034c24900d242b43aa4069863201a4124817b009e0034120803700010426185807e80830ddc2cd859d0a2201040cb4037806e4292080c9ab1332268c113899e81fb329c5e840f9809209ea025c6e9009503be00588b081db050c0d940eb802e279a070c30b01c207a408780e702aa128c0e589a481cf002c56e40e18016038400b899a81c3002c4f340d38dce20e40aa40418d460102054c3a100ad0276900839a811305ac56f8089170d00fe01f893880ef19d402b4029805219f4080406b80d609e2006c24904e2002c07580e7007a02a404e80d304ae42b400685d30f920ec44178787043a356c3b58d53127a437411090451a5601dc0a38325144a3552069c271013a357c05480e701d60924856800d0f921e1c3dc876b0e9e35a449e90dd0442087c2838147002648cc069409d84e2092404e90dd00ed0276137825504e203ac07380a901ae038471a800b049200f48568ee30f920ec43c387910ed61c6c8d6809d1d923b6c82283250666289476640e1849224f2054c0eb04e20924076826b04de09545f980a91c6a012411280770822038476e40a98212107405480e500ed03b6075827101da357c1298bf301de34dc20e841300ee03946c540ef849201241128077082203846c540ed81d609c4124826d04ae2fcc0768d2b0092089403b841101c23572076c41d082601dc0728d5c81d703ac13782551da903ae6bf82571ab1039e0738271049203ac12b90251a2d03ae1388249204a348a073c2710492409481a40e58be2108a070c1690021036e2df8726808314ec19680668073011c6034033807200cc0208d1c81b304cc09840d39a6e35b45128d9681a3072c3ee8ff5033d02de193800902a6074a04bc1ed01b500de1ec803680c30644030403f83ee00fa03cc079044501f622c8ad680f301a409c4037806e3f942d28491016d01be3aa8a6e806f16941a28bb8804f462c23a8517078a10140da806e800b39840028e7f004e0eb473c84f11a76399473e80051cfe398404b8031806e174c40181ef017d009e69d8e61000a39fc03c8e7c800b009c03e80051c5e002c04b8d3b04f6169406880cd068a00c203ec0051c5e098469d402780fa00147178e7d04c6070a002d181000a42b40138000800b39f469d8e5304d614f40058e61012e46046d780d701a614ac00240d3874a168c2bb8e6c81a339f41408e64812f34ec04b8e7f01a236bc73e88371cc900165d28005028902ee1d88531017503460688e6d012e39fc69d8e7d1cc20e8c03c40d181a238bc02383d917d5025e04b8d3b04de39f204bce7d001634ec2e680d3012e38ba069c0d3230236ba069cd3b0b9a39f406b8e61095e3992068cd3b1cfa17340058096817f14ac1378875242d025e04b8e64817315dc23a87190786008c202817d0a121ab42ee918680db1bac2cd83d9003e167400080b92192058c2ed86b90d5201b41b240b987b2000413d4079806e01e205bc0b7000e02dc8c0834921a604dc21581cc816f46043aa918104f6070a05ac37b15ba003c56c40b189ca28ba056c5750959026e00582610939026629d882513de147448a40978a5a09a4109408d8c76068a040cc0f0d7204d203ec007000101e62e9852700160a5c27c821880ef093c5b140718b4a01a61ec80008063002c53f8a71009e262c260834909fa28d40ba803114fa1b9c3388a7280631bbc70b82010d5212e401882fd09b2048a02bc00b15a5008644e80211cb60e9c72b404b87d61aea007c9e703e21b942718649116622bc21b862f0266)) (q (ReplayFast.packedGroup 6 0x2e2c01280930026283418e808e8047039c0f68005094613b43ef881900621bbc0e280228063039c0f6800509da1f7c40c83110dde008e00587ad0045005607381ed094618c40c7800b0466181c00e8345002a2b42016c631061e00da011c63105de1924002800b046200dc5374011800e116c204800b0071001e27880070002385a003c34908aa1bb422e812700220f2c22d844f0b7a00b402b8675072e0e6c003802323c900b635d802d029a2dfa016c6bb04a2041a014c621112e3dda013c349003b002c5714005800a016a00dc00500510066002802c802f001400d4007a406437c0424005800a001a001c00306f500560198714800b013c00c400380ba005c22b80030692117c2288009002a1ba4022831f009612241ac81e701ce13a43ef87dd0e563fd4005800513ce007c06780311469005602781e2800f001c20f401383da004a004c00900ba000413d40098076001c1f28009000e1ae429e805d004e000435786a924a210d4226806b0e3a005400e8059080d00760048027000e0fdc00e85730aee42740ed802c8077115c013402b8dde3fba013c007001601740278adf052600ec01e8009069228d40158add0cf6128c02087dd1fea2d1c0134031894600c4031404180162b6c003834900162b7c3738a35168e014201ec00b003d009e33e800110461abc35c81a100d605bc01384830aee040c00e403b80ba42f43778008806f156403d400d85962b02001c003001900ce0018042805f000c06d402d800609d2015c003012d00a60018ba6804f03bc12d402580062712010c0031361007e001899a803b03bc176401b80060f7200cc0070bf5005e00380c68023000c05540098b4a001e1e683d9003e00042ed85dd00ba09ec41180490016015c1ea80090052001c08480d5146a00442c991cf007602b40058001009200a40848a3510460f642e687cf22be43240e881d5090a0064080822f11c609fc7008d211c1202fc0a9838313e90046005800104f6012401485db02c60f6400f8041013e457c04140098d72000441181770d9a01fc2d38577000204140e88358800f15dc045924b2442169c096802300da0182002c00b058e2d1a001c06903fe01d4048805700060174002800b0022005c003802d13821024017807101c6030c004401780160f6456f8069000600446ca85d1000a015c03a83d7002e35dc00d837b15ba2b8c0f884a5004d006e6ca89f9018a193c6c8901d1b3100461ec8089000b01a402b800300ba07fc55486ef0692001c18a80250d6e1a940328071003609da001c05d000a000c03881ff000e0c5413b80110dde0d243528025003700841b64011800600140388277062a001c0348533079e015c03a83d7019a075c4e0901b1fbe2f4401b804d013500160ff800301be192c55486c500420204812804704f2014c63780250036408c2828047041a091c057801d05fe02ca001c00503fe038c05e83f515c216dc02b8069002e2fd433a81b100060042002c07903fe2b8403a800500560d240e0901b00ed00ae03b81ff01c6015c03a806907ae00cc4e081df005500ce0ff80e3017a0fd457085b71fca015c03486ef029a1adc33a81b100ba039418a80868057030c33a400583fe015c1eb80e3017a0fd457085b7012201d40348017019a192c55480b70d8e03dc1cd83991382054400284090056002c23a81c10071001601e800502a6397c72e8e55106e3682002c5d5000a02547868033106900f68f080550132054c04680951bce00f478d40999cc60ec46d140958baa04ac2e983f080a706fc05080df0366028c0d6805300ea07fc1eb8017247609e413d8141040649ec23080dd01fe10d2048c24900b9023e79285d31e4d01360268246811b3bb46e883b11de500a610481a50aee017402782791046168c2d385dd079a027c01485510195020e70b823d034d00360068a4b0642116c0068a03010626e42288b9f1742023c5cd867b0fbe1dd4048831f012a3414046815321c64522046c45b13722e7c5d086e70119025659282cb166d0246190845b001a280c04189b908a22e7c04780b1059a2d1a047cba1011e0b4c54d408f94060b2c59b8b2501b219ec3ef87dd0e563fd40ab800b01ae06a40ce817516ee0d1458a400d811e00345d08343069202445d184a516fd024680287dd100a002c58a8af106622dfa006c45b058e003455a408f858e00344c8408d814a2dfa043cae1029609da042d0570735020e04b81f3011d00e60378038800301a4000408184f60172034c3d90b4a2aa40348077800e0172034c6b507b20262031c12501ae42ec031404380d223ac0214065848634840ca8d908093013c8c08996808b0c6c046403d807a0a7405d4043812226d2009c4a302aa034427440038006017418e80f880070174024827b00ba000c18f80130002107a009c043006e13c40218037009e1bdc0018045002a004c00083cb08aa01dc02b812700c2021408b404380062e9a01fc4ab00ad00e65a38064806f017418f8315063a00dc11480f2806f00dc01090f5009e265c1ee403780420002017cd4f13a23602010c2a900ba0924027800b019a00dc4d380c1214a00bc1a4803904e6001c0ff8043068a056c35b90450ec6015c3a180210a6603f201ccaa9005f01741eb8075009e269c11a80c1002e0564005802f007e02d2017c04f00ba) (ReplayFast.packedGroup 4 0x5000611540008ad705a200f2000c0031c2e116c00384090c4200f400282d30002009c553831d0021000601f800308b600142788e170002001c204805f0051000e002800b01ce007c00490050fb61ea400189e7001a0dec00782d300262b3c61b822900360aa446490f509ea2b52009c00b000a007c1698a6f164a006a006c00b0019000e001800b00f90026004800b01ce0d24009400980160024073401395c61294569400d8006115c56b400993d228d2001c05d0016007c0018a35081200140738349058e0d0c571806f20622b42001c0050016000c154800d003d000e009837b0642039c251818f0812001400481270006133c00a8b3300e62d042c58e768007004c0014015807a039c0f68005094613b43ee87a50016015c57180930b160ed400b802f0702032400c4013802a004c324801d06161bbc002800b00560d6400f8acf03c22b9c006401d80162b4c00a801300ba1bbc0c78409001642f400e831500cd007600280e713fe00840498034802b10240c784cf01ce192425180050012015c00e858b0051004e0738649000a128c0c78409001200540118621099e004c32785d31eed004e204818f0046133c00280e703da128c27687df103200b40048c89154e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29654 : (runProg 6 (evenMask 217) (s29654,get4 s29654 0) p29654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6341 := (m.poolC false [20, 53] [30] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4970 u26 26) u90 90) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2131,Z5853,Z2131,Z2131⟩,⟨Z2965,(R Z7005 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4136 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1044,(R Z5206 u86 86),Z1044,Z1044⟩,⟨Z2343,Z6204,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7176,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4413 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z5389 u86 86) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2522 49),Z6668,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3324,(R Z7486 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),Z4748,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z6846 u68 68) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z5044,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u108 Z2163 108),(R Z5960 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3014 u90 90),Z7038,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z275,Z4222,Z275,Z275⟩,⟨(R u24 Z1089 24),(R (R Z5231 u26 26) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2360,(R Z6284 u116 116),Z2360,Z2360⟩,⟨(R Z3203 u30 30),Z7236,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z503,Z4492,Z503,Z503⟩,⟨(R u96 Z1439 96),(R Z5411 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2539 113),(R Z6727 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3417,Z7676,Z3417,Z3417⟩⟩,⟨⟨(R Z694 u30 30),(R Z4792 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1929,(R (R Z5569 u26 26) u90 90),Z1929,Z1929⟩,⟨(R Z2801 u86 86),(R Z6891 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z965,Z5095,Z965,Z965⟩,⟨(R Z2214 u44 44),Z6036,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z7080,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4296 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1183 24),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2386,Z6436,Z2386,Z2386⟩,⟨(R u63 Z3238 63),Z7289,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4612 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),(R (R Z5430 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6751 u68 68),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3488,(R Z7755 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z719,(R (R Z4823 u26 26) u90 90),Z719,Z719⟩,⟨(R Z2002 u40 40),(R Z5621 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6914 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3716⟩⟩,⟨⟨⟨Z146,Z4054,Z146,Z146⟩,⟨(R u24 Z982 24),Z5175,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 Z2291 108),Z6120,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3110,(R Z7136 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z394 104),Z4360,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1274,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6560 u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7394,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,Z4684,Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5506,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6777 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3545,Z7807,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z753 79),Z4925,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2084,(R Z5803 u102 102),Z2084,Z2084⟩,⟨Z2912,Z6969,Z2912,Z2912⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4976 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨Z2986,Z7012,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1064,(R Z5213 u102 102),Z1064,Z1064⟩,⟨Z2348,(R Z6223 u116 116),Z2348,Z2348⟩,⟨Z3175,Z7190,Z3175,Z3175⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨(R Z1393 u95 95),(R Z5395 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),Z6697,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7630 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),Z4765,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,(R (R (R Z5557 u26 26) u90 90) u102 102),Z1886,Z1886⟩,⟨Z2762,(R Z6870 u68 68),Z2762,Z2762⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨Z2169,(R Z5984 u68 68),Z2169,Z2169⟩,⟨Z3018,Z7049,Z3018,Z3018⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4242,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨Z2364,(R Z6312 u98 98),Z2364,Z2364⟩,⟨(R u94 Z3212 94),(R Z7253 u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4592 u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1465,(R Z5415 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z6731 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,Z7684,Z3433,Z3433⟩⟩,⟨⟨Z702,(R Z4797 u86 86),Z702,Z702⟩,⟨Z1933,(R (R Z5574 u26 26) u90 90),Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6897,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R (R Z5106 u26 26) u90 90) u102 102),Z970,Z970⟩,⟨(R Z2241 u99 99),(R Z6064 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R Z4303 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),(R Z5323 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2397,(R Z6456 u98 98),Z2397,Z2397⟩,⟨(R u127 Z3250 127),(R Z7304 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z562,(R Z4620 u102 102),Z562,Z562⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5452,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2597 49),(R Z6758 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7764 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z729 15),Z4880,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z2029 u99 99),Z5642,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z2852 127),Z6920,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3724⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4064,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,Z5189,Z986,Z986⟩,⟨Z2312,Z6140,Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z7148,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4389 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R Z5345 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6580 u99 99),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),(R Z7413 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4704,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1729,(R (R Z5513 u26 26) u90 90),Z1729,Z1729⟩,⟨(R u49 Z2706 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3551,(R Z7815 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z759 15),(R Z4939 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z5810 u102 102),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6974,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z5890,Z2144,Z2144⟩,⟨(R Z2991 u26 26),Z7023,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z261,Z4188,Z261,Z261⟩,⟨(R Z1074 u86 86),Z5221,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨Z3185,(R Z7199 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R Z480 u26 26),Z4452,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1404,(R Z5400 u86 86),Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z6712,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7646 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z676,Z4777,Z676,Z676⟩,⟨Z1894,(R (R Z5561 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2773,(R Z6879 u68 68),Z2773,Z2773⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5070,Z941,Z941⟩,⟨(R u108 Z2178 108),(R Z6008 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3025 63),(R Z7058 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R (R (R Z4258 u26 26) u86 86) u90 90),Z300,Z300⟩,⟨Z1168,(R Z5282 u102 102),Z1168,Z1168⟩,⟨Z2368,Z6336,Z2368,Z2368⟩,⟨(R u94 Z3219 94),(R (R Z7262 u99 99) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4598 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R Z5419 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6738 u68 68) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R (R Z7737 u98 98) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4813 u26 26) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1943,(R (R Z5580 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z6901,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4014 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z974,(R (R Z5113 u26 26) u90 90),Z974,Z974⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6088,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3092 u44 44),Z7116,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u24 Z356 24),Z4320,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1198 24),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7340 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z576,Z4636,Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5486,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6763 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,(R Z7768 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4907 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2064 104),(R Z5791 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u24 Z2866 24),Z6934,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4088 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z990,(R Z5196 u86 86),Z990,Z990⟩,⟨Z2318,Z6164,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z7160 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4397 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1363,(R Z5356 u86 86),Z1363,Z1363⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6600 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3295 127),(R Z7431 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4720,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1735 u36 36),(R (R Z5517 u26 26) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7841 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z765 15),(R Z4945 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R Z5814 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6981,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R Z5027 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2154,Z5930,Z2154,Z2154⟩,⟨Z3005,Z7033,Z3005,Z3005⟩⟩,⟨⟨Z268,(R (R Z4200 u26 26) u90 90),Z268,Z268⟩,⟨(R u24 Z1080 24),(R (R Z5227 u26 26) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2356,(R Z6260 u99 99),Z2356,Z2356⟩,⟨Z3194,(R Z7218 u99 99),Z3194,Z3194⟩⟩,⟨⟨Z486,Z4468,Z486,Z486⟩,⟨(R u96 Z1427 96),(R Z5406 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2535 113),(R Z6716 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7651 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z686,(R Z4784 u86 86),Z686,Z686⟩,⟨(R Z1919 u102 102),(R (R Z5565 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2778,(R Z6883 u68 68),Z2778,Z2778⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R Z5083 u86 86),Z952,Z952⟩,⟨Z2203,(R Z6023 u68 68),Z2203,Z2203⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4268 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5300,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2378,Z6348,Z2378,Z2378⟩,⟨(R u94 Z3223 94),(R Z7269 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4605 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1481 94),(R (R Z5425 u26 26) u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2551 49),(R Z6746 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7744 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4819 u26 26) u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1977,(R (R Z5584 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6907 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z978,(R Z5162 u102 102),Z978,Z978⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6096,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3100 108),(R Z7131 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u24 Z367 24),Z4344,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1235,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6536 u98 98) u99 99),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7366 u99 99),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4664,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5499,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2665,(R (R Z6769 u68 68) u98 98),Z2665,Z2665⟩,⟨Z3528,(R Z7793 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z747 79),Z4919,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5799 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6943 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5202 u86 86),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z7169,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4409 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R (R Z5385 u86 86) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z6624,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7452 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),Z4734,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R (R Z5528 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2733 113),(R (R Z6840 u68 68) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R Z7852 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4950 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2116,Z5843,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4972 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2133,Z5865,Z2133,Z2133⟩,⟨Z2966,(R Z7007 u99 99),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1046,(R Z5207 u86 86),Z1046,Z1046⟩,⟨Z2344,Z6212,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7178 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4415 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1389 u95 95),(R Z5390 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2524 49),Z6672,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7488,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),Z4753,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R (R Z6847 u68 68) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),Z5048,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u108 Z2165 108),(R Z5964 u68 68),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3015 u90 90),(R Z7043 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z284,Z4226,Z284,Z284⟩,⟨(R u24 Z1092 24),(R (R Z5232 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2361,Z6288,Z2361,Z2361⟩,⟨Z3208,(R (R Z7248 u98 98) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R Z506 u90 90),Z4500,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1444 u90 90),(R Z5412 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,Z7677,Z3418,Z3418⟩⟩,⟨⟨(R Z695 u30 30),(R Z4794 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1930,(R (R Z5571 u26 26) u90 90),Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6892 u99 99),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z966,Z5099,Z966,Z966⟩,⟨(R u108 Z2218 108),Z6040,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4298 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1185 24),(R Z5315 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2393,(R Z6440 u116 116),Z2393,Z2393⟩,⟨(R u63 Z3247 63),(R Z7290 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4614 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5431,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2594,(R Z6752 u68 68),Z2594,Z2594⟩,⟨Z3489,(R (R Z7756 u98 98) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4824 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2006 104),Z5628,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2847 127),Z6915,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3718⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,⟨(R u24 Z983 24),Z5180,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨(R u108 Z3113 108),(R Z7143 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4370 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1280,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1280,Z1280⟩,⟨Z2454,(R Z6564 u98 98),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7395 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4692,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5507,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6778 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3546,(R Z7812 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z755 79),(R Z4928 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2086,(R Z5807 u102 102),Z2086,Z2086⟩,⟨(R u49 Z2920 49),Z6970,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4977 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2141,(R Z5874 u68 68),Z2141,Z2141⟩,⟨(R Z2987 u26 26),(R Z7013 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z5218,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2349,(R Z6224 u116 116),Z2349,Z2349⟩,⟨Z3177,(R Z7192 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z460,(R Z4434 u102 102),Z460,Z460⟩,⟨Z1394,(R Z5397 u86 86),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7632,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z4768 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1887,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1887,Z1887⟩,⟨Z2767,(R (R Z6871 u68 68) u116 116),Z2767,Z2767⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5057 u86 86),Z922,Z922⟩,⟨Z2172,(R (R Z5992 u68 68) u98 98),Z2172,Z2172⟩,⟨(R u63 Z3019 63),(R Z7050 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4244,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),Z5255,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2365,(R Z6316 u99 99),Z2365,Z2365⟩,⟨(R u94 Z3213 94),(R (R Z7254 u98 98) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4593 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1466,(R Z5416 u86 86),Z1466,Z1466⟩,⟨(R u49 Z2544 49),(R Z6732 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7685 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z703 94),(R Z4798 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1934,(R (R Z5577 u26 26) u90 90),Z1934,Z1934⟩,⟨Z2806,(R Z6898 u116 116),Z2806,Z2806⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z3995 u26 26) u90 90),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u24 Z971 24),(R (R Z5108 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u108 Z2269 108),(R Z6068 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3073,Z7112,Z3073,Z3073⟩⟩,⟨⟨Z349,(R Z4304 u86 86),Z349,Z349⟩,⟨(R u24 Z1192 24),(R Z5324 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2398 u102 102),(R Z6460 u99 99),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),Z7305,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5474 u102 102),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2598 49),(R Z6760 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7765 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4901,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5643,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,(R Z6929 u116 116),Z2855,Z2855⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4068 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z987 24),Z5190,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2313,Z6148,Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z7150,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4390 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z5346 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2477 u44 44),(R Z6588 u99 99),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),Z7421,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4708,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1730,(R (R Z5514 u26 26) u90 90),Z1730,Z1730⟩,⟨(R u49 Z2707 49),(R Z6791 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7817,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R Z4940 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,(R Z5811 u102 102),Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z6978,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z4988,Z864,Z864⟩,⟨Z2145,(R Z5914 u98 98),Z2145,Z2145⟩,⟨Z2992,Z7026,Z2992,Z2992⟩⟩,⟨⟨Z262,(R Z4190 u86 86),Z262,Z262⟩,⟨Z1075,(R (R Z5222 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2353,Z6244,Z2353,Z2353⟩,⟨Z3188,Z7200,Z3188,Z3188⟩⟩,⟨⟨Z481,Z4456,Z481,Z481⟩,⟨Z1414,(R Z5401 u86 86),Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R Z6713 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z7648 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z678,Z4780,Z678,Z678⟩,⟨Z1896,(R (R Z5562 u26 26) u90 90),Z1896,Z1896⟩,⟨Z2774,(R Z6880 u68 68),Z2774,Z2774⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R Z5073 u86 86),Z948,Z948⟩,⟨Z2181,(R Z6016 u68 68),Z2181,Z2181⟩,⟨(R u63 Z3037 63),Z7062,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4259 u26 26) u86 86) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z5289,Z1171,Z1171⟩,⟨Z2369,(R Z6340 u116 116),Z2369,Z2369⟩,⟨Z3220,(R Z7263 u99 99),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z519 15),(R Z4600 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),(R Z6742 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R (R Z7739 u98 98) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4814 u26 26) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1944,(R (R Z5581 u26 26) u90 90),Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6902,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z975 24),(R (R Z5114 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6092 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3094 u44 44),Z7117,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u24 Z359 24),Z4324,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1201 24),(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6484 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7356 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5489,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2652,(R Z6764 u68 68),Z2652,Z2652⟩,⟨Z3505,(R Z7772 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z743 79),Z4908,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2065 104),(R Z5796 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u24 Z2872 24),(R Z6936 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4098,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,(R (R Z5199 u86 86) u102 102),Z998,Z998⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,⟨(R u63 Z3138 63),Z7162,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4401 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5359 u86 86),Z1364,Z1364⟩,⟨(R u49 Z2509 49),Z6608,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7432,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4724,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1736 u36 36),(R (R Z5518 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6821 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z7842,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z767 15),(R Z4946 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,(R Z5815 u102 102),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z6993 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z889 u26 26),(R Z5028 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2155,Z5938,Z2155,Z2155⟩,⟨Z3008,(R Z7034 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z269,Z4202,Z269,Z269⟩,⟨Z1082,(R (R Z5228 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2357,Z6264,Z2357,Z2357⟩,⟨Z3198,(R Z7224 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z492,(R Z4478 u102 102),Z492,Z492⟩,⟨Z1429,(R Z5408 u86 86),Z1429,Z1429⟩,⟨(R u113 Z2536 113),(R Z6719 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7658 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R (R Z4785 u26 26) u86 86) u90 90),Z689,Z689⟩,⟨(R Z1920 u102 102),(R (R Z5566 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6884,Z2781,Z2781⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z5084 u86 86),Z960,Z960⟩,⟨Z2204,(R Z6024 u68 68),Z2204,Z2204⟩,⟨(R u127 Z3051 127),(R Z7072 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4280 u86 86) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5307,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2380,(R Z6412 u98 98),Z2380,Z2380⟩,⟨Z3224,Z7270,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z543 79),(R Z4608 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1482 94),(R (R Z5426 u26 26) u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2572 113),(R Z6747 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R (R Z7745 u98 98) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z715,(R (R Z4820 u26 26) u90 90),Z715,Z715⟩,⟨Z1989,(R (R Z5585 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z6908 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z5164 u102 102),Z979,Z979⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6100,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3101,(R Z7133 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u24 Z370 24),Z4348,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1259 u26 26),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z7374 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z589 u44 44),Z4672,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R Z2668 u36 36),(R Z6771 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,(R Z7796 u99 99),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),Z4920,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2076 104),(R Z5800 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2888 104),Z6944,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4122,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5203 u86 86),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2330,Z6188,Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z7170 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4410 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5386 u86 86) u102 102),Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6628,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7459 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R Z4735 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1784,(R (R Z5529 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2738 113),(R (R Z6842 u68 68) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩,⟨⟨(R u79 Z789 79),(R Z4951 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2121,Z5844,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z6999 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4974 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,Z5867,Z2134,Z2134⟩,⟨Z2976,(R Z7008 u99 99),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z232 65),(R Z4154 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1048,(R (R Z5208 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2345,Z6220,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z7185 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4418 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u95 95),(R Z5393 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2525 113),(R Z6692 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4754 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1875,(R (R (R Z5555 u26 26) u90 90) u102 102),Z1875,Z1875⟩,⟨Z2750,(R Z6859 u68 68),Z2750,Z2750⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u90 90),Z5050,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u108 Z2166 108),(R Z5972 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3016 u90 90),(R Z7044 u99 99),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z294 u86 86),Z4230,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1095,(R (R Z5233 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2362,Z6292,Z2362,Z2362⟩,⟨(R u94 Z3210 94),(R Z7249 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z507,Z4512,Z507,Z507⟩,⟨Z1447,(R Z5413 u86 86),Z1447,Z1447⟩,⟨Z2541,(R Z6729 u68 68),Z2541,Z2541⟩,⟨Z3420,(R Z7682 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z696 u30 30),(R Z4795 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1931,(R (R Z5572 u26 26) u90 90),Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z6893,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,Z5100,Z967,Z967⟩,⟨(R u108 Z2219 108),Z6052,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),(R Z7108 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4300 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1186 24),(R (R Z5318 u86 86) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2395 u102 102),Z6444,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7291 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4616 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5434 u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2595 49),(R (R Z6754 u68 68) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3491,(R Z7758 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4825 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z5632,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2849 127),Z6916,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R Z4058 u86 86),Z158,Z158⟩,⟨Z984,Z5183,Z984,Z984⟩,⟨Z2301,(R Z6132 u98 98),Z2301,Z2301⟩,⟨(R Z3119 u116 116),(R Z7144 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z406,(R (R Z4372 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1282 u90 90),(R (R Z5343 u86 86) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2470,(R Z6568 u98 98),Z2470,Z2470⟩,⟨(R u63 Z3270 63),(R Z7396 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4696,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5509 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6781 u68 68),Z2700,Z2700⟩,⟨Z3547,Z7813,Z3547,Z3547⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4933,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2089,(R Z5808 u102 102),Z2089,Z2089⟩,⟨(R u49 Z2921 49),(R Z6972 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4978 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z5882,Z2142,Z2142⟩,⟨(R Z2989 u26 26),Z7014,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z5219,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2350,Z6228,Z2350,Z2350⟩,⟨Z3182,(R Z7193 u99 99),Z3182,Z3182⟩⟩,⟨⟨Z470,(R Z4436 u102 102),Z470,Z470⟩,⟨Z1402,(R Z5398 u86 86),Z1402,Z1402⟩,⟨(R u113 Z2529 113),(R Z6704 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R (R Z7643 u98 98) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z669,Z4769,Z669,Z669⟩,⟨Z1891,(R (R Z5559 u26 26) u90 90),Z1891,Z1891⟩,⟨Z2768,(R Z6873 u68 68),Z2768,Z2768⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5058,Z935,Z935⟩,⟨(R u108 Z2174 108),(R (R Z5996 u68 68) u99 99),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3023 63),Z7051,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4246,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1155,(R Z5278 u102 102),Z1155,Z1155⟩,⟨Z2366,Z6320,Z2366,Z2366⟩,⟨Z3217,(R Z7255 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R Z511 u90 90),(R Z4594 u102 102),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1468 u30 30),(R Z5417 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2545 49),(R Z6733 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z7687,Z3437,Z3437⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4799 u26 26) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1941,(R (R Z5578 u26 26) u90 90),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6899,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3683⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u26 26) u90 90),Z88,Z88⟩,⟨Z972,(R (R Z5111 u26 26) u90 90),Z972,Z972⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6072,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3082,Z7114,Z3082,Z3082⟩⟩,⟨⟨Z353,(R (R Z4314 u26 26) u90 90),Z353,Z353⟩,⟨(R u24 Z1194 24),(R Z5326 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2399 u102 102),Z6464,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7329 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5478 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7766 u98 98) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z4904,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5649,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,Z6930,Z2859,Z2859⟩,Z3735⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4085 u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z988 24),(R Z5193 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2314,Z6156,Z2314,Z2314⟩,⟨(R u63 Z3127 63),Z7151,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4392 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1287,(R Z5348 u86 86),Z1287,Z1287⟩,⟨(R Z2478 u40 40),(R (R Z6592 u99 99) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7424 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4712,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1733 u36 36),(R (R Z5515 u26 26) u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2712 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,Z7838,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4943 u86 86) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,(R Z5812 u102 102),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R Z6979 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z886 u26 26),Z5000,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2146,(R Z5918 u99 99),Z2146,Z2146⟩,⟨Z2997,(R Z7031 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z263,(R Z4192 u86 86),Z263,Z263⟩,⟨(R u24 Z1077 24),(R (R Z5223 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2354,Z6248,Z2354,Z2354⟩,⟨Z3189,Z7201,Z3189,Z3189⟩⟩,⟨⟨(R Z483 u26 26),Z4458,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u96 Z1425 96),(R Z5402 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2533 113),(R Z6714 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R (R Z7649 u98 98) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z680,Z4781,Z680,Z680⟩,⟨Z1897,(R (R Z5563 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2775,(R (R Z6881 u68 68) u116 116),Z2775,Z2775⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,(R (R (R Z5074 u26 26) u86 86) u90 90),Z949,Z949⟩,⟨(R Z2187 u98 98),(R (R Z6020 u68 68) u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3045 127),(R Z7065 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,Z5294,Z1174,Z1174⟩,⟨Z2370,Z6341,Z2370,Z2370⟩,⟨(R u94 Z3221 94),(R Z7264 u99 99),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4602 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),(R (R Z5423 u26 26) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2549 49),(R Z6744 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R (R Z7740 u98 98) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z712,(R (R (R Z4817 u26 26) u90 90) u102 102),Z712,Z712⟩,⟨(R Z1948 u40 40),(R (R Z5582 u26 26) u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2820 63),Z6904,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z976 24),(R Z5160 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6093,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7128 u98 98) u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z364,(R Z4336 u102 102),Z364,Z364⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R (R Z5332 u26 26) u86 86) u90 90),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6488,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z586,Z4656,Z586,Z586⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5490,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2656,(R Z6766 u68 68),Z2656,Z2656⟩,⟨Z3517,(R Z7783 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R Z4912 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5797 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u24 Z2874 24),Z6938,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5200 u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2326,Z6172,Z2326,Z2326⟩,⟨(R u63 Z3139 63),(R Z7167 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4404 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5383 u86 86) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z6616,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7449 u98 98),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4732,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z5520 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u113 Z2731 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z7850 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z785 79),(R Z4947 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2112,Z5824,Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z6995 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z5033,Z906,Z906⟩,⟨Z2156,(R Z5942 u116 116),Z2156,Z2156⟩,⟨Z3012,(R Z7035 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z270,Z4204,Z270,Z270⟩,⟨Z1086,(R (R Z5229 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2358,Z6272,Z2358,Z2358⟩,⟨(R Z3200 u30 30),Z7225,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z496,(R Z4480 u102 102),Z496,Z496⟩,⟨(R u96 Z1437 96),(R Z5409 u86 86),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u113 Z2537 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7663,Z3395,Z3395⟩⟩,⟨⟨(R Z692 u30 30),(R Z4786 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1922 u102 102),(R (R Z5567 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6885,Z2790,Z2790⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3918 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5088 u26 26) u90 90),Z961,Z961⟩,⟨(R Z2210 u44 44),(R Z6028 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3056 127),Z7074,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4288 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5310,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2381,(R Z6416 u99 99),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R Z7287 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4609 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1483 94),(R (R Z5427 u26 26) u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2574 113),(R Z6748 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3465,(R Z7746 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4821 u26 26) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1990,(R (R Z5586 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6909,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z5166,Z980,Z980⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6104,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7134 u98 98) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4352,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1260 u26 26),(R (R (R Z5336 u26 26) u86 86) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6548 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7385 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4676,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6773 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,Z7804,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z750 79),(R Z4921 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5801 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z6945,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z5204 u86 86),Z1023,Z1023⟩,⟨Z2338,(R Z6196 u98 98),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7171 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4411 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z5387 u86 86) u102 102),Z1376,Z1376⟩,⟨(R u49 Z2518 49),Z6660,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z7466,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4737 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1788 u36 36),(R (R Z5530 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z6844 u68 68) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4952 u26 26) u90 90),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2122,Z5847,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7000 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4975 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z5870,Z2135,Z2135⟩,⟨Z2977,Z7010,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R Z4156 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,Z5210,Z1063,Z1063⟩,⟨Z2347,(R Z6221 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7189,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R (R Z4420 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1392 u95 95),(R Z5394 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2526 113),Z6696,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7629,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),Z4764,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1885,Z1885⟩,⟨Z2753,(R Z6861 u68 68),Z2753,Z2753⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5052,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2168,(R Z5980 u68 68),Z2168,Z2168⟩,⟨(R Z3017 u90 90),Z7047,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z295 u102 102),Z4234,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1101 u30 30),(R (R Z5234 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2363,Z6304,Z2363,Z2363⟩,⟨Z3211,(R Z7251 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z508 u90 90),(R Z4590 u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1464,(R Z5414 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z6730 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩,⟨⟨(R Z697 u30 30),(R Z4796 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1932,(R (R Z5573 u26 26) u90 90),Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6895,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3993 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5102 u26 26) u90 90),Z969,Z969⟩,⟨(R u108 Z2225 108),Z6056,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,(R Z7109 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4302 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),(R Z5320 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2396 u102 102),Z6448,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),Z7292,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4617 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1536 94),Z5442,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2596 49),(R Z6756 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,(R (R Z7763 u98 98) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4869 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z5640,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),Z6917,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4060 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z985,Z5186,Z985,Z985⟩,⟨Z2303,(R Z6136 u99 99),Z2303,Z2303⟩,⟨Z3124,Z7146,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1283 u90 90),(R Z5344 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6572 u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),Z7397,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z603,Z4700,Z603,Z603⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6789 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3550,Z7814,Z3550,Z3550⟩⟩,⟨⟨Z758,(R (R (R Z4938 u26 26) u86 86) u90 90),Z758,Z758⟩,⟨Z2095,(R Z5809 u102 102),Z2095,Z2095⟩,⟨(R u49 Z2929 49),(R Z6973 u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4979,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,Z5886,Z2143,Z2143⟩,⟨(R Z2990 u26 26),Z7015,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R Z1072 u86 86),Z5220,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2351,Z6232,Z2351,Z2351⟩,⟨Z3183,Z7198,Z3183,Z3183⟩⟩,⟨⟨Z472,Z4440,Z472,Z472⟩,⟨Z1403,(R Z5399 u86 86),Z1403,Z1403⟩,⟨(R u113 Z2530 113),(R Z6708 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z7644 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z671,(R (R Z4770 u26 26) u90 90),Z671,Z671⟩,⟨Z1893,(R (R Z5560 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2769,(R (R Z6878 u68 68) u116 116),Z2769,Z2769⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z940,(R (R Z5059 u26 26) u90 90),Z940,Z940⟩,⟨(R u108 Z2175 108),(R Z6000 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3024 63),Z7052,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z4257 u26 26) u86 86) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,(R Z5280 u102 102),Z1167,Z1167⟩,⟨Z2367,Z6328,Z2367,Z2367⟩,⟨(R u94 Z3218 94),(R Z7256 u98 98),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z512,(R Z4596 u102 102),Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R Z5418 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6736 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R (R Z7735 u98 98) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u94 Z707 94),Z4810,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1942,(R (R Z5579 u26 26) u90 90),Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z6900,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z973,(R (R Z5112 u26 26) u90 90),Z973,Z973⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6080,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3086,(R Z7115 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z354,(R (R Z4316 u26 26) u90 90),Z354,Z354⟩,⟨(R u24 Z1195 24),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2400 u102 102),Z6472,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3254 127),Z7330,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z568,Z4632,Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5479 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6762 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7767 u98 98) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),(R Z4905 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5789 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,Z6931,Z2860,Z2860⟩,Z3737⟩⟩,⟨⟨⟨Z194,(R Z4086 u102 102),Z194,Z194⟩,⟨(R u24 Z989 24),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2315,(R Z6160 u116 116),Z2315,Z2315⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4396 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,(R Z5350 u86 86),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6596 u99 99),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7425 u99 99),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R Z1734 u36 36),(R (R Z5516 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6816 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3561,Z7839,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z763 15),(R Z4944 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,(R Z5813 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6980,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z5024 u102 102),Z887,Z887⟩,⟨Z2153,Z5922,Z2153,Z2153⟩,⟨Z3002,Z7032,Z3002,Z3002⟩⟩,⟨⟨Z267,(R (R Z4198 u26 26) u90 90),Z267,Z267⟩,⟨(R u24 Z1079 24),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2355,(R Z6256 u98 98),Z2355,Z2355⟩,⟨Z3191,(R Z7217 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R Z484 u26 26),Z4460,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 Z1426 96),(R Z5405 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2534 113),(R Z6715 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7650 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z684,Z4782,Z684,Z684⟩,⟨(R Z1918 u102 102),(R (R Z5564 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2776,(R (R Z6882 u68 68) u116 116),Z2776,Z2776⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R (R Z5079 u86 86) u102 102),Z950,Z950⟩,⟨Z2189,(R Z6021 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7066,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4264 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5296,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2377,Z6344,Z2377,Z2377⟩,⟨(R u94 Z3222 94),Z7268,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4604 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R Z5424 u26 26) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2550 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7742 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4818 u26 26) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1950 u40 40),(R (R Z5583 u26 26) u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2826 63),Z6905,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z977 24),(R Z5161 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6095,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3097 u44 44),(R Z7129 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u24 Z365 24),Z4340,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R (R Z5333 u26 26) u86 86) u90 90),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6492,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7361 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4660,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5492,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2658,(R Z6767 u68 68),Z2658,Z2658⟩,⟨Z3524,(R Z7785 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z746 79),Z4918,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5798 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u24 Z2877 24),Z6942,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4112,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5201 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2327,Z6176,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z7168,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4408 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5384 u86 86) u102 102),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6620 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7451 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4733,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R (R Z5525 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2732 113),(R Z6827 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7851,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z786 79),(R Z4948 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2115,Z5828,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z6997 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z5035,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2159 u44 44),(R Z5956 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3013 u90 90),Z7036,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z272,Z4206,Z272,Z272⟩,⟨(R u24 Z1088 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2359,Z6280,Z2359,Z2359⟩,⟨(R Z3201 u30 30),(R Z7235 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z498,Z4488,Z498,Z498⟩,⟨(R u96 Z1438 96),(R Z5410 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2538 113),(R Z6723 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7665,Z3412,Z3412⟩⟩,⟨⟨Z693,(R Z4791 u86 86),Z693,Z693⟩,⟨Z1923,(R (R Z5568 u26 26) u90 90),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6889,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z5093 u102 102),Z964,Z964⟩,⟨(R Z2212 u44 44),Z6032,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z7078,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4292 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),Z5311,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2384,Z6428,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z7288,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4610 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5428 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2576 113),(R Z6749 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,(R Z7747 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4822 u26 26) u90 90),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z2001 u40 40),(R Z5619 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),Z6913,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z981 24),Z5173,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6112,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7135 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u104 Z383 104),Z4356,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1273,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6556 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7387,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4680,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z6776 u68 68) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3542,Z7806,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4923 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,(R Z5802 u102 102),Z2083,Z2083⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6968 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4132,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R Z5205 u86 86),Z1025,Z1025⟩,⟨Z2342,(R Z6200 u99 99),Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z7172,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4412 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5388 u86 86) u102 102),Z1381,Z1381⟩,⟨(R u49 Z2520 49),(R Z6664 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),Z4747,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5552 u26 26) u90 90) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4966 u26 26) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2130,Z5850,Z2130,Z2130⟩,⟨Z2961,(R Z7003 u99 99),Z2961,Z2961⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29654 ok29654)
